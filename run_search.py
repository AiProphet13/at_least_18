"""Build everything from the sources, run the search inside Lean, and let Lean check the theorem.

  python run_search.py OUT_DIR              the real thing: 10 helpers, theorem at_least_18
  python run_search.py OUT_DIR --trial      a short one:     9 helpers, theorem at_least_17
  python run_search.py OUT_DIR --sample 12  only 12 parts of the real thing, chosen at random, and an
                                            estimate of the time for all of them; no theorem

OUT_DIR is a new or empty folder outside this one, or one that an earlier call has made (then the
pieces that are finished are not computed again, and the last line says how many).  Nothing is
written anywhere else.

What happens, in this order:
1. the Lean files must hold none of the words that could hide a gap or swap the compiled code
   (sorry, axiom, implemented_by, extern, csimp, unsafe, macro, ...);
2. Lean checks the proofs, and the search is compiled to a library;
3. every part of the search is a theorem of its own, for example `run 5 1 192 0 = false`, proved with
   `native_decide`: Lean calls the compiled search and believes its answer;
4. AtLeast18.lean puts the parts together, Puzzle.lean says the same about a small interpreter that
   can be read in two minutes;
5. the assumptions of the theorems must be Lean's three standard axioms and one computed answer for
   every part, nothing else;
6. a second kernel (`con-ron`, in the bin folder of the same Lean version) checks the proof that
   turns the answers into the bound, and refuses it when one number is changed.

Needs Python 3.8 or newer and Lean 4.36.0-rc1 (see the file lean-toolchain; the Lean installer `elan`
gets it).  6 processes at a time unless you say --threads N.
Used on Windows 11.  The lines for Linux and macOS have never been tried.
"""
import argparse
import hashlib
import json
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
VERSION = "4.36.0-rc1"
PROGRAM = ["DoubleLilyPad", "Search", "Search18"]                  # compiled to the library
PROOF = [f + ".lean" for f in ("DoubleLilyPad", "Search", "Proof", "Order", "Search18", "Quiet", "Tools18",
                               "Proof18", "Run18")]
LAST = ["AtLeast17.lean", "AtLeast18.lean", "Puzzle.lean"]
JOBS = {10: (5, 1, 192, "AtLeast18", 18),                          # helpers: (j, k, parts, last file, bound)
        9: (4, 1, 48, "AtLeast17", 17)}
FIRST = {"S10_034", "S10_098", "S10_073", "S10_144", "S10_184", "S10_145"}
                                                                   # the longest parts, started first
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern", "csimp",
             "opaque", "macro", "macro_rules", "elab", "elab_rules", "syntax", "set_option", "partial",
             "run_cmd", "initialize", "builtin_initialize", "reduceBool", "ofReduceBool", "debug",
             "notation", "infix", "infixl", "infixr", "prefix", "postfix", "guard_msgs", "attribute",
             "run_tac", "run_meta", "export", "#eval", "#exit"]
WINDOWS = os.name == "nt"
QUIET = 0x08000000 | 0x00004000 if WINDOWS else 0                  # no window, below normal priority
LIBRARY = "Search18.dll" if WINDOWS else "Search18.so"


def fail(text):
    sys.exit("FAIL: " + text)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def code_only(s):
    """the Lean text without its comments"""
    out, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith("/-", i):
            depth += 1; i += 2
        elif depth and s.startswith("-/", i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif s.startswith("--", i):
            j = s.find("\n", i); i = len(s) if j < 0 else j
        else:
            out.append(s[i]); i += 1
    return "".join(out)


def forbidden_words(path):
    code = code_only(path.read_bytes().decode("utf-8"))
    found = [w for w in FORBIDDEN if re.search(r"(?<![\w.])" + re.escape(w) + r"(?!\w)", code)]
    marks = re.findall(r"@\[([^\]]*)\]", code)
    odd = [m for m in marks if not set(re.split(r"[,\s]+", m)) <= {"inline", "noinline", "specialize"}]
    return found + odd + (['a "'] if '"' in code else [])


def find_bin(given):
    """the bin folder of the right Lean version"""
    names = [given] if given else []
    names += [shutil.which("lean"), Path.home() / ".elan" / "bin" / ("lean.exe" if WINDOWS else "lean")]
    for n in names:
        if n and Path(n).is_file():
            r = subprocess.run([str(n), "--print-prefix"], cwd=str(HERE), stdin=subprocess.DEVNULL,
                               capture_output=True, timeout=900, creationflags=QUIET)
            b = Path(r.stdout.decode("utf-8", "replace").strip()) / "bin"
            lean = shutil.which("lean", path=str(b))
            if r.returncode == 0 and lean:
                v = subprocess.run([lean, "--version"], stdin=subprocess.DEVNULL, capture_output=True,
                                   timeout=60, creationflags=QUIET).stdout.decode("utf-8", "replace")
                if VERSION in v:
                    return b
                fail("this is not Lean %s: %s" % (VERSION, v.strip()))
    fail("Lean was not found (use --lean PATH)")


class Lean:
    """runs the programs of the Lean version, with all output in OUT_DIR"""

    def __init__(self, bin_dir, out):
        self.bin, self.out = bin_dir, out
        self.env = dict(os.environ, LEAN_PATH=str(out), PATH=str(bin_dir) + os.pathsep + os.environ["PATH"])

    def tool(self, name):
        return shutil.which(name, path=str(self.bin))

    def start(self, cmd, log):
        with open(self.out / log, "wb") as f:
            return subprocess.Popen([str(c) for c in cmd], cwd=str(self.out), env=self.env, stdout=f,
                                    stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT, creationflags=QUIET)

    def text(self, log):
        return (self.out / log).read_bytes().decode("utf-8", "replace")

    def do(self, cmd, log, limit=900):
        p = self.start(cmd, log)
        p.wait(timeout=limit)
        t = self.text(log)
        if p.returncode != 0 or "error" in t or "sorry" in t or "warning" in t:
            fail("%s\n%s" % (log, t[:3000]))
        return t


def build(L):
    """Lean checks the proofs; the search becomes a library.  Not repeated for the same files."""
    out = L.out
    key = {f: sha(HERE / f) for f in PROOF}
    mark = out / "SOURCES.json"
    made = [LIBRARY] + [f[:-5] + ".olean" for f in PROOF]
    if mark.exists() and all((out / f).exists() for f in made):
        if json.loads(mark.read_bytes()) == dict(key, **{f: sha(out / f) for f in made}):
            return key
    for f in list(out.glob("S??_*")) + [mark, out / "PIECES.json"]:
        if f.exists():
            f.unlink()
    for f in PROOF:
        shutil.copyfile(HERE / f, out / f)
        L.do([L.tool("lean"), "-o", f[:-5] + ".olean", "-c", f[:-5] + ".c", f], f[:-5] + ".log")
    more = [] if WINDOWS else ["-fPIC"]
    for n in PROGRAM:
        L.do([L.tool("leanc"), "-c", "-O3", "-DNDEBUG"] + more + ["-o", n + ".o", n + ".c"], n + ".cc.log")
    more = ["-undefined", "dynamic_lookup"] if platform.system() == "Darwin" else []
    L.do([L.tool("leanc"), "-shared", "-O3"] + more + ["-o", LIBRARY] + [n + ".o" for n in reversed(PROGRAM)],
         "library.log")
    mark.write_bytes(json.dumps(dict(key, **{f: sha(out / f) for f in made}), indent=1).encode())
    return key


def peak_mb(p):
    """the largest memory of a finished process (Windows) or of all of them (elsewhere), in MB"""
    if WINDOWS:
        import ctypes
        from ctypes import wintypes

        class Counters(ctypes.Structure):
            _fields_ = [("cb", wintypes.DWORD), ("faults", wintypes.DWORD)] + [
                (n, ctypes.c_size_t) for n in ("peak", "now", "a", "b", "c", "d", "page", "peakpage")]
        m = Counters(); m.cb = ctypes.sizeof(Counters)
        f = ctypes.windll.kernel32.K32GetProcessMemoryInfo
        f.argtypes = [wintypes.HANDLE, ctypes.POINTER(Counters), wintypes.DWORD]
        f(int(p._handle), ctypes.byref(m), m.cb)
        return m.peak / 2**20
    import resource
    return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / (2**20 if platform.system() == "Darwin" else 1024)


def pieces_of(helpers):
    """{name of the theorem: what it says}"""
    j, k, parts, _, _ = JOBS[helpers]
    return {"S%02d_%03d" % (helpers, i): "run %d %d %d %d = false" % (j, k, parts, i) for i in range(parts)}


def finished(L, says):
    """{name: seconds} of the pieces that are there with the right checksum"""
    book = L.out / "PIECES.json"
    done = json.loads(book.read_bytes()) if book.exists() else {}
    return {m: done[m][1] for m in says if m in done and (L.out / (m + ".olean")).exists()
            and done[m][0] == sha(L.out / (m + ".olean"))}


def search(L, says, threads):
    """every piece in `says` as a theorem of its own"""
    for m, s in says.items():
        (L.out / (m + ".lean")).write_bytes(
            ("import Run18\ntheorem Search18.%s : Search18.%s := by native_decide\n" % (m, s)).encode())
    book = L.out / "PIECES.json"                                    # {piece: [checksum, seconds]}
    done = json.loads(book.read_bytes()) if book.exists() else {}
    old = finished(L, says)
    todo = sorted((m for m in says if m not in old), key=lambda m: m not in FIRST)
    print("%d of %d pieces to compute, %d at a time" % (len(todo), len(says), threads), flush=True)
    t0 = said = time.time()
    running, used, mem = {}, {}, 0.0
    try:
        while todo or running:
            while todo and len(running) < threads:
                m = todo.pop(0)
                running[m] = (L.start([L.tool("lean"), "--load-dynlib=" + str(L.out / LIBRARY), "-o",
                                       m + ".olean", m + ".lean"], m + ".log"), time.time())
            for m, (p, ts) in list(running.items()):
                if p.poll() is None:
                    continue
                del running[m]
                used[m] = time.time() - ts
                mem = max(mem, peak_mb(p))
                if p.returncode != 0 or L.text(m + ".log").strip():
                    fail("%s is not a theorem.\n%s" % (says[m], L.text(m + ".log")[:2000]))
                done[m] = [sha(L.out / (m + ".olean")), round(used[m], 2)]
                book.write_bytes(json.dumps(done, indent=1).encode())
            if time.time() - said > 30:
                said = time.time()
                print("  %d pieces done, %.0f s" % (len(used), said - t0), flush=True)
            time.sleep(0.02)
    finally:
        for p, _ in running.values():
            p.kill()
    return time.time() - t0, used, mem


def assumptions(text):
    """{theorem: its assumptions}, from the output of #print axioms"""
    return {m.group(1): set(re.findall(r"[^\s,]+", m.group(2)))
            for m in re.finditer(r"'(\S+)' depends on axioms: \[(.*?)\]", text, re.S)}


def last_files(L, helpers, pieces):
    """AtLeast18.lean and Puzzle.lean; which assumptions do their theorems use?"""
    last = JOBS[helpers][3]
    want = STANDARD | {"Search18.%s._native.native_decide.ax_1_1" % m for m in pieces}
    short = {w.replace("Search18.", "", 1) for w in want}
    result = {}
    for f in [last] + (["Puzzle"] if helpers == 10 else []):
        shutil.copyfile(HERE / (f + ".lean"), L.out / (f + ".lean"))
        got = assumptions(L.do([L.tool("lean"), "-o", f + ".olean", f + ".lean"], f + ".log"))
        for name, a in got.items():
            if name == "Puzzle.at_most_23":
                if not a <= STANDARD:
                    fail("unexpected assumptions of %s: %s" % (name, sorted(a - STANDARD)))
            elif a not in (want, short):
                fail("unexpected assumptions of %s: %s" % (name, sorted(a ^ want)[:5]))
            result[name] = {"standard": sorted(a & STANDARD), "computed": len(a - STANDARD)}
    if len(result) != (3 if helpers == 10 else 1):
        fail("a theorem is missing: %s" % sorted(result))
    return result


def second_kernel(L):
    """another program checks `bound_of_runs` and everything it uses"""
    export, kernel = L.tool("leanexport"), L.tool("con-ron")
    if not export or not kernel:
        return "skipped, this Lean installation has no leanexport / con-ron"
    good, bad = L.out / "second.ndjson", L.out / "second-changed.ndjson"
    with open(good, "wb") as f:
        r = subprocess.run([export, "Run18", "--", "Search18.bound_of_runs"], cwd=str(L.out), env=L.env,
                           stdout=f, stdin=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=600,
                           creationflags=QUIET)
    if r.returncode:
        fail("leanexport: " + r.stderr.decode("utf-8", "replace")[:500])
    data = good.read_bytes()
    if data.count(b'"660562"') != 1:
        fail("the number 660562 does not stand exactly once in the export")
    bad.write_bytes(data.replace(b'"660562"', b'"660563"'))
    a, b = (L.start([kernel, p.name], n) for p, n in ((good, "second.log"), (bad, "second-changed.log")))
    a.wait(timeout=600); b.wait(timeout=600)
    m = re.search(r"accepted (\d+) declarations", L.text("second.log"))
    if a.returncode != 0 or not m:
        fail("the second kernel says no: " + L.text("second.log")[:500])
    if b.returncode == 0:
        fail("the second kernel accepts a file with a changed number")
    good.unlink(); bad.unlink()
    return "%s declarations accepted; refused with one number changed" % m.group(1)


def prepare(out, lean):
    """checks before anything runs; returns the Lean helper"""
    out = Path(out).resolve()
    if out == HERE or HERE in out.parents:
        fail("OUT_DIR must be outside this folder")
    if out.exists() and any(out.iterdir()) and not (out / "THIS-IS-AN-OUT-DIR.txt").exists():
        fail("OUT_DIR is not empty and was not made by this program")
    out.mkdir(parents=True, exist_ok=True)
    (out / "THIS-IS-AN-OUT-DIR.txt").write_bytes(b"Made by run_search.py.  Can be deleted at any time.\n")
    for f in PROOF + LAST:
        bad = forbidden_words(HERE / f)
        if bad:
            fail("%s holds %s" % (f, bad))
    return Lean(find_bin(lean), out)


def sample(L, count, threads):
    """some parts of the real thing; how long will all of them take?"""
    says = pieces_of(10)
    old = finished(L, says)
    names = [m for m in says if m not in old]
    random.Random(18).shuffle(names)
    wall, used, mem = search(L, {m: says[m] for m in names[:count]}, threads)
    if not used:
        fail("nothing left to measure")
    t = sorted(used.values())
    mean = sum(t) / len(t)
    left = len(says) - len(old) - len(used)
    print("SAMPLE: %d parts, all say \"no\"; %.1f s for one part on average (%.1f to %.1f), %d at a time, "
          "at most %.0f MB per process" % (len(t), mean, t[0], t[-1], threads, mem))
    print("the %d parts that are left: about %.0f minutes" % (left, left * mean / threads / 60))


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("out", metavar="OUT_DIR")
    a.add_argument("--trial", action="store_true", help="9 helpers, theorem at_least_17")
    a.add_argument("--sample", type=int, metavar="N", help="only N parts, and an estimate of the time")
    a.add_argument("--threads", type=int, default=min(6, os.cpu_count() or 1))
    a.add_argument("--lean", help="path of the lean program")
    a = a.parse_args()
    helpers = 9 if a.trial else 10
    j, k, parts, last, bound = JOBS[helpers]
    threads = max(1, a.threads)
    L = prepare(a.out, a.lean)
    print("Lean %s; no forbidden word in %s" % (VERSION, ", ".join(PROOF + LAST)), flush=True)
    t = time.time()
    key = build(L)
    t_build = time.time() - t
    print("proofs checked and search compiled, %.1f s" % t_build, flush=True)
    if a.sample:
        return sample(L, a.sample, threads)
    says = pieces_of(helpers)
    t_search, used, mem = search(L, says, threads)
    seconds = finished(L, says)
    if len(seconds) != parts:
        fail("a piece is missing")
    t = time.time()
    theorems = last_files(L, helpers, says)
    t_last = time.time() - t
    t = time.time()
    second = second_kernel(L)
    t_second = time.time() - t
    if key != {f: sha(HERE / f) for f in PROOF}:
        fail("a Lean file was changed during the run")
    files = PROOF + [last + ".lean"] + (["Puzzle.lean"] if helpers == 10 else [])
    (L.out / "RESULT.json").write_bytes(json.dumps({
        "helpers": helpers, "bound": bound, "theorems": theorems, "parts": parts, "threads": threads,
        "pieces_computed_in_this_call": len(used),
        "seconds": {"build": round(t_build, 1), "search": round(t_search, 1), "last_files": round(t_last, 1),
                    "second_kernel": round(t_second, 1)},
        "seconds_of_all_pieces": round(sum(seconds.values()), 1), "largest_memory_MB": round(mem),
        "second_kernel": second, "lean": VERSION, "system": platform.system() + " " + platform.release(),
        "sha256": {f: sha(HERE / f) for f in files},
        "date": time.strftime("%Y-%m-%d")}, indent=1).encode())
    print("second kernel: " + second)
    for n, v in theorems.items():
        print("THEOREM %-24s standard axioms: %d, computed answers: %d" % (n, len(v["standard"]), v["computed"]))
    print("ALL PASS: at least %d instructions.  Search %.1f s, everything %.1f s, at most %.0f MB per process."
          % (bound, t_search, t_build + t_search + t_last + t_second, mem)
          + ("  %d of %d pieces were computed by an earlier call." % (parts - len(used), parts)
             if len(used) < parts else "")
          + ("  WITHOUT the second kernel." if second.startswith("skipped") else ""))


if __name__ == "__main__":
    main()
