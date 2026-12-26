"""Three comparisons.  Nothing here is part of the proof; it shows that the search does real work.

  python compare.py OUT_DIR           1 and 2, and 3 for 8 helpers, about a minute
  python compare.py OUT_DIR --big     3 for 9 helpers, and the sets with four helpers left for 10,
                                      about 47 s

1. False claims: Lean must refuse to believe that the search says something it does not say.
2. Sets with a known answer: sets that can be finished with three or four more helpers.  Each one is
   checked here in plain Python first.  The search must never say "no" to them.  And some of these sets
   with one needed number taken away.
3. Counts: this search looks at every set once, in a fixed order of the helpers, and stores nothing.
   The C++ program of https://github.com/AiProphet13/60-bit-lower-bound-17 stores all sets of a level
   and throws the double ones away.  Both have to find the same number of sets.

OUT_DIR as for run_search.py.
"""
import argparse
import itertools
import os
import random
import subprocess
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run_search as rs  # noqa: E402

CPP = {8: 297358, 9: 8684434, 10: 8760038}      # sets with three, three, four helpers left
LIM = 10**18
G = [[1000000007, 1000000012, 2000000014], [1000000000039, 1000000000044], [2**58 - 1, 2**58 + 2]]
T = [t for g in G for t in g]
KNOWN = [8, 64, 128, 2**14, 2**28, 2**29, 2**58, 1, 7, 25, 39, 125, 1000, 10**6, 10**9, 10**12]


# ---------------------------------------------------------------- sets with a known answer
def one(a, b):
    """all results of one instruction with a and b"""
    r = {a + b, a * b, abs(a - b)}
    if a % b == 0:
        r.add(a // b)
    if b % a == 0:
        r.add(b // a)
    return {v for v in r if 1 <= v <= LIM}


def close(s):
    s = set(s)
    while True:
        new = {v for a in s for b in s for v in one(a, b)} & set(T) - s
        if not new:
            return s
        s |= new


def finishes(k, helpers):
    """can the helpers be made one after the other, in some order, and are all targets there in the end?
    (A helper that can be made does no harm, so always take one that can be made.)"""
    s, left = close(k), set(helpers) - set(k)
    while left:
        made = {v for a in s for b in s for v in one(a, b)}
        ready = left & made
        if not ready:
            return False
        left -= ready
        s = close(s | ready)
    return set(T) <= s


def split(rng, z):
    """two numbers that give z with one instruction"""
    for _ in range(50):
        o = rng.choice("+-*/")
        if o == "+" and z > 2:
            b = rng.randint(1, min(z - 1, 5000))
            return b, z - b
        if o == "-":
            b = rng.randint(1, 5000)
            return z + b, b
        if o == "*":
            d = [x for x in range(2, 3000) if z % x == 0]
            if d:
                b = rng.choice(d)
                return b, z // b
        if o == "/":
            b = rng.randint(2, 50)
            return (z * b, b) if z * b <= LIM else (z + b, b)
    return z + 1, 1


def partner(rng, t, a=None):
    """a helper z and an operand a with: z and a give t"""
    for _ in range(50):
        o = rng.choice("+-r*/")
        x = a if a is not None else rng.randint(1, 3000)
        if o == "+" and x < t:
            return t - x, x
        if o == "-":
            return t + x, x
        if o == "r" and x > t:
            return x - t, x
        if o == "*" and x > 1 and t % x == 0:
            return t // x, x
        if o == "/" and x > 1 and t * x <= LIM:
            return t * x, x
    return t + (a or 1), a or 1


BETWEEN = [{v for a in g for u in T if u not in g for v in one(a, u)} for g in G]
BETWEEN = sorted((BETWEEN[0] & BETWEEN[1]) | (BETWEEN[0] & BETWEEN[2]) | (BETWEEN[1] & BETWEEN[2]))


def make(rng, kind):
    """a set and three helpers that finish it"""
    order = [0, 1, 2]
    rng.shuffle(order)
    i, j, l = order
    t = [rng.choice(g) for g in G]
    k = {3, 5}

    def plain(g):
        z, a = partner(rng, t[g])
        k.update((a,) + split(rng, z))
        return z
    if kind == "A":                         # three helpers that have nothing to do with each other
        return k, [plain(i), plain(j), plain(l)]
    if kind == "B":                         # the second one is made from the first one
        z1 = plain(i)
        z2, a = partner(rng, t[j])
        k.update((a, rng.choice([x for x in (abs(z1 - z2), z1 + z2) if 0 < x <= LIM])))
        return k, [z1, z2, plain(l)]
    if kind == "C":                         # ... or from a target that the first one gave
        z1 = plain(i)
        z2, a = partner(rng, t[j])
        u = rng.choice(G[i])
        k.update((a, rng.choice([x for x in (abs(u - z2), u + z2) if 0 < x <= LIM])))
        return k, [z1, z2, plain(l)]
    if kind == "D":                         # a helper that works together with a target of another group
        z1 = plain(i)
        z2, _ = partner(rng, t[j], t[i])
        k.update(split(rng, z2))
        return k, [z1, z2, plain(l)]
    if kind == "E":                         # half the sum and half the difference of two targets
        while (t[i] + t[j]) % 2:
            t = [rng.choice(g) for g in G]
        h, z = (t[i] + t[j]) // 2, abs(t[i] - t[j]) // 2
        k.update(split(rng, h) + split(rng, z))
        return k, [h, z, plain(l)]
    if kind == "F":                         # twice a half
        g, v = rng.choice([(0, 500000006), (1, 500000000022), (2, 144115188075855873)])
        k.update(split(rng, v))
        r = [x for x in range(3) if x != g]
        return k, [v, plain(r[0]), plain(r[1])]
    z = rng.choice(BETWEEN)                 # G: one number between the targets of two groups
    h, _ = partner(rng, t[i], z)
    k.update(split(rng, h) + split(rng, z))
    return k, [h, z, plain(rng.choice(range(3)))]


def other(rng, z, x):
    """a number b with: x and b give z"""
    c = [z + x, abs(z - x)] + ([z // x] if z % x == 0 else []) + ([z * x] if z * x <= LIM else [])
    return rng.choice([b for b in c if 1 <= b <= LIM])


BIG = [(t, d) for t in G[2] for d in range(1000, 4000000) if t % d == 0]


def chain(rng, kind):
    """a set and four helpers that finish it, where nothing stands out before the first (H) or the
    second (I) helper is there"""
    x = rng.randint(10**4, 10**8)
    k = {3, 5} | set(split(rng, x))
    if kind == "H":                         # x, then one helper for every group, each made from x
        hs = [x]
        for g in G:
            z, a = partner(rng, rng.choice(g))
            k.update((a, other(rng, z, x)))
            hs.append(z)
        return k, hs
    v = rng.randint(10**4, 10**8)           # x, then v, then two helpers; together they give a target
    t, d = rng.choice(BIG)
    k.add(other(rng, v, x))
    for z, g in zip((d, t // d), rng.sample(G[:2], 2)):
        k.update((other(rng, rng.choice(g), z), other(rng, z, v)))
    return k, [x, v, d, t // d]


def sets():
    """(kind, helpers, set): the set can be finished with that many helpers; kind "x-" is a control"""
    rng = random.Random(1723)
    out = []
    for kind in "ABCDEFG":
        n = 0
        while n < 12:
            k, hs = make(rng, kind)
            if not all(1 <= x <= LIM for x in k) or not finishes(k, hs) or set(T) <= close(k):
                continue
            n += 1
            out.append((kind, 3, k))
    for kind in "HI":
        n = 0
        while n < 30:
            k, hs = chain(rng, kind)
            if not all(1 <= x <= LIM for x in k) or not finishes(k, hs) or set(T) & close(k):
                continue
            n += 1
            out.append((kind, 4, k))
            if n % 3 == 0:
                out.append((kind + "-", 4, k - {rng.choice(sorted(k - {3, 5}))}))
    for r in (3, 4):                        # the known 23-instruction program without r helpers
        c = [s for s in itertools.combinations(KNOWN, r)
             if not set(T) & close({3, 5} | (set(KNOWN) - set(s))) and finishes({3, 5} | (set(KNOWN) - set(s)), s)]
        rng.shuffle(c)
        out += [("P", r, {3, 5} | (set(KNOWN) - set(s))) for s in c[:12]]
    return out


# ---------------------------------------------------------------- running the Lean programs
def build(L):
    rs.build(L)
    (L.out / "Compare.lean").write_bytes((rs.HERE / "Compare.lean").read_bytes())
    exe = "compare.exe" if rs.WINDOWS else "compare"
    L.do([L.tool("lean"), "-o", "Compare.olean", "-c", "Compare.c", "Compare.lean"], "Compare.log")
    L.do([L.tool("leanc"), "-c", "-O3", "-DNDEBUG", "-o", "Compare.o", "Compare.c"], "Compare.cc.log")
    L.do([L.tool("leanc"), "-O3", "-o", exe, "Compare.o"] + [n + ".o" for n in reversed(rs.PROGRAM)],
         "compare.link.log")
    return L.out / exe


def pool(L, jobs, threads):
    """run all commands, some at a time; returns their outputs"""
    logs = ["compare-%03d.log" % i for i in range(len(jobs))]
    wait, running = list(zip(jobs, logs)), []
    while wait or running:
        while wait and len(running) < threads:
            cmd, log = wait.pop(0)
            running.append((L.start(cmd, log), log))
        for p, log in running:
            if p.poll() not in (None, 0):
                rs.fail("%s\n%s" % (log, L.text(log)[:1000]))
        running = [(p, log) for p, log in running if p.poll() is None]
        time.sleep(0.02)
    return [L.text(log) for log in logs]


def false_claims(L):
    k = sorted(({3, 5} | set(KNOWN)) - {7, 8, 64, 10**12})
    if not finishes(k, [7, 8, 64, 10**12]):
        rs.fail("the example for the false claims cannot be finished")
    wrong = ["four %s (Search17.nextS %s) (Search17.nextS %s).toList = false" % (k, k, k),
             "run 3 1 8 3 = true"]
    (L.out / "False.lean").write_bytes(("import Run18\nopen Search18\n" + "".join(
        "example : %s := by native_decide\n" % w for w in wrong)).encode())
    p = L.start([L.tool("lean"), "--load-dynlib=" + str(L.out / rs.LIBRARY), "False.lean"], "False.log")
    p.wait(timeout=600)
    refused = L.text("False.log").count("evaluated that the proposition")
    if p.returncode == 0 or refused != len(wrong):
        rs.fail("a false claim was not refused:\n" + L.text("False.log")[:1500])
    print("1. false claims given to Lean: %d, all refused" % len(wrong), flush=True)


def known_answers(L, exe, threads):
    s = sets()
    (L.out / "sets.txt").write_bytes("".join(
        "%s%d %d %s\n" % (kind, r, max(r, 4) - 4, " ".join(map(str, sorted(k)))) for kind, r, k in s).encode())
    n = 4 * threads
    got = "".join(pool(L, [[exe, "sets", "sets.txt", n, i] for i in range(n)], threads))
    a = [x.split()[1:] for x in got.splitlines() if x.startswith("set ")]
    good = [x for x in a if "-" not in x[0]]
    controls = [x for x in a if "-" in x[0]]
    bad = [x for x in good if x[1] != "true"]
    if len(a) != len(s) or bad:
        rs.fail("the search says no to a set that can be finished: %s" % bad[:5])
    print("2. sets that can be finished: %d with three helpers, %d with four, all \"maybe\" (%d of them by the "
          "quick way);\n   controls: %d, of them \"no\": %d"
          % (sum(x[0].endswith("3") for x in good), sum(x[0].endswith("4") for x in good),
             sum(x[2] == "true" for x in good), len(controls), sum(x[1] == "false" for x in controls)),
          flush=True)


def counts(L, exe, helpers, threads):
    what, j, k, parts = {8: ("tally", 3, 1, 12), 9: ("tally", 4, 1, 48), 10: ("levels", 4, 2, 48)}[helpers]
    out = pool(L, [[exe, what, j, k, parts, i] for i in range(parts)], threads)
    rows = [[int(x) for x in o.split()[1:]] for o in out if o.startswith("tally ")]
    if len(rows) != parts:
        rs.fail("a part is missing")
    four, three, drop3, two, drop2, exact, yes = [sum(c) for c in zip(*rows)]
    mine = four if helpers == 10 else three
    print("3. %2d helpers, sets with %s helpers left: Lean %s, C++ %s"
          % (helpers, "four" if helpers == 10 else "three", format(mine, ","), format(CPP[helpers], ",")))
    if helpers < 10:
        print("   sets with two left %s, dropped by rule S1 %s, exact test needed for %s, solutions %d"
              % (format(two, ","), format(drop2, ","), format(exact, ","), yes), flush=True)
    if mine != CPP[helpers] or yes:
        rs.fail("the counts are different")


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("out", metavar="OUT_DIR")
    a.add_argument("--big", action="store_true")
    a.add_argument("--threads", type=int, default=min(6, os.cpu_count() or 1))
    a.add_argument("--lean", help="path of the lean program")
    a = a.parse_args()
    t0 = time.time()
    L = rs.prepare(a.out, a.lean)
    exe = build(L)
    if a.big:
        counts(L, exe, 9, a.threads)
        counts(L, exe, 10, a.threads)
    else:
        false_claims(L)
        known_answers(L, exe, a.threads)
        counts(L, exe, 8, a.threads)
    print("ALL EQUAL, %.0f s" % (time.time() - t0))


if __name__ == "__main__":
    try:
        main()
    except subprocess.TimeoutExpired as e:
        rs.fail(str(e))
