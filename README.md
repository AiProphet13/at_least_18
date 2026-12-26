# 18 ≤ L ≤ 23

L is the number of instructions of the shortest program for the puzzle below. **Every program has at least 18 instructions, and one with 23 is known.** Both are theorems in Lean 4. For the 18, Lean checked the proof that the search behind it skips nothing, and Lean ran the search. The 192 answers of that long calculation are taken on trust (see "What you have to trust").

AI sessions wrote the search and the proof, and ran them. No human has reviewed them.

## The puzzle

There are six registers. The first holds 3, the second holds 5, the others are empty. One instruction takes the numbers in two registers (or one number twice), adds, subtracts, multiplies or divides them, and writes the result into a register. Every result has to be a whole number from 1 to 10^18, so a division has to be exact. A program is a plain list of instructions, without loops or jumps. It must make all seven of these numbers, in any order; a number counts as made even if its register is overwritten later:

    1000000007    1000000012    2000000014    1000000000039    1000000000044    2^58 - 1    2^58 + 2

How few instructions are enough?

## What Lean says

`Puzzle.lean` describes the puzzle as a small interpreter, about 50 lines that can be read without any other file. It ends with two theorems:

```lean
theorem at_least_18 (p : List Instr) (h : solves p = true) : 18 ≤ p.length

theorem at_most_23 : solves known = true ∧ known.length = 23
```

## How it works

1. Seven instructions make the seven targets. All others make "helper" numbers. So a program with 17 or fewer instructions has at most 10 helpers.
2. The search goes through every possible choice of 10 helpers and finds none that works. The search for 17 stored all sets of numbers of one level; for 18 that would be about 300 million sets. This one stores none: helpers are added in one fixed order (always the smallest one that is possible at that moment), so every set comes up once. `Order.lean` proves that no solution is lost that way.
3. Two rules keep it short:
   * If the numbers so far are too small to reach the targets with the helpers that are left, the branch is dropped (rule S1).
   * When two helpers are left, one of them must stand out: it gives a target together with a number that is already there or with another target, or it lies in a small fixed table. So most sets are settled by a few dozen look-ups. What is known about a set is handed on to the next one, and only what is new is looked up (`Quiet.lean`).
4. `Proof18.lean` proves that the search skips nothing. The main theorem is `bound_of_runs` in `Run18.lean`: if all parts of the search answer "no", the bound holds. It is proved for any number of helpers from four on.
5. The search is compiled and run inside Lean, in 192 parts. Each of the 192 answers becomes a small theorem, and `AtLeast18.lean` puts them together.

## What you have to trust

* **Lean's kernel and its three standard axioms**, as for most theorems in Lean. A second kernel also checked `bound_of_runs` and everything it uses.
* **192 computed answers.** Lean did not check the long calculation step by step. It ran the compiled search and believed its answers (`native_decide`). It lists each one as an extra assumption, and `#print axioms` shows them. So you also trust Lean's compiler, the C compiler that comes with it, the computer, and that `run_search.py` hands Lean the program compiled from `Search18.lean`.
* **The statement.** Only you can decide whether `Puzzle.lean` says what you think the puzzle is.

## Check it yourself

    python run_search.py ../out

`../out` stands for any new folder outside this one. You need Python 3.8 or newer and Lean 4.36.0-rc1; the Lean installer `elan` gets that version by itself. The run took 25 minutes on a laptop with Windows 11, with 6 processes of about 340 MB each. If it is stopped, the same command goes on where it was. It ends with `ALL PASS`.

* `python run_search.py ../out --trial` does the same for 9 helpers and "at least 17", in about a minute.
* `python run_search.py ../out --sample 12` runs 12 parts of the real case and estimates the time for the rest.
* `python compare.py ../out` runs the comparisons below for 8 helpers (about a minute); `python compare.py ../out --big` makes the counts for 9 and 10 helpers (about a minute).

The scripts also have lines for Linux and macOS, but nobody has tried them there.

## Same numbers as an older C++ search

"At least 17" was first found with a C++ program ([60-bit-lower-bound-17](https://github.com/AiProphet13/60-bit-lower-bound-17)) and then proved in Lean with another search ([at_least_17](https://github.com/AiProphet13/at_least_17)). The C++ program is not proved, and it shares no code with the Lean searches. It and this search find the same numbers of sets:

| Helpers in all | Helpers left | C++ | Lean |
|---|---|---|---|
| 8 | three | 297,358 | 297,358 |
| 9 | three | 8,684,434 | 8,684,434 |
| 10 | four | 8,760,038 | 8,760,038 |

The C++ number in the last row is its count of all sets after 6 helpers, from a run for 8 helpers in all without rule S1. With four helpers left, the rule drops none of them.

Also checked: 164 sets that can be finished with three or four more helpers (the search must never say "no" to them, and it does not), 20 such sets with one needed number taken away (always "no"), and two false claims, which Lean refused. The outputs are in `COMPARE-RESULT.txt`.

## What this does not show

* Nothing about 19 instructions or more. Whether the shortest program has 18, 19, ... or 23 is open.
* No second program has answered the whole question for 10 helpers. The C++ search was run to the end for 9 helpers only; for 10 it was timed on a 0.1 % sample (about 44 hours projected).
* Nothing about other start numbers, targets or limits.
* Whether anybody has done this before. The literature was not searched.

## Files

| File | What it is |
|---|---|
| `Puzzle.lean` | the puzzle and the two theorems; start here |
| `AtLeast18.lean` | puts the 192 answers together |
| `Run18.lean` | from the answers to the bound (`bound_of_runs`) |
| `Search18.lean` | the search |
| `Proof18.lean`, `Tools18.lean`, `Quiet.lean`, `Order.lean` | the search skips nothing |
| `DoubleLilyPad.lean`, `Search.lean`, `Proof.lean` | the model of the puzzle, rule S1, and what both searches share; the same files as in at_least_17 |
| `run_search.py`, `RESULT.json` | checks everything; the result of the full run |
| `compare.py`, `Compare.lean`, `COMPARE-RESULT.txt` | the comparisons; not part of the proof |
| `AtLeast17.lean` | the theorem of `--trial` |
| `MANIFEST.sha256`, `lean-toolchain`, `LICENSE` | checksums, the Lean version, MIT licence |
