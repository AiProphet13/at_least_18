/-
From the answers of the search to the theorem about the puzzle.

`run j k n i` is a plain program: part `i` (of `n`) of the search with `j + k + 4` helpers.  `false`
means "no": no choice of helpers in this part makes all targets.  If all `n` parts say "no", every
program of the real 6-register puzzle that makes all seven targets has at least `j + k + 12`
instructions.
-/
import Proof18

namespace Search18
open DoubleLilyPad Search17

/-- The parts `0 .. m - 1` say "no". -/
def Upto (j k n m : Nat) : Prop := ∀ i, i < m → run j k n i = false

theorem no_part (j k n : Nat) : Upto j k n 0 := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem one_more {j k n m : Nat} (h : Upto j k n m) (hm : run j k n m = false) :
    Upto j k n (m + 1) := by
  intro i hi
  by_cases e : i = m
  · rw [e]; exact hm
  · exact h i (by omega)

/-- **The answers of the search give the bound.** -/
theorem bound_of_runs {j k n : Nat} (hn : 0 < n) (h : Upto j k n n) {R : Regs} {seen : VSet}
    {m : Nat} (hm : Machine lim60 regs60 R seen m) (hall : ∀ t, T60 t → seen t) :
    j + k + 12 ≤ m :=
  bound_from_runs hn h hm hall

end Search18
