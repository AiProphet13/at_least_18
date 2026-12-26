/-
The puzzle in a few lines that can be read without any other file, and the result.

`solves p` runs a program `p` and says whether it makes all seven targets.
`at_least_18` : every program that does has at least 18 instructions.
`at_most_23`  : a program with 23 instructions does it.
-/
import AtLeast18

namespace Puzzle

/-! ## The puzzle -/

/-- The instruction `register k := register i  op  register j`. -/
structure Instr where
  op : Char
  i : Fin 6
  j : Fin 6
  k : Fin 6

/-- Six registers.  `none` is an empty register. -/
abbrev Registers := Fin 6 → Option Nat

/-- Register 0 holds 3, register 1 holds 5, the others are empty. -/
def start : Registers := fun r => if r = 0 then some 3 else if r = 1 then some 5 else none

/-- What one operation gives.  0 stands for "not allowed": a difference that is not positive, a
quotient that is not exact, an unknown operation. -/
def value (op : Char) (a b : Nat) : Nat :=
  if op = '+' then a + b
  else if op = '-' then a - b
  else if op = '*' then a * b
  else if op = '/' ∧ b ≠ 0 ∧ a % b = 0 then a / b
  else 0

/-- Every number has to be from 1 to 10^18; anything else is forbidden (`none`). -/
def result (op : Char) (a b : Nat) : Option Nat :=
  if 1 ≤ value op a b ∧ value op a b ≤ 1000000000000000000 then some (value op a b) else none

/-- Run a program: the list of all numbers it makes, or `none` if an instruction is forbidden or
reads an empty register. -/
def run : List Instr → Registers → Option (List Nat)
  | [], _ => some []
  | c :: p, r =>
    match r c.i, r c.j with
    | some a, some b =>
      match result c.op a b with
      | some v =>
        match run p (fun x => if x = c.k then some v else r x) with
        | some made => some (v :: made)
        | none => none
      | none => none
    | _, _ => none

/-- The last two are 2^58 - 1 and 2^58 + 2. -/
def targets : List Nat :=
  [1000000007, 1000000012, 2000000014, 1000000000039, 1000000000044,
   288230376151711743, 288230376151711746]

/-- The program makes all seven targets. -/
def solves (p : List Instr) : Bool :=
  match run p start with
  | some made => targets.all fun t => made.contains t
  | none => false

/-! ## The known program with 23 instructions -/

def known : List Instr :=
  [⟨'+', 1, 0, 2⟩, ⟨'*', 2, 2, 3⟩, ⟨'+', 3, 3, 4⟩, ⟨'*', 4, 4, 4⟩, ⟨'*', 4, 4, 4⟩, ⟨'+', 4, 4, 4⟩,
   ⟨'*', 4, 4, 4⟩, ⟨'/', 0, 0, 5⟩, ⟨'-', 4, 5, 4⟩, ⟨'+', 4, 0, 4⟩, ⟨'-', 2, 5, 5⟩, ⟨'*', 1, 1, 0⟩,
   ⟨'-', 3, 0, 3⟩, ⟨'*', 0, 1, 0⟩, ⟨'*', 0, 2, 0⟩, ⟨'*', 0, 0, 2⟩, ⟨'*', 2, 0, 0⟩, ⟨'+', 0, 5, 0⟩,
   ⟨'*', 2, 2, 2⟩, ⟨'+', 2, 3, 2⟩, ⟨'+', 2, 1, 2⟩, ⟨'+', 0, 1, 1⟩, ⟨'+', 0, 0, 0⟩]

/-- **23 instructions are enough.** -/
theorem at_most_23 : solves known = true ∧ known.length = 23 := by decide

/-! ## From here to the model of the search -/

open DoubleLilyPad

/-- An allowed operation is an operation of the model, with the result in the same range. -/
theorem result_spec {op : Char} {a b v : Nat} (h : result op a b = some v) :
    1 ≤ v ∧ v ≤ lim60 ∧ ∃ o : Op, o.res a b = some v := by
  have hl : lim60 = 1000000000000000000 := by decide
  unfold result at h
  by_cases hv : 1 ≤ value op a b ∧ value op a b ≤ 1000000000000000000
  · rw [ite_eq_left hv] at h
    have e := Option.some.inj h
    rw [e] at hv
    refine ⟨hv.1, by rw [hl]; exact hv.2, ?_⟩
    have h1 := hv.1
    unfold value at e
    by_cases c1 : op = '+'
    · rw [ite_eq_left c1] at e; exact ⟨.add, by rw [← e]; rfl⟩
    rw [ite_eq_right c1] at e
    by_cases c2 : op = '-'
    · rw [ite_eq_left c2] at e
      exact ⟨.sub, by simp only [Op.res]; rw [ite_eq_left (by omega), e]⟩
    rw [ite_eq_right c2] at e
    by_cases c3 : op = '*'
    · rw [ite_eq_left c3] at e; exact ⟨.mul, by rw [← e]; rfl⟩
    rw [ite_eq_right c3] at e
    by_cases c4 : op = '/' ∧ b ≠ 0 ∧ a % b = 0
    · rw [ite_eq_left c4] at e
      exact ⟨.div, by simp only [Op.res]; rw [ite_eq_left ⟨Nat.pos_of_ne_zero c4.2.1, c4.2.2⟩, e]⟩
    rw [ite_eq_right c4] at e
    omega
  · rw [ite_eq_right hv] at h; cases h

/-- A program that runs is a run of the model, and the model has seen every number it makes. -/
theorem run_spec {R0 : Regs} : ∀ (p : List Instr) {R : Regs} {seen : VSet} {n : Nat} {made : List Nat},
    Machine lim60 R0 R seen n → run p R = some made →
    ∃ R' seen', Machine lim60 R0 R' seen' (n + p.length) ∧ (∀ x, seen x → seen' x) ∧
      ∀ v ∈ made, seen' v
  | [], R, seen, n, made, hm, h => by
    have e := Option.some.inj h
    subst e
    exact ⟨R, seen, hm, fun _ hx => hx, fun v hv => by cases hv⟩
  | c :: p, R, seen, n, made, hm, h => by
    unfold run at h
    split at h
    · rename_i a b ha hb
      split at h
      · rename_i v hv
        obtain ⟨h1, h2, o, ho⟩ := result_spec hv
        split at h
        · rename_i made' hr
          have e := Option.some.inj h
          subst e
          obtain ⟨R', seen', hm', hs, hmade⟩ := run_spec p (Machine.step hm ha hb ho h1 h2) hr
          refine ⟨R', seen', ?_, fun x hx => hs x (Or.inl hx), ?_⟩
          · have e : n + (c :: p).length = n + 1 + p.length := by
              rw [List.length_cons]; omega
            rw [e]; exact hm'
          · intro x hx
            rcases List.mem_cons.1 hx with hx | hx
            · exact hs x (Or.inr hx)
            · exact hmade x hx
        · cases h
      · cases h
    · cases h

/-- **Every program that makes all seven targets has at least 18 instructions.** -/
theorem at_least_18 (p : List Instr) (h : solves p = true) : 18 ≤ p.length := by
  unfold solves at h
  split at h
  · rename_i made hr
    have hs : start = regs60 := rfl
    rw [hs] at hr
    obtain ⟨R', seen', hm, _, hmade⟩ := run_spec p Machine.start hr
    have hall : ∀ t, T60 t → seen' t := by
      intro t ht
      have e : targets60 = targets := by decide
      have ht' : t ∈ targets := by rw [← e]; exact ht
      exact hmade t (List.contains_iff_mem.1 (List.all_eq_true.1 h t ht'))
    have := Search18.at_least_18 hm hall
    omega
  · cases h

end Puzzle

#print axioms Puzzle.at_most_23
#print axioms Puzzle.at_least_18
