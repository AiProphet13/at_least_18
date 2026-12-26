/-
The search of `Search.lean` skips nothing.

Main results:
* `fast_sound`: if the quick test says "no" for a set, that set cannot be finished with three
  more helpers;
* `search_sound`: if every part of the last level says "no", then the start values 3 and 5 cannot
  be finished with the given number of helpers;
* `bound_from_parts`: then every program of the real 6-register puzzle is that long.
No theorem here runs the big search; the answers of its parts are the hypotheses.
-/
import Search

namespace Search17
open DoubleLilyPad Std

/-! ## 1. Small facts -/

theorem lim_eq : lim60 = lim := by decide
theorem Ts_eq : targets60 = Ts := by decide

theorem mem_Ts {t : Nat} : T60 t ↔ t ∈ Ts := by
  unfold T60; rw [Ts_eq]

theorem isT_iff {v : Nat} : isT v = true ↔ T60 v := by
  rw [mem_Ts]
  simp only [isT, Ts, t1, t2, t3, t4, t5, t6, t7, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Nat.ble_eq, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem isT_false {v : Nat} (h : isT v = false) : ¬ T60 v := by
  intro ht; rw [isT_iff.2 ht] at h; cases h

theorem T_big {t : Nat} (h : T60 t) : 1000000007 ≤ t := min_T60.2 t h
theorem T_pos {t : Nat} (h : T60 t) : 0 < t := by have := T_big h; omega

theorem grp_lt (t : Nat) : grp t < 3 := by
  unfold grp; split
  · omega
  · split <;> omega

/-! ### One instruction with two values -/

/-- `v` comes from `a` and `b` by one instruction, in one order or the other. -/
def Pair (a b v : Nat) : Prop := ∃ o : Op, o.res a b = some v ∨ o.res b a = some v

theorem pair_comm {a b v : Nat} (h : Pair a b v) : Pair b a v := by
  obtain ⟨o, h⟩ := h; exact ⟨o, h.symm⟩

theorem pair_cases {a b v : Nat} (h : Pair a b v) :
    v = a + b ∨ v = a * b ∨ (0 < v ∧ a = v + b) ∨ (0 < v ∧ b = v + a) ∨
      (0 < b ∧ a = v * b) ∨ (0 < a ∧ b = v * a) := by
  obtain ⟨o, h | h⟩ := h <;> cases o
  · exact Or.inl (res_add.1 h)
  · exact Or.inr (Or.inr (Or.inl (res_sub.1 h)))
  · exact Or.inr (Or.inl (res_mul.1 h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (res_div.1 h)))))
  · have := res_add.1 h; exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (res_sub.1 h))))
  · have := res_mul.1 h; exact Or.inr (Or.inl (by rw [Nat.mul_comm]; exact this))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (res_div.1 h)))))

theorem pair_add (a b : Nat) : Pair a b (a + b) := ⟨.add, Or.inl (res_add.2 rfl)⟩
theorem pair_mul (a b : Nat) : Pair a b (a * b) := ⟨.mul, Or.inl (res_mul.2 rfl)⟩
theorem pair_sub {a b v : Nat} (hv : 0 < v) (h : a = v + b) : Pair a b v :=
  ⟨.sub, Or.inl (res_sub.2 ⟨hv, h⟩)⟩
theorem pair_div {a b v : Nat} (hb : 0 < b) (h : a = v * b) : Pair a b v :=
  ⟨.div, Or.inl (res_div.2 ⟨hb, h⟩)⟩

/-- If `t` comes from `a` and `z`, then `z` comes from `t` and `a`. -/
theorem pair_inv {a z t : Nat} (ha : 0 < a) (hz : 0 < z) (ht : 0 < t) (h : Pair a z t) :
    Pair t a z := by
  rcases pair_cases h with e | e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
  · exact pair_sub hz (by omega)
  · exact pair_div ha (by rw [e, Nat.mul_comm])
  · exact pair_comm (pair_sub hz (by omega))
  · rw [e]; exact pair_add t a
  · exact pair_comm (pair_div ht (by rw [e, Nat.mul_comm]))
  · rw [e]; exact pair_mul t a

/-- If `z` comes from `t` and `h`, then `t` comes from `h` and `z`. -/
theorem pair_back {t h z : Nat} (t0 : 0 < t) (h0 : 0 < h) (z0 : 0 < z) (p : Pair t h z) :
    Pair h z t := pair_comm (pair_inv h0 t0 z0 (pair_comm p))

theorem mem_resL_div {a b v : Nat} (ha : 0 < a) (hb : 0 < b) (e : a = v * b) :
    (b < a ∧ a % b = 0 ∧ v = a / b) ∨ (a = b ∧ v = 1) := by
  have hm : a % b = 0 := by rw [e]; exact Nat.mul_mod_left v b
  have hd : a / b = v := by rw [e]; exact Nat.mul_div_cancel v hb
  match v, e with
  | 0, e => rw [Nat.zero_mul] at e; omega
  | 1, e => exact Or.inr ⟨by omega, rfl⟩
  | w + 2, e =>
    refine Or.inl ⟨?_, hm, hd.symm⟩
    have : 2 * b ≤ (w + 2) * b := Nat.mul_le_mul_right b (by omega)
    omega

/-- The list of results is complete. -/
theorem mem_resL {a b v : Nat} (ha : 0 < a) (hb : 0 < b) (hv : v ≤ lim) (h : Pair a b v) :
    v ∈ resL a b := by
  unfold resL
  simp only [List.mem_append]
  rcases pair_cases h with e | e | ⟨h0, e⟩ | ⟨h0, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
  · left; rw [ite_eq_left (by omega)]; simp [e]
  · right; left
    rw [ite_eq_left ((Nat.le_div_iff_mul_le hb).2 (by rw [← e]; exact hv))]; simp [e]
  · right; right
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have : v = a - b := by omega
    simp [this]
  · right; right
    rw [ite_eq_left (by omega)]
    have : v = b - a := by omega
    simp [this]
  · right; right
    rcases mem_resL_div ha hb e with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left h2]; simp [h3]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp [h2]
  · right; right
    rcases mem_resL_div hb ha e with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, ite_eq_left h2]; simp [h3]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp [h2]

theorem anyRes_eq (a b : Nat) (p : Nat → Bool) : anyRes a b p = (resL a b).any p := by
  unfold anyRes resL
  by_cases h1 : a + b ≤ lim <;> by_cases h2 : a ≤ lim / b <;> by_cases h3 : a < b <;>
    by_cases h4 : b < a <;> by_cases h5 : b % a = 0 <;> by_cases h6 : a % b = 0 <;>
    simp [h1, h2, h3, h4, h5, h6]

theorem foldRes_eq {σ : Type} (a b : Nat) (f : σ → Nat → σ) (s : σ) :
    foldRes a b f s = (resL a b).foldl f s := by
  unfold foldRes resL
  by_cases h1 : a + b ≤ lim <;> by_cases h2 : a ≤ lim / b <;> by_cases h3 : a < b <;>
    by_cases h4 : b < a <;> by_cases h5 : b % a = 0 <;> by_cases h6 : a % b = 0 <;>
    simp [h1, h2, h3, h4, h5, h6]

theorem anyRes_false {a b v : Nat} {p : Nat → Bool} (h : anyRes a b p = false) (ha : 0 < a)
    (hb : 0 < b) (hv : v ≤ lim) (hr : Pair a b v) : p v = false := by
  rw [anyRes_eq, List.any_eq_false] at h
  simpa using h v (mem_resL ha hb hv hr)

/-! ### All pairs of a list -/

/-- All results of two values of the list. -/
def pairL : List Nat → List Nat
  | [] => []
  | x :: xs => (x :: xs).flatMap (resL x) ++ pairL xs

theorem anyPair_eq (p : Nat → Bool) : ∀ K : List Nat, anyPair p K = (pairL K).any p
  | [] => rfl
  | x :: xs => by
    rw [anyPair, pairL, List.any_append, anyPair_eq p xs, List.any_flatMap]
    simp only [anyRes_eq]

theorem foldPair_eq {σ : Type} (f : σ → Nat → σ) :
    ∀ (K : List Nat) (s : σ), foldPair f K s = (pairL K).foldl f s
  | [], _ => rfl
  | x :: xs, s => by
    rw [foldPair, pairL, List.foldl_append, foldPair_eq f xs, List.foldl_flatMap]
    simp only [foldRes_eq]

theorem mem_pairL {a b v : Nat} (h1 : 0 < a) (h2 : 0 < b) (hv : v ≤ lim) (h : Pair a b v) :
    ∀ {K : List Nat}, a ∈ K → b ∈ K → v ∈ pairL K
  | [], ha, _ => by cases ha
  | x :: xs, ha, hb => by
    rw [pairL, List.mem_append]
    rcases List.mem_cons.1 ha with ha' | ha'
    · left; exact List.mem_flatMap.2 ⟨b, hb, by rw [← ha']; exact mem_resL h1 h2 hv h⟩
    · rcases List.mem_cons.1 hb with hb' | hb'
      · left
        exact List.mem_flatMap.2 ⟨a, ha, by rw [← hb']; exact mem_resL h2 h1 hv (pair_comm h)⟩
      · right; exact mem_pairL h1 h2 hv h ha' hb'

/-- A value one instruction away from `K` is in `K` or among the results.  (A zero gives nothing
new.) -/
theorem one_mem {K : List Nat} {v : Nat} (h : One lim60 (fun x => x ∈ K) v) :
    v ∈ K ∨ v ∈ pairL K := by
  obtain ⟨h1, h2, o, a, b, ha, hb, hr⟩ := h
  rw [lim_eq] at h2
  by_cases a0 : 0 < a
  · by_cases b0 : 0 < b
    · exact Or.inr (mem_pairL a0 b0 h2 ⟨o, Or.inl hr⟩ ha hb)
    · left
      have b0 : b = 0 := by omega
      subst b0
      cases o with
      | add => have e := res_add.1 hr; rw [e]; exact ha
      | sub => have e := (res_sub.1 hr).2; rw [Nat.add_zero] at e; rw [← e]; exact ha
      | mul => have e := res_mul.1 hr; rw [Nat.mul_zero] at e; omega
      | div => have e := (res_div.1 hr).1; omega
  · left
    have a0 : a = 0 := by omega
    subst a0
    cases o with
    | add => have e := res_add.1 hr; rw [e, Nat.zero_add]; exact hb
    | sub => have e := res_sub.1 hr; omega
    | mul => have e := res_mul.1 hr; rw [Nat.zero_mul] at e; omega
    | div =>
      obtain ⟨b0, e⟩ := res_div.1 hr
      have : 1 * b ≤ v * b := Nat.mul_le_mul_right b h1
      omega

/-! ### Lists as sets -/

theorem memb_iff {v : Nat} : ∀ {K : List Nat}, memb v K = true ↔ v ∈ K
  | [] => by simp [memb]
  | x :: xs => by
    by_cases h : v = x
    · simp [memb, h]
    · simp [memb, h, memb_iff (K := xs)]

theorem memb_false {v : Nat} {K : List Nat} (h : memb v K = false) : ¬ v ∈ K := by
  intro hm; rw [memb_iff.2 hm] at h; cases h

theorem mem_ins {h v : Nat} : ∀ {K : List Nat}, v ∈ ins h K ↔ v = h ∨ v ∈ K
  | [] => by simp [ins]
  | x :: xs => by
    rw [ins]; split
    · exact List.mem_cons
    · rw [List.mem_cons, mem_ins (K := xs), List.mem_cons]; exact or_left_comm

theorem mem_norm {v : Nat} : ∀ {K : List Nat}, v ∈ norm K ↔ v ∈ K
  | [] => by simp [norm]
  | x :: xs => by
    have ih := mem_norm (v := v) (K := xs)
    unfold norm at ih ⊢
    rw [List.foldr_cons, mem_ins, ih, List.mem_cons]

theorem cons_eq (K : Key) (h : Nat) :
    (fun x => x ∈ h :: K) = add1 (fun x => x ∈ K) h := by
  funext x; exact propext (List.mem_cons.trans Or.comm)

theorem ins_eq (K : Key) (h : Nat) :
    (fun x => x ∈ ins h K) = add1 (fun x => x ∈ K) h := by
  funext x; exact propext (mem_ins.trans Or.comm)

theorem foldl_max : ∀ (K : List Nat) (m : Nat), m ≤ K.foldl max m ∧
    (∀ x ∈ K, x ≤ K.foldl max m) ∧ (K.foldl max m = m ∨ K.foldl max m ∈ K)
  | [], m => by simp
  | y :: ys, m => by
    obtain ⟨h1, h2, h3⟩ := foldl_max ys (max m y)
    rw [List.foldl_cons]
    refine ⟨by omega, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]; omega
      · exact h2 x hx
    · rcases h3 with h3 | h3
      · by_cases hm : y ≤ m
        · left; omega
        · right; rw [h3]; have : max m y = y := by omega
          rw [this]; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem _ h3

theorem isMax_maxL {K : Key} (h : 2 ≤ maxL K) : IsMax (fun x => x ∈ K) (maxL K) := by
  obtain ⟨_, h2, h3⟩ := foldl_max K 0
  unfold maxL at h ⊢
  exact ⟨h3.resolve_left (by omega), h2⟩

theorem hasAll_iff {K : Key} : hasAll K = true ↔ Has T60 (fun x => x ∈ K) := by
  unfold hasAll Has
  rw [List.all_eq_true]
  constructor
  · intro h t ht; exact memb_iff.1 (h t (mem_Ts.1 ht))
  · intro h t ht; exact memb_iff.2 (h t (mem_Ts.2 ht))

theorem hasAll_false {K : Key} (h : hasAll K = false) : ¬ Has T60 (fun x => x ∈ K) := by
  intro hh; rw [hasAll_iff.2 hh] at h; cases h

theorem noT_iff {K : Key} (h : noT K = true) : ∀ t, T60 t → ¬ t ∈ K := by
  intro t ht hk
  unfold noT at h
  have := List.all_eq_true.1 h t hk
  rw [isT_iff.2 ht] at this
  cases this

theorem foldl_insert {c : Nat → Bool} : ∀ (l : List Nat) (s : HashSet Nat) (v : Nat),
    v ∈ l.foldl (fun s v => if c v then s else s.insert v) s ↔ v ∈ s ∨ (v ∈ l ∧ c v = false)
  | [], s, v => by simp
  | x :: xs, s, v => by
    rw [List.foldl_cons, foldl_insert xs]
    by_cases hc : c x = true
    · rw [ite_eq_left hc, List.mem_cons]
      constructor
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, h'⟩
      · rintro (h | ⟨h | h, h'⟩)
        · exact Or.inl h
        · rw [h, hc] at h'; cases h'
        · exact Or.inr ⟨h, h'⟩
    · have hc' : c x = false := by simpa using hc
      rw [ite_eq_right hc, HashSet.mem_insert, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨h, h'⟩)
        · have e : x = v := by simpa using h
          rw [← e]; exact Or.inr ⟨Or.inl rfl, hc'⟩
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, h'⟩
      · rintro (h | ⟨h | h, h'⟩)
        · exact Or.inl (Or.inr h)
        · left; left; simp [h]
        · exact Or.inr ⟨h, h'⟩

/-- `nextS` finds every helper. -/
theorem next_mem {K : Key} {h : Nat} (hh : Next lim60 T60 (fun x => x ∈ K) h) : h ∈ nextS K := by
  unfold nextS
  rw [foldPair_eq, foldl_insert (c := fun v => memb v K || isT v)]
  refine Or.inr ⟨(one_mem hh.1).resolve_left hh.2.1, ?_⟩
  have h1 : memb h K = false := by
    cases e : memb h K with
    | false => rfl
    | true => exact absurd (memb_iff.1 e) hh.2.1
  have h2 : isT h = false := by
    cases e : isT h with
    | false => rfl
    | true => exact absurd (isT_iff.1 e) hh.2.2
  simp [h1, h2]

/-- No new target among the results: the list is closed. -/
theorem closed_of_anyPair {K : Key} (h : anyPair (fun v => isT v && !memb v K) K = false) :
    Close lim60 T60 (fun x => x ∈ K) = fun x => x ∈ K := by
  refine close_eq_self ?_
  intro t ht ho
  rcases one_mem ho with h1 | h1
  · exact h1
  · rw [anyPair_eq, List.any_eq_false] at h
    have h2 := h t h1
    rw [isT_iff.2 ht] at h2
    refine memb_iff.1 ?_
    simpa using h2

theorem closeL_eq (K : Key) :
    (fun x => x ∈ closeL lim60 targets60 K) = Close lim60 T60 (fun x => x ∈ K) := by
  funext x; exact propext mem_closeL

theorem closeQ_eq (K : Key) :
    (fun x => x ∈ closeQ K) = Close lim60 T60 (fun x => x ∈ K) := by
  unfold closeQ
  split
  · rw [← closeL_eq]; funext x; exact propext mem_norm
  · rename_i h
    exact (closed_of_anyPair (by simpa using h)).symm

theorem child_eq (K : Key) (h : Nat) :
    (fun x => x ∈ child K h) = Close lim60 T60 (add1 (fun x => x ∈ K) h) := by
  unfold child; rw [closeQ_eq, ins_eq]

/-! ### S1 as a test, and the plain tests -/

theorem drop_sound {r : Nat} {K : Key} (h : drop r K = true) :
    ¬ Reach lim60 T60 r (fun x => x ∈ K) := by
  unfold drop at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h2, hm⟩, hn⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := thresholds_60 (noT_iff hn) (isMax_maxL h2) h2
  match r, hm with
  | 1, hm => exact a1 hm
  | 2, hm => exact a2 hm
  | 3, hm => exact a3 hm
  | 4, hm => exact a4 hm
  | 0, hm => exact absurd hm (Nat.not_lt_zero _)
  | n + 5, hm => exact absurd hm (Nat.not_lt_zero _)

theorem any_false {α : Type} [BEq α] [LawfulBEq α] [Hashable α] {s : HashSet α} {p : α → Bool}
    (h : s.any p = false) {x : α} (hx : x ∈ s) : p x = false := by
  cases e : p x with
  | false => rfl
  | true =>
    have : s.any p = true := HashSet.any_eq_true_iff_exists_mem.2 ⟨x, hx, e⟩
    rw [h] at this; cases this

theorem last1_sound {Y : Key} (h : last1 Y = false) : ¬ Reach lim60 T60 1 (fun x => x ∈ Y) := by
  unfold last1 at h
  split at h
  · rename_i hd; exact drop_sound hd
  · rw [Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := h
    rintro (hall | ⟨v, hv, hall⟩)
    · exact hasAll_false h1 hall
    · have h3 := any_false h2 (next_mem hv)
      simp only [Bool.and_eq_false_iff] at h3
      have hall' : Has T60 (Close lim60 T60 (fun x => x ∈ v :: Y)) := by
        rw [cons_eq]; exact hall
      rcases h3 with h3 | h3
      · -- no new target from two values of Y, none from v and another value
        rw [Bool.or_eq_false_iff] at h3
        have h4 : anyPair (fun w => isT w && !memb w (v :: Y)) (v :: Y) = false := by
          rw [anyPair, Bool.or_eq_false_iff]
          refine ⟨h3.2, ?_⟩
          have h5 := h3.1
          rw [anyPair_eq, List.any_eq_false] at h5 ⊢
          intro w hw hc
          refine h5 w hw ?_
          rw [Bool.and_eq_true] at hc ⊢
          refine ⟨hc.1, ?_⟩
          cases hm : memb w Y with
          | false => rfl
          | true =>
            rw [memb_iff.2 (List.mem_cons_of_mem v (memb_iff.1 hm))] at hc
            exact absurd hc.2 (by simp)
        rw [closed_of_anyPair h4] at hall'
        refine hasAll_false h1 ?_
        intro t ht
        rcases List.mem_cons.1 (hall' t ht) with e | e
        · rw [e] at ht; exact absurd ht hv.2.2
        · exact e
      · refine hasAll_false h3 ?_
        rw [closeL_eq]; exact hall'

theorem slow2_sound {X : Key} (h : slow2 X = false) : ¬ Reach lim60 T60 2 (fun x => x ∈ X) := by
  unfold slow2 at h
  split at h
  · rename_i hd; exact drop_sound hd
  · rw [Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := h
    rintro (hall | ⟨v, hv, hr⟩)
    · exact hasAll_false h1 hall
    · have h3 := last1_sound (any_false h2 (next_mem hv))
      rw [child_eq] at h3
      exact h3 hr

/-! ## 2. Two helpers left, for sets

`D X i z`: `z` and a value of `X` give a target of group `i`, or `z` alone does (`z + z`).
`S i z`: the same with a target of another group instead of a value of `X`.
Together these are the inverse sets `B_i(X)` of the rule S2. -/

def D (X : VSet) (i z : Nat) : Prop :=
  ∃ t, T60 t ∧ grp t = i ∧ ((∃ a, X a ∧ Pair t a z) ∨ z + z = t)

def S (i z : Nat) : Prop :=
  ∃ t a, T60 t ∧ grp t = i ∧ T60 a ∧ grp a ≠ i ∧ Pair t a z

/-- `h` and some `z` give two targets of two different groups. -/
def PP (h : Nat) : Prop :=
  ∃ z t u, 0 < z ∧ T60 t ∧ T60 u ∧ grp t ≠ grp u ∧ Pair h z t ∧ Pair h z u

/-- `h` gives a target together with some `z` that lies in two of the sets `S`. -/
def HS (h : Nat) : Prop :=
  ∃ z i j t, 0 < z ∧ z ≤ lim ∧ i ≠ j ∧ S i z ∧ S j z ∧ T60 t ∧ Pair t z h

theorem solves_DS {X : VSet} {i h : Nat} (hX : ∀ x, X x → 0 < x) (h0 : 0 < h)
    (hs : Solves T60 X grp i h) : D X i h ∨ S i h := by
  obtain ⟨t, ht, hi, ⟨x, hx, hr⟩ | hr | hr⟩ := hs
  · have tp : 0 < t := T_pos ht
    have xp : 0 < x := by
      rcases hx with hx | hx
      · exact hX x hx
      · exact T_pos hx.1
    have p : Pair t x h := by
      rcases hr with e | e | e | e | e | e
      · exact pair_sub h0 e.symm
      · exact pair_comm (pair_sub h0 e.symm)
      · rw [e]; exact pair_add t x
      · exact pair_div xp e.symm
      · exact pair_comm (pair_div tp e.symm)
      · rw [e]; exact pair_mul t x
    rcases hx with hx | hx
    · exact Or.inl ⟨t, ht, hi, Or.inl ⟨x, hx, p⟩⟩
    · exact Or.inr ⟨t, x, ht, hi, hx.1, hx.2, p⟩
  · exact Or.inl ⟨t, ht, hi, Or.inr (by omega)⟩
  · exact absurd hr.symm (C4_60 t ht h)

/-- A target made from `h` alone is `h + h`. -/
theorem pair_self {h t : Nat} (h0 : 0 < h) (ht : T60 t) (p : Pair h h t) : h + h = t := by
  have tb := T_big ht
  rcases pair_cases p with e | e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
  · exact e.symm
  · exact absurd e (C4_60 t ht h)
  · omega
  · omega
  · have : 2 * h ≤ t * h := Nat.mul_le_mul_right h (by omega)
    omega
  · have : 2 * h ≤ t * h := Nat.mul_le_mul_right h (by omega)
    omega

/-- **Two helpers left.**  `X` holds no target and all three groups are forcing.  If two more
helpers can finish `X`, then a value `h` one instruction away from `X` lies in one of the sets
`D`, `S`, `PP`, `HS` and can be the first of the two, or some `z` lies in `D` for one group and in
`D` or `S` for another one. -/
theorem two_left {X : VSet} (hpos : ∀ x, X x → 0 < x) {p : Nat} (hp : X p)
    (hno : ∀ t, T60 t → ¬ X t) (hf : ∀ i, i < 3 → Forcing lim60 T60 X grp i)
    (hr : Reach lim60 T60 2 X) :
    (∃ h, Next lim60 T60 X h ∧ ((∃ i, D X i h ∨ S i h) ∨ PP h ∨ HS h) ∧
      Reach lim60 T60 1 (Close lim60 T60 (add1 X h))) ∨
    (∃ z i j, 0 < z ∧ z ≤ lim ∧ i ≠ j ∧ D X i z ∧ (D X j z ∨ S j z)) := by
  have hp0 := hpos p hp
  have ht1 : T60 1000000007 := min_T60.1
  rcases (completion_iff_reach hno ⟨_, ht1⟩).2 hr with ⟨h1, hh1, hall⟩ | ⟨h1, h2, hh1, hh2, hall⟩
  · -- one helper is enough
    have s := solves_of_close (hf _ (grp_lt _)) hp hp0 (fun t ht _ => hno t ht) hh1.2.2
      (hall _ ht1) ht1 rfl
    exact Or.inl ⟨h1, hh1, Or.inl ⟨_, solves_DS hpos hh1.1.1 s⟩, Or.inl hall⟩
  · have r1 : Reach lim60 T60 1 (Close lim60 T60 (add1 X h1)) := Or.inr ⟨h2, hh2, hall⟩
    by_cases hs : ∃ i, i < 3 ∧ Solves T60 X grp i h1
    · obtain ⟨i, _, hs⟩ := hs
      exact Or.inl ⟨h1, hh1, Or.inl ⟨i, solves_DS hpos hh1.1.1 hs⟩, r1⟩
    · have h1p : 0 < h1 := hh1.1.1
      have h2p : 0 < h2 := hh2.1.1
      have h2l : h2 ≤ lim := by have := hh2.1.2.1; rwa [lim_eq] at this
      -- no target appears right after h1
      have hnc : ∀ t, T60 t → ¬ Close lim60 T60 (add1 X h1) t := fun t ht hcl =>
        hs ⟨grp t, grp_lt t, solves_of_close (hf _ (grp_lt t)) hp hp0 (fun t ht _ => hno t ht)
          hh1.2.2 hcl ht rfl⟩
      have h2X : ¬ X h2 := fun hk => hh2.2.1 (Close.base (Or.inl hk))
      have hty : ∀ i, i < 3 → Solves T60 X grp i h2 ∨ ∃ t, T60 t ∧ grp t = i ∧ Pair h1 h2 t := by
        intro i hi
        have ⟨t, ht, hg⟩ : ∃ t, T60 t ∧ grp t = i := by
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with e | e | e <;> rw [e]
          · exact ⟨t1, mem_Ts.2 (by decide), by decide⟩
          · exact ⟨t4, mem_Ts.2 (by decide), by decide⟩
          · exact ⟨t6, mem_Ts.2 (by decide), by decide⟩
        rcases group_type (hf i hi) hp hp0 hno hh1.2.2 hh2.2.2 (close_flat (hall t ht)) ht hg
          with h | h | h
        · exact absurd ⟨i, hi, h⟩ hs
        · exact Or.inl h
        · exact Or.inr h
      -- two groups made from the pair
      have two12 : ∀ i j, i ≠ j → (∃ t, T60 t ∧ grp t = i ∧ Pair h1 h2 t) →
          (∃ t, T60 t ∧ grp t = j ∧ Pair h1 h2 t) → PP h1 := by
        rintro i j hij ⟨t, ht, hg, p⟩ ⟨u, hu, hg', p'⟩
        exact ⟨h2, t, u, h2p, ht, hu, by rw [hg, hg']; exact hij, p, p'⟩
      -- two groups made with h2
      have two2 : ∀ i j, i ≠ j → Solves T60 X grp i h2 → Solves T60 X grp j h2 →
          (∃ h, Next lim60 T60 X h ∧ ((∃ i, D X i h ∨ S i h) ∨ PP h ∨ HS h) ∧
            Reach lim60 T60 1 (Close lim60 T60 (add1 X h))) ∨
          (∃ z i j, 0 < z ∧ z ≤ lim ∧ i ≠ j ∧ D X i z ∧ (D X j z ∨ S j z)) := by
        intro i j hij si sj
        have si := solves_DS hpos h2p si
        have sj := solves_DS hpos h2p sj
        by_cases ho : One lim60 X h2
        · -- then h2 can be made first, and h1 after it
          refine Or.inl ⟨h2, ⟨ho, h2X, hh2.2.2⟩, Or.inl ⟨i, si⟩, Or.inr ⟨h1,
            ⟨one_mono (fun x hx => Close.base (Or.inl hx)) hh1.1, ?_, hh1.2.2⟩,
            fun t ht => close_swap (hall t ht)⟩⟩
          intro hc
          rcases close_sub hc with (hc | hc) | hc
          · exact hh1.2.1 hc
          · exact hh2.2.1 (Close.base (Or.inr hc.symm))
          · exact hh1.2.2 hc
        · -- look at the first target that is made
          have key : ∃ t, T60 t ∧ One lim60 (add1 (add1 X h1) h2) t := by
            have hX : ∀ t, T60 t → ¬ add1 (add1 X h1) h2 t := by
              intro t ht hx
              rcases hx with (hx | hx) | hx
              · exact hno t ht hx
              · rw [hx] at ht; exact hh1.2.2 ht
              · rw [hx] at ht; exact hh2.2.2 ht
            obtain ⟨t, ht, ho⟩ := first_of_group (g := T60) hX (close_flat (hall _ ht1)) ht1
            refine ⟨t, ht, one_mono ?_ ho⟩
            intro x hx
            rcases hx with hx | hx
            · exact hx
            · exact absurd hx.1 hx.2
          obtain ⟨t, ht, h1t, htl, o, a, b, ha, hb, hr⟩ := key
          have tp := T_pos ht
          -- one of the two values is h2
          have ⟨y, hy, p⟩ : ∃ y, add1 (add1 X h1) h2 y ∧ Pair y h2 t := by
            rcases ha with ha | ha
            · rcases hb with hb | hb
              · exact absurd (Close.step (Close.base ha) (Close.base hb) ht h1t htl hr) (hnc t ht)
              · rw [hb] at hr; exact ⟨a, Or.inl ha, o, Or.inl hr⟩
            · rw [ha] at hr; exact ⟨b, hb, o, Or.inr hr⟩
          have done : D X (grp t) h2 →
              (∃ z i j, 0 < z ∧ z ≤ lim ∧ i ≠ j ∧ D X i z ∧ (D X j z ∨ S j z)) := by
            intro d
            by_cases hk : grp t = i
            · exact ⟨h2, grp t, j, h2p, h2l, by rw [hk]; exact hij, d, sj⟩
            · exact ⟨h2, grp t, i, h2p, h2l, hk, d, si⟩
          rcases hy with (hy | hy) | hy
          · exact Or.inr (done ⟨t, ht, rfl, Or.inl ⟨y, hy, pair_inv (hpos y hy) h2p tp p⟩⟩)
          · rw [hy] at p
            rcases si with si | si
            · exact Or.inr ⟨h2, i, j, h2p, h2l, hij, si, sj⟩
            · rcases sj with sj | sj
              · exact Or.inr ⟨h2, j, i, h2p, h2l, hij.symm, sj, Or.inr si⟩
              · exact Or.inl ⟨h1, hh1, Or.inr (Or.inr ⟨h2, i, j, t, h2p, h2l, hij, si, sj, ht,
                  pair_inv h2p h1p tp (pair_comm p)⟩), r1⟩
          · rw [hy] at p
            exact Or.inr (done ⟨t, ht, rfl, Or.inr (pair_self h2p ht p)⟩)
      -- among three groups two are alike
      rcases hty 0 (by omega) with a0 | a0 <;> rcases hty 1 (by omega) with a1 | a1 <;>
        rcases hty 2 (by omega) with a2 | a2
      · exact two2 0 1 (by omega) a0 a1
      · exact two2 0 1 (by omega) a0 a1
      · exact two2 0 2 (by omega) a0 a2
      · exact Or.inl ⟨h1, hh1, Or.inr (Or.inl (two12 1 2 (by omega) a1 a2)), r1⟩
      · exact two2 1 2 (by omega) a1 a2
      · exact Or.inl ⟨h1, hh1, Or.inr (Or.inl (two12 0 2 (by omega) a0 a2)), r1⟩
      · exact Or.inl ⟨h1, hh1, Or.inr (Or.inl (two12 0 1 (by omega) a0 a1)), r1⟩
      · exact Or.inl ⟨h1, hh1, Or.inr (Or.inl (two12 0 1 (by omega) a0 a1)), r1⟩

/-! ## 3. From `K` to `K + h` -/

theorem one_add1 {K : VSet} {h v : Nat} (ho : One lim60 (add1 K h) v) :
    One lim60 K v ∨ ∃ x, (K x ∨ x = h) ∧ Pair h x v := by
  obtain ⟨h1, h2, o, a, b, ha, hb, hr⟩ := ho
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl ⟨h1, h2, o, a, b, ha, hb, hr⟩
    · rw [hb] at hr; exact Or.inr ⟨a, Or.inl ha, o, Or.inr hr⟩
  · rw [ha] at hr; exact Or.inr ⟨b, hb, o, Or.inl hr⟩

/-- If `h` lies in none of the inverse sets of `K`, all groups are forcing for `K + h` too. -/
theorem forcing_step {K : VSet} {h : Nat} (hpos : ∀ x, K x → 0 < x) (h0 : 0 < h)
    (hf : ∀ i, i < 3 → Forcing lim60 T60 K grp i) (hn : ∀ i, ¬ D K i h ∧ ¬ S i h) :
    ∀ i, i < 3 → Forcing lim60 T60 (add1 K h) grp i := by
  intro i hi t ht hg ho
  have tp := T_pos ht
  have ho' : One lim60 (add1 (Avail T60 K grp i) h) t := by
    refine one_mono ?_ ho
    intro x hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
    · exact Or.inl (Or.inr hx)
  rcases one_add1 ho' with h1 | ⟨x, hx, p⟩
  · exact hf i hi t ht hg h1
  · rcases hx with (hx | hx) | hx
    · exact (hn i).1 ⟨t, ht, hg, Or.inl ⟨x, hx, pair_inv (hpos x hx) h0 tp (pair_comm p)⟩⟩
    · exact (hn i).2 ⟨t, x, ht, hg, hx.1, hx.2, pair_inv (T_pos hx.1) h0 tp (pair_comm p)⟩
    · rw [hx] at p
      exact (hn i).1 ⟨t, ht, hg, Or.inr (pair_self h0 ht p)⟩

/-- Then `K + h` is closed. -/
theorem closed_step {K : VSet} {h : Nat} (hpos : ∀ x, K x → 0 < x) (h0 : 0 < h)
    (hf : ∀ i, i < 3 → Forcing lim60 T60 K grp i) (hn : ∀ i, ¬ D K i h ∧ ¬ S i h) :
    Close lim60 T60 (add1 K h) = add1 K h := by
  refine close_eq_self ?_
  intro t ht ho
  refine absurd ?_ (forcing_step hpos h0 hf hn (grp t) (grp_lt t) t ht rfl)
  exact one_mono (fun x hx => Or.inl hx) ho

/-- **The step from `K` to `K + h`.**  `k1` and `k2` speak about `K` only and are checked once;
`h1` and `h2` are the checks for this `h`.  If all are met, two more helpers cannot finish. -/
theorem quiet_step {K : VSet} {h p : Nat} (hpos : ∀ x, K x → 0 < x) (hp : K p)
    (hno : ∀ t, T60 t → ¬ K t) (hf : ∀ i, i < 3 → Forcing lim60 T60 K grp i)
    (hh : Next lim60 T60 K h)
    (k1 : ∀ v, Next lim60 T60 K v → (∀ i, ¬ D K i v ∧ ¬ S i v) ∧ ¬ PP v ∧ ¬ HS v)
    (k2 : ∀ z i j, z ≤ lim → i ≠ j → D K i z → ¬ D K j z ∧ ¬ S j z)
    (h1 : ∀ x v, (K x ∨ x = h) → Pair h x v → v ≤ lim →
      (∀ i, ¬ D K i v ∧ ¬ S i v) ∧ ¬ PP v ∧ ¬ HS v ∧ ∀ t, T60 t → ¬ Pair t h v)
    (h2 : ∀ t z, T60 t → Pair t h z → z ≤ lim →
      ¬ Next lim60 T60 K z ∧ ∀ j, j ≠ grp t → ¬ D K j z ∧ ¬ S j z) :
    ¬ Reach lim60 T60 2 (Close lim60 T60 (add1 K h)) := by
  have h0 : 0 < h := hh.1.1
  have hn := (k1 h hh).1
  rw [closed_step hpos h0 hf hn]
  intro hr
  have hpos' : ∀ x, add1 K h x → 0 < x := by
    intro x hx
    rcases hx with hx | hx
    · exact hpos x hx
    · rw [hx]; exact h0
  have hno' : ∀ t, T60 t → ¬ add1 K h t := by
    intro t ht hx
    rcases hx with hx | hx
    · exact hno t ht hx
    · rw [hx] at ht; exact hh.2.2 ht
  -- the inverse set of K + h: that of K, and what h gives
  have split : ∀ i z, D (add1 K h) i z → D K i z ∨ ∃ t, T60 t ∧ grp t = i ∧ Pair t h z := by
    rintro i z ⟨t, ht, hg, ⟨a, ha | ha, q⟩ | e⟩
    · exact Or.inl ⟨t, ht, hg, Or.inl ⟨a, ha, q⟩⟩
    · rw [ha] at q; exact Or.inr ⟨t, ht, hg, q⟩
    · exact Or.inl ⟨t, ht, hg, Or.inr e⟩
  rcases two_left hpos' (p := p) (Or.inl hp) hno' (forcing_step hpos h0 hf hn) hr with
    ⟨v, hv, hc, _⟩ | ⟨z, i, j, z0, zl, hij, di, dj⟩
  · have vl : v ≤ lim := by have := hv.1.2.1; rwa [lim_eq] at this
    rcases one_add1 hv.1 with ho | ⟨x, hx, q⟩
    · have nv : Next lim60 T60 K v := ⟨ho, fun hk => hv.2.1 (Or.inl hk), hv.2.2⟩
      obtain ⟨b1, b2, b3⟩ := k1 v nv
      rcases hc with ⟨i, d | s⟩ | c | c
      · rcases split i v d with d | ⟨t, ht, _, q⟩
        · exact (b1 i).1 d
        · exact (h2 t v ht q vl).1 nv
      · exact (b1 i).2 s
      · exact b2 c
      · exact b3 c
    · obtain ⟨b1, b2, b3, b4⟩ := h1 x v hx q vl
      rcases hc with ⟨i, d | s⟩ | c | c
      · rcases split i v d with d | ⟨t, ht, _, q'⟩
        · exact (b1 i).1 d
        · exact b4 t ht q'
      · exact (b1 i).2 s
      · exact b2 c
      · exact b3 c
  · rcases split i z di with di | ⟨t, ht, hg, q⟩
    · rcases dj with dj | dj
      · rcases split j z dj with dj | ⟨u, hu, hg', q'⟩
        · exact (k2 z i j zl hij di).1 dj
        · exact ((h2 u z hu q' zl).2 i (by rw [hg']; exact hij)).1 di
      · exact (k2 z i j zl hij di).2 dj
    · have hjt : j ≠ grp t := by rw [hg]; exact hij.symm
      rcases dj with dj | dj
      · rcases split j z dj with dj | ⟨u, hu, hg', q'⟩
        · exact ((h2 t z ht q zl).2 j hjt).1 dj
        · exact (k1 h hh).2.1 ⟨z, t, u, z0, ht, hu, by rw [hg, hg']; exact hij,
            pair_back (T_pos ht) h0 z0 q, pair_back (T_pos hu) h0 z0 q'⟩
      · exact ((h2 t z ht q zl).2 j hjt).2 dj

/-! ## 4. The tables of the program are complete -/

theorem mem_gl {t : Nat} (h : T60 t) : t ∈ gl (grp t) := by
  have key : ∀ t ∈ Ts, t ∈ gl (grp t) := by decide
  exact key t (mem_Ts.1 h)

theorem mem_half {t z : Nat} (h : T60 t) (e : z + z = t) : z ∈ half (grp t) := by
  have key : ∀ t ∈ Ts, t % 2 = 0 → t / 2 ∈ half (grp t) := by decide
  have : z = t / 2 := by omega
  rw [this]; exact key t (mem_Ts.1 h) (by omega)

theorem mem_dl {K : Key} {i z : Nat} (hpos : ∀ x, x ∈ K → 0 < x) (hz : z ≤ lim)
    (h : D (fun x => x ∈ K) i z) : z ∈ dl K i := by
  obtain ⟨t, ht, hg, ⟨a, ha, p⟩ | e⟩ := h
  · refine List.mem_append_right _ ?_
    exact List.mem_flatMap.2 ⟨t, by rw [← hg]; exact mem_gl ht,
      List.mem_flatMap.2 ⟨a, ha, mem_resL (T_pos ht) (hpos a ha) hz p⟩⟩
  · refine List.mem_append_left _ ?_
    rw [← hg]; exact mem_half ht e

theorem S_lt {i z : Nat} (h : S i z) : i < 3 := by
  obtain ⟨t, _, _, hg, _⟩ := h
  rw [← hg]; exact grp_lt t

theorem D_lt {X : VSet} {i z : Nat} (h : D X i z) : i < 3 := by
  obtain ⟨t, _, hg, _⟩ := h
  rw [← hg]; exact grp_lt t

theorem mem_sl {i z : Nat} (hz : z ≤ lim) (h : S i z) : z ∈ sl i := by
  obtain ⟨t, a, ht, hg, ha, hga, p⟩ := h
  refine List.mem_flatMap.2 ⟨t, by rw [← hg]; exact mem_gl ht,
    List.mem_flatMap.2 ⟨a, ?_, mem_resL (T_pos ht) (T_pos ha) hz p⟩⟩
  exact List.mem_filter.2 ⟨mem_Ts.1 ha, by simpa using hga⟩

theorem mem_hsl {h : Nat} (hh : h ≤ lim) (hs : HS h) : h ∈ hsl := by
  obtain ⟨z, i, j, t, z0, zl, hij, si, sj, ht, p⟩ := hs
  have li := S_lt si
  have lj := S_lt sj
  have mi := mem_sl zl si
  have mj := mem_sl zl sj
  have hz : z ∈ ssl := by
    unfold ssl
    rw [List.mem_append, List.mem_filter, List.mem_filter, Bool.or_eq_true, memb_iff, memb_iff]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi with e | e | e <;> rcases hj with e' | e' | e' <;> rw [e] at mi hij <;>
      rw [e'] at mj hij
    · exact absurd rfl hij
    · exact Or.inl ⟨mi, Or.inl mj⟩
    · exact Or.inl ⟨mi, Or.inr mj⟩
    · exact Or.inl ⟨mj, Or.inl mi⟩
    · exact absurd rfl hij
    · exact Or.inr ⟨mi, mj⟩
    · exact Or.inl ⟨mj, Or.inr mi⟩
    · exact Or.inr ⟨mj, mi⟩
    · exact absurd rfl hij
  exact List.mem_flatMap.2 ⟨z, hz, List.mem_flatMap.2 ⟨t, mem_Ts.1 ht,
    mem_resL (T_pos ht) z0 hh p⟩⟩

/-! ### Two numbers that give two targets of two different groups

There are only half sums and half differences.  For the other pairs of operations the text's
"no solution" becomes a finite check: a number between two neighbours. -/

theorem no_sub_mul {t u b0 z : Nat} (h1 : b0 * (b0 + t) < u) (h2 : u < (b0 + 1) * (b0 + 1 + t)) :
    u ≠ z * (z + t) := by
  intro e
  by_cases hz : z ≤ b0
  · have := Nat.mul_le_mul hz (Nat.add_le_add_right hz t); omega
  · have hz' : b0 + 1 ≤ z := by omega
    have := Nat.mul_le_mul hz' (Nat.add_le_add_right hz' t); omega

theorem mono_half {x y t : Nat} (h : x ≤ y) (ht : 2 * y ≤ t) : x * (t - x) ≤ y * (t - y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ht
  have e1 : 2 * (x + d) + c - x = x + 2 * d + c := by omega
  have e2 : 2 * (x + d) + c - (x + d) = x + d + c := by omega
  rw [e1, e2]
  have e3 : x * (x + 2 * d + c) = x * x + 2 * (x * d) + x * c := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm]
  have e4 : (x + d) * (x + d + c) = x * x + 2 * (x * d) + x * c + (d * d + d * c) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm d x]; omega
  omega

theorem no_add_mul {t u b0 a b : Nat} (hs : t = a + b) (h1 : b0 * (t - b0) < u)
    (h2 : u < (b0 + 1) * (t - (b0 + 1))) (h3 : 2 * (b0 + 1) ≤ t) : u ≠ a * b := by
  -- the smaller one of the two is enough
  have key : ∀ b, 2 * b ≤ t → u ≠ b * (t - b) := by
    intro b hb e
    by_cases hz : b ≤ b0
    · have := mono_half hz (t := t) (by omega); omega
    · have := mono_half (x := b0 + 1) (y := b) (t := t) (by omega) hb; omega
  by_cases hab : b ≤ a
  · have e : t - b = a := by omega
    have := key b (by omega)
    rw [e, Nat.mul_comm] at this; exact this
  · have e : t - a = b := by omega
    have := key a (by omega)
    rwa [e] at this

theorem no_add_mul_big {t u a b : Nat} (hs : t = a + b) (h : t * t < 4 * u) : u ≠ a * b := by
  have key : ∀ b d : Nat, 4 * (b * (b + d)) ≤ (b + d + b) * (b + d + b) := by
    intro b d
    have e1 : b * (b + d) = b * b + b * d := Nat.mul_add b b d
    have e2 : (b + d + b) * (b + d + b) = 4 * (b * b) + 4 * (b * d) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d b]; omega
    omega
  intro e
  by_cases hab : b ≤ a
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have := key b d
    rw [Nat.mul_comm] at e
    rw [hs] at h; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hab)
    have := key a d
    rw [hs, Nat.add_comm a (a + d)] at h; omega

/-- The numbers `b0` for "sum and product" and for "difference and product". -/
def amTab : List Nat := [0, 500, 1000, 288230, 156335596]
def smTab : List Nat := [0, 499, 999, 288230, 233641857, 233641856, 135002367]

theorem am_check : ∀ t ∈ Ts, ∀ u ∈ Ts, grp t ≠ grp u → t * t < 4 * u ∨
    ∃ b0 ∈ amTab, b0 * (t - b0) < u ∧ u < (b0 + 1) * (t - (b0 + 1)) ∧ 2 * (b0 + 1) ≤ t := by
  decide

theorem sm_check : ∀ t ∈ Ts, ∀ u ∈ Ts, grp t ≠ grp u →
    ∃ b0 ∈ smTab, b0 * (b0 + t) < u ∧ u < (b0 + 1) * (b0 + 1 + t) := by
  decide

theorem mod_check : ∀ t ∈ Ts, ∀ u ∈ Ts, grp t ≠ grp u →
    t % (u + 1) ≠ 0 ∧ t % (u - 1) ≠ 0 ∧ t % u ≠ 0 := by
  decide

section
variable {t u a b : Nat} (ht : T60 t) (hu : T60 u) (hg : grp t ≠ grp u)
include ht hu hg

/-- `t = a + b` and `u = a * b` -/
theorem bad1 (e : t = a + b) (e' : u = a * b) : False := by
  rcases am_check t (mem_Ts.1 ht) u (mem_Ts.1 hu) hg with h | ⟨b0, _, h1, h2, h3⟩
  · exact no_add_mul_big e h e'
  · exact no_add_mul e h1 h2 h3 e'

/-- `t = a + b` and `a = u * b` -/
theorem bad2 (e : t = a + b) (e' : a = u * b) : False := by
  refine (mod_check t (mem_Ts.1 ht) u (mem_Ts.1 hu) hg).1 ?_
  have : t = b * (u + 1) := by rw [e, e', Nat.mul_add, Nat.mul_one, Nat.mul_comm]
  rw [this]; exact Nat.mul_mod_left b (u + 1)

/-- `t = a * b` and `a = u + b` -/
theorem bad3 (e : t = a * b) (e' : a = u + b) : False := by
  obtain ⟨b0, _, h1, h2⟩ := sm_check u (mem_Ts.1 hu) t (mem_Ts.1 ht) (Ne.symm hg)
  refine no_sub_mul h1 h2 (z := b) ?_
  rw [e, e', Nat.mul_comm, Nat.add_comm]

/-- `t = a * b` and `a = u * b` -/
theorem bad4 (e : t = a * b) (e' : a = u * b) : False := by
  refine (mod_check t (mem_Ts.1 ht) u (mem_Ts.1 hu) hg).2.2 ?_
  have : t = b * b * u := by rw [e, e', Nat.mul_assoc, Nat.mul_comm]
  rw [this]; exact Nat.mul_mod_left (b * b) u

/-- `a = t + b` and `a = u * b` -/
theorem bad5 (e : a = t + b) (e' : a = u * b) : False := by
  refine (mod_check t (mem_Ts.1 ht) u (mem_Ts.1 hu) hg).2.1 ?_
  have up := T_big hu
  have h : t = b * (u - 1) := by
    obtain ⟨w, hw⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
    rw [hw] at e' ⊢
    rw [Nat.add_mul, Nat.one_mul] at e'
    rw [Nat.add_sub_cancel, Nat.mul_comm]; omega
  rw [h]; exact Nat.mul_mod_left b (u - 1)

end

theorem grow {t b : Nat} (ht : T60 t) : 2 * b ≤ t * b :=
  Nat.mul_le_mul_right b (by have := T_big ht; omega)

theorem pp_half {h z t u : Nat} (h0 : 0 < h) (z0 : 0 < z) (ht : T60 t) (hu : T60 u)
    (hg : grp t ≠ grp u) (p : Pair h z t) (q : Pair h z u) :
    2 * h = t + u ∨ 2 * h + u = t ∨ 2 * h + t = u := by
  have hg' := Ne.symm hg
  have tp := T_pos ht
  have up := T_pos hu
  have gt1 := grow (b := h) ht
  have gt2 := grow (b := z) ht
  have gu1 := grow (b := h) hu
  have gu2 := grow (b := z) hu
  have same : t = u → False := fun e => hg (by rw [e])
  rcases pair_cases p with e | e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;>
    rcases pair_cases q with e' | e' | ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, e'⟩
  -- t = h + z
  · exact (same (by omega)).elim
  · exact (bad1 ht hu hg e e').elim
  · omega
  · omega
  · exact (bad2 ht hu hg e e').elim
  · exact (bad2 ht hu hg (a := z) (b := h) (by omega) e').elim
  -- t = h * z
  · exact (bad1 hu ht hg' e' e).elim
  · exact (same (by rw [e, e'])).elim
  · exact (bad3 ht hu hg e e').elim
  · exact (bad3 ht hu hg (a := z) (b := h) (by rw [e, Nat.mul_comm]) e').elim
  · exact (bad4 ht hu hg e e').elim
  · exact (bad4 ht hu hg (a := z) (b := h) (by rw [e, Nat.mul_comm]) e').elim
  -- h = t + z
  · omega
  · exact (bad3 hu ht hg' e' e).elim
  · exact (same (by omega)).elim
  · omega
  · exact (bad5 ht hu hg e e').elim
  · omega
  -- z = t + h
  · omega
  · exact (bad3 hu ht hg' (a := z) (b := h) (by rw [e', Nat.mul_comm]) e).elim
  · omega
  · exact (same (by omega)).elim
  · omega
  · exact (bad5 ht hu hg (a := z) (b := h) e e').elim
  -- h = t * z
  · exact (bad2 hu ht hg' e' e).elim
  · exact (bad4 hu ht hg' e' e).elim
  · exact (bad5 hu ht hg' e' e).elim
  · omega
  · exact (same (Nat.eq_of_mul_eq_mul_right z0 (by rw [← e, ← e']))).elim
  · omega
  -- z = t * h
  · exact (bad2 hu ht hg' (a := z) (b := h) (by omega) e).elim
  · exact (bad4 hu ht hg' (a := z) (b := h) (by rw [e', Nat.mul_comm]) e).elim
  · omega
  · exact (bad5 hu ht hg' (a := z) (b := h) e' e).elim
  · omega
  · exact (same (Nat.eq_of_mul_eq_mul_right h0 (by rw [← e, ← e']))).elim

theorem mem_ppl {h : Nat} (h0 : 0 < h) (hp : PP h) : h ∈ ppl := by
  obtain ⟨z, t, u, z0, ht, hu, hg, p, q⟩ := hp
  have add : ∀ t u, T60 t → T60 u → grp t ≠ grp u → u < t → (t + u) % 2 = 0 →
      (h = (t + u) / 2 ∨ h = (t - u) / 2) → h ∈ ppl := by
    intro t u ht hu hg hlt h2 hh
    refine List.mem_flatMap.2 ⟨t, mem_Ts.1 ht, List.mem_flatMap.2 ⟨u, mem_Ts.1 hu, ?_⟩⟩
    rw [ite_eq_left ⟨hlt, hg, h2⟩]
    simpa using hh
  have hne : t ≠ u := fun e => hg (by rw [e])
  rcases pp_half h0 z0 ht hu hg p q with e | e | e
  · rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact add u t hu ht (Ne.symm hg) hl (by omega) (Or.inl (by omega))
    · exact add t u ht hu hg hl (by omega) (Or.inl (by omega))
  · exact add t u ht hu hg (by omega) (by omega) (Or.inr (by omega))
  · exact add u t hu ht (Ne.symm hg) (by omega) (by omega) (Or.inr (by omega))

/-! ### Reading the tables -/

theorem not_mem_ofList {l : List Nat} {v : Nat} (h : (HashSet.ofList l).contains v = false) :
    ¬ v ∈ l := by
  intro hm
  rw [HashSet.contains_ofList] at h
  rw [List.contains_iff_mem.2 hm] at h
  cases h

/-- Not in the fixed table: none of the fixed cases. -/
theorem fix_false {v : Nat} (h0 : 0 < v) (hv : v ≤ lim) (h : ¬ v ∈ fixL) :
    (∀ i, ¬ S i v) ∧ ¬ PP v ∧ ¬ HS v := by
  unfold fixL at h
  simp only [List.mem_append, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, fun hp => h1 (mem_ppl h0 hp), fun hs => h2 (mem_hsl hv hs)⟩
  intro i hs
  have hi := S_lt hs
  have hm := mem_sl hv hs
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with e | e | e <;> rw [e] at hm
  · exact h3 hm
  · exact h4 hm
  · exact h5 hm

theorem soHas_false {i j z : Nat} (h : soHas i z = false) (hi : i < 3) (hz : z ≤ lim)
    (hij : j ≠ i) : ¬ S j z := by
  intro hs
  have hj := S_lt hs
  have hm := mem_sl hz hs
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have e' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  unfold soHas so0 so1 so2 at h
  rcases e with e | e | e <;> rcases e' with e' | e' | e' <;> rw [e] at h hij <;>
    rw [e'] at hm hij
  · exact absurd rfl hij
  · exact not_mem_ofList h (List.mem_append_left _ hm)
  · exact not_mem_ofList h (List.mem_append_right _ hm)
  · exact not_mem_ofList h (List.mem_append_left _ hm)
  · exact absurd rfl hij
  · exact not_mem_ofList h (List.mem_append_right _ hm)
  · exact not_mem_ofList h (List.mem_append_left _ hm)
  · exact not_mem_ofList h (List.mem_append_right _ hm)
  · exact absurd rfl hij

theorem foldl_min : ∀ (K : List Nat) (m : Nat), K.foldl min m ≤ m ∧ ∀ x ∈ K, K.foldl min m ≤ x
  | [], m => by simp
  | y :: ys, m => by
    obtain ⟨h1, h2⟩ := foldl_min ys (min m y)
    rw [List.foldl_cons]
    refine ⟨by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · rw [hx]; omega
    · exact h2 x hx

theorem minL_le {K : List Nat} {m : Nat} : minL K m ≤ m := (foldl_min K m).1
theorem minL_mem {K : List Nat} {m x : Nat} (h : x ∈ K) : minL K m ≤ x := (foldl_min K m).2 x h

/-! ### The table of the values that belong to `K` -/

/-- What one step of `addD` does when the flag stays down. -/
theorem addD_step {i x : Nat} {s : HashMap Nat Nat × Bool} (h : (addD i s x).2 = false) :
    s.2 = false ∧ (addD i s x).1[x]? = some i ∧ soHas i x = false ∧
      ∀ z j : Nat, s.1[z]? = some j → (addD i s x).1[z]? = some j := by
  obtain ⟨m, c⟩ := s
  unfold addD at h ⊢
  by_cases hs : soHas i x = true
  · simp only [hs, ite_true] at h; cases h
  · have hs' : soHas i x = false := by simpa using hs
    simp only [hs'] at h ⊢
    cases e : m[x]? with
    | some j =>
      simp only [e] at h ⊢
      by_cases hj : j = i
      · simp only [hj, ite_true] at h ⊢
        refine ⟨by simpa using h, by simp [e, hj], trivial, fun z k hz => by simpa using hz⟩
      · simp [hj] at h
    | none =>
      simp only [e] at h ⊢
      refine ⟨by simpa using h, by simp, trivial, ?_⟩
      intro z k hz
      have hxz : ¬ x = z := by intro hx; rw [← hx, e] at hz; cases hz
      have hz' : m[z]? = some k := by simpa using hz
      simp [HashMap.getElem?_insert, hxz, hz']

theorem addD_foldl {i : Nat} : ∀ (l : List Nat) (s : HashMap Nat Nat × Bool),
    (l.foldl (addD i) s).2 = false →
      s.2 = false ∧ (∀ z ∈ l, (l.foldl (addD i) s).1[z]? = some i ∧ soHas i z = false) ∧
        ∀ z j : Nat, s.1[z]? = some j → (l.foldl (addD i) s).1[z]? = some j
  | [], s, h => ⟨h, by simp, fun _ _ h => h⟩
  | x :: xs, s, h => by
    rw [List.foldl_cons] at h ⊢
    obtain ⟨h1, h2, h3⟩ := addD_foldl xs (addD i s x) h
    obtain ⟨g1, g2, g3, g4⟩ := addD_step h1
    refine ⟨g1, ?_, fun z j hz => h3 z j (g4 z j hz)⟩
    intro z hz
    rcases List.mem_cons.1 hz with hz | hz
    · rw [hz]; exact ⟨h3 x i g2, g3⟩
    · exact h2 z hz

theorem buildD_spec {d0 d1 d2 : List Nat} (h : (buildD d0 d1 d2).2 = false) :
    (∀ z ∈ d0, (buildD d0 d1 d2).1[z]? = some 0 ∧ soHas 0 z = false) ∧
    (∀ z ∈ d1, (buildD d0 d1 d2).1[z]? = some 1 ∧ soHas 1 z = false) ∧
    (∀ z ∈ d2, (buildD d0 d1 d2).1[z]? = some 2 ∧ soHas 2 z = false) := by
  unfold buildD at h ⊢
  obtain ⟨h1, h2, h3⟩ := addD_foldl d2 _ h
  obtain ⟨g1, g2, g3⟩ := addD_foldl d1 _ h1
  obtain ⟨_, f2, _⟩ := addD_foldl d0 _ g1
  exact ⟨fun z hz => ⟨h3 z 0 (g3 z 0 (f2 z hz).1), (f2 z hz).2⟩,
    fun z hz => ⟨h3 z 1 (g2 z hz).1, (g2 z hz).2⟩, h2⟩

/-! ## 5. The quick test -/

theorem mem_eh_aux {h z : Nat} : ∀ (L acc : List Nat), (z ∈ acc ∨ ∃ t ∈ L, z ∈ resL t h) →
    z ∈ L.foldl (fun l t => foldRes t h (fun l z => z :: l) l) acc
  | [], acc, hz => by simpa using hz
  | t :: ts, acc, hz => by
    have inner : ∀ (l acc : List Nat), (z ∈ acc ∨ z ∈ l) → z ∈ l.foldl (fun l z => z :: l) acc := by
      intro l
      induction l with
      | nil => intro acc hz; simpa using hz
      | cons x xs ih =>
        intro acc hz
        refine ih _ ?_
        rcases hz with hz | hz
        · exact Or.inl (List.mem_cons_of_mem _ hz)
        · rcases List.mem_cons.1 hz with hz | hz
          · rw [hz]; exact Or.inl List.mem_cons_self
          · exact Or.inr hz
    rw [List.foldl_cons]
    refine mem_eh_aux ts _ ?_
    rw [foldRes_eq]
    rcases hz with hz | ⟨s, hs, hz⟩
    · exact Or.inl (inner _ _ (Or.inl hz))
    · rcases List.mem_cons.1 hs with hs | hs
      · rw [hs] at hz; exact Or.inl (inner _ _ (Or.inr hz))
      · exact Or.inr ⟨s, hs, hz⟩

theorem mem_eh {h t z : Nat} (ht : T60 t) (hz : z ∈ resL t h) : z ∈ eh h :=
  mem_eh_aux Ts [] (Or.inr ⟨t, mem_Ts.1 ht, hz⟩)

theorem fixed_pairs : ∀ a ∈ Ts, ∀ b ∈ Ts, ∀ v ∈ resL a b, isT v = true →
    grp v = grp a ∨ grp v = grp b := by
  decide +kernel

/-- What `pre` checks. -/
theorem pre_spec {K : Key} (h : pre K = true) :
    2 ≤ maxL K ∧ (∀ x, x ∈ K → 0 < x) ∧ (∀ t, T60 t → ¬ t ∈ K) ∧
      ∀ i, i < 3 → Forcing lim60 T60 (fun x => x ∈ K) grp i := by
  unfold pre at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hpos : ∀ x, x ∈ K → 0 < x := by
    intro x hx
    have := List.all_eq_true.1 h2 x hx
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1
  refine ⟨h1, hpos, noT_iff h3, ?_⟩
  intro i _ t ht hg ho
  obtain ⟨_, htl, o, a, b, ha, hb, hr⟩ := ho
  rw [lim_eq] at htl
  -- a value of K and a target of another group
  have mix : ∀ x y, x ∈ K → T60 y → grp y ≠ i → Pair x y t → False := by
    intro x y hx hy hgy p
    have h6 := List.all_eq_true.1 (List.all_eq_true.1 h5 x hx) y (mem_Ts.1 hy)
    have h7 := anyRes_false (by simpa using h6) (hpos x hx) (T_pos hy) htl p
    rw [isT_iff.2 ht, hg] at h7
    exact hgy (Eq.symm (by simpa using h7))
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [anyPair_eq, List.any_eq_false] at h4
    exact h4 t (mem_pairL (hpos a ha) (hpos b hb) htl ⟨o, Or.inl hr⟩ ha hb) (isT_iff.2 ht)
  · exact mix a b ha hb.1 hb.2 ⟨o, Or.inl hr⟩
  · exact mix b a hb ha.1 ha.2 ⟨o, Or.inr hr⟩
  · rcases fixed_pairs a (mem_Ts.1 ha.1) b (mem_Ts.1 hb.1) t
      (mem_resL (T_pos ha.1) (T_pos hb.1) htl ⟨o, Or.inl hr⟩) (isT_iff.2 ht) with e | e
    · exact ha.2 (by rw [← e]; exact hg)
    · exact hb.2 (by rw [← e]; exact hg)

theorem contains_false {s : HashSet Nat} {v : Nat} (h : s.contains v = false) : ¬ v ∈ s := by
  intro hm; rw [HashSet.contains_iff_mem.2 hm] at h; cases h

/-- What the table of `K` tells when its flag is down. -/
theorem table_spec {K : Key} (hpos : ∀ x, x ∈ K → 0 < x)
    (hc : (buildD (dl K 0) (dl K 1) (dl K 2)).2 = false) (i z : Nat) (hz : z ≤ lim)
    (hd : D (fun x => x ∈ K) i z) :
    (buildD (dl K 0) (dl K 1) (dl K 2)).1[z]? = some i ∧ soHas i z = false := by
  obtain ⟨b0, b1, b2⟩ := buildD_spec hc
  have hi := D_lt hd
  have hm := mem_dl hpos hz hd
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with e | e | e <;> rw [e] at hm ⊢
  · exact b0 z hm
  · exact b1 z hm
  · exact b2 z hm

/-- The test for two helpers is right when it says "no". -/
theorem two_sound {X : Key} (h : two X = false) : ¬ Reach lim60 T60 2 (fun x => x ∈ X) := by
  unfold two at h
  split at h
  · rename_i hd; exact drop_sound hd
  · split at h
    · rename_i hp
      obtain ⟨hm2, hpos, hno, hf⟩ := pre_spec hp
      have hmax := isMax_maxL hm2
      simp only at h
      split at h
      · exact slow2_sound h
      · rename_i hc
        have tab := table_spec hpos (by simpa using hc)
        intro hr
        rcases two_left hpos hmax.1 hno hf hr with
          ⟨v, hv, hl, hr1⟩ | ⟨z, i, j, z0, zl, hij, di, dj⟩
        · have vl : v ≤ lim := by have := hv.1.2.1; rwa [lim_eq] at this
          have h1 := any_false h (next_mem hv)
          rw [Bool.and_eq_false_iff] at h1
          rcases h1 with h1 | h1
          · rw [Bool.or_eq_false_iff] at h1
            obtain ⟨f1, f2, f3⟩ := fix_false hv.1.1 vl (not_mem_ofList h1.2)
            rcases hl with ⟨i, d | s⟩ | c | c
            · have h2 := h1.1
              rw [HashMap.contains_eq_isSome_getElem?, (tab i v vl d).1] at h2; cases h2
            · exact f1 i s
            · exact f2 c
            · exact f3 c
          · have h2 := last1_sound h1
            rw [child_eq] at h2
            exact h2 hr1
        · obtain ⟨e1, e2⟩ := tab i z zl di
          rcases dj with dj | dj
          · have := (tab j z zl dj).1
            rw [e1] at this; exact hij (Option.some.inj this)
          · exact soHas_false e2 (D_lt di) zl (Ne.symm hij) dj
    · exact slow2_sound h

theorem slow3_sound {K : Key} (h : slow3 K = false) : ¬ Reach lim60 T60 3 (fun x => x ∈ K) := by
  unfold slow3 at h
  rw [Bool.or_eq_false_iff] at h
  obtain ⟨h1, h2⟩ := h
  rintro (hall | ⟨v, hv, hr⟩)
  · exact hasAll_false h1 hall
  · have h3 := two_sound (any_false h2 (next_mem hv))
    rw [child_eq] at h3
    exact h3 hr

/-- **The quick test is right when it says "no".** -/
theorem fast_sound {K : Key} (h : fast K = false) : ¬ Reach lim60 T60 3 (fun x => x ∈ K) := by
  unfold fast at h
  split at h
  · rename_i hp
    obtain ⟨hm2, hpos, hno, hf⟩ := pre_spec hp
    have hmax := isMax_maxL hm2
    simp only at h
    generalize hb : buildD (dl K 0) (dl K 1) (dl K 2) = b at h
    generalize hlo : minL (dl K 0) (minL (dl K 1) (minL (dl K 2) fixMin)) = lo at h
    split at h
    · exact slow3_sound h
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      obtain ⟨hc1, hc2⟩ := hc
      rw [← hb] at hc1
      obtain ⟨b0, b1, b2⟩ := buildD_spec hc1
      rw [hb] at b0 b1 b2
      -- every member of D is in the table, with its group, and above `lo`
      have hD : ∀ i z, z ≤ lim → D (fun x => x ∈ K) i z →
          b.1[z]? = some i ∧ soHas i z = false ∧ lo ≤ z := by
        intro i z hz hd
        have hi := D_lt hd
        have hm := mem_dl hpos hz hd
        have l0 : lo ≤ minL (dl K 1) (minL (dl K 2) fixMin) := by rw [← hlo]; exact minL_le
        have l1 : minL (dl K 1) (minL (dl K 2) fixMin) ≤ minL (dl K 2) fixMin := minL_le
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with e | e | e <;> rw [e] at hm ⊢
        · exact ⟨(b0 z hm).1, (b0 z hm).2, by rw [← hlo]; exact minL_mem hm⟩
        · exact ⟨(b1 z hm).1, (b1 z hm).2, Nat.le_trans l0 (minL_mem hm)⟩
        · exact ⟨(b2 z hm).1, (b2 z hm).2, Nat.le_trans l0 (Nat.le_trans l1 (minL_mem hm))⟩
      have hfix : ∀ z, z ∈ fixL → lo ≤ z := by
        intro z hz
        have l0 : lo ≤ minL (dl K 1) (minL (dl K 2) fixMin) := by rw [← hlo]; exact minL_le
        exact Nat.le_trans l0 (Nat.le_trans minL_le (Nat.le_trans minL_le (minL_mem hz)))
      have hcont : ∀ i z, z ≤ lim → D (fun x => x ∈ K) i z → b.1.contains z = true := by
        intro i z hz hd
        rw [HashMap.contains_eq_isSome_getElem?, (hD i z hz hd).1]; rfl
      -- what is checked once for K
      have k1 : ∀ v, Next lim60 T60 (fun x => x ∈ K) v →
          (∀ i, ¬ D (fun x => x ∈ K) i v ∧ ¬ S i v) ∧ ¬ PP v ∧ ¬ HS v := by
        intro v hv
        have vl : v ≤ lim := by have := hv.1.2.1; rwa [lim_eq] at this
        have h1 := any_false hc2 (next_mem hv)
        rw [Bool.or_eq_false_iff] at h1
        obtain ⟨f1, f2, f3⟩ := fix_false hv.1.1 vl (not_mem_ofList h1.2)
        refine ⟨fun i => ⟨fun hd => ?_, f1 i⟩, f2, f3⟩
        have := hcont i v vl hd
        rw [h1.1] at this; cases this
      have k2 : ∀ z i j, z ≤ lim → i ≠ j → D (fun x => x ∈ K) i z →
          ¬ D (fun x => x ∈ K) j z ∧ ¬ S j z := by
        intro z i j hz hij hd
        obtain ⟨e1, e2, _⟩ := hD i z hz hd
        refine ⟨fun hd' => ?_, soHas_false e2 (D_lt hd) hz (Ne.symm hij)⟩
        have := (hD j z hz hd').1
        rw [e1] at this
        exact hij (Option.some.inj this)
      rintro (hall | ⟨v, hv, hr⟩)
      · exact hno _ min_T60.1 (hall _ min_T60.1)
      · have hv0 : 0 < v := hv.1.1
        have h2 := any_false h (next_mem hv)
        simp only [Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, Nat.blt_eq] at h2
        have hcl := closed_step hpos hv0 hf (k1 v hv).1
        rcases h2 with ⟨l1, l2⟩ | h2 | h2
        · -- S1: no value of K + v is large enough
          rw [hcl] at hr
          have hmx : IsMax (add1 (fun x => x ∈ K) v) (max (maxL K) v) := by
            constructor
            · by_cases hle : v ≤ maxL K
              · have : max (maxL K) v = maxL K := by omega
                rw [this]; exact Or.inl hmax.1
              · have : max (maxL K) v = v := by omega
                exact Or.inr this
            · intro x hx
              rcases hx with hx | hx
              · have := hmax.2 x hx; omega
              · rw [hx]; omega
          refine (thresholds_60 ?_ hmx (by omega)).2.1 (by omega) hr
          intro t ht hx
          rcases hx with hx | hx
          · exact hno t ht hx
          · rw [hx] at ht; exact hv.2.2 ht
        · -- the quick test for K + v
          unfold loud at h2
          simp only [Bool.or_eq_false_iff] at h2
          obtain ⟨q1, q2⟩ := h2
          refine quiet_step hpos hmax.1 hno hf hv k1 k2 ?_ ?_ hr
          · intro x w hx p hw
            have hx' : x ∈ v :: K := by
              rcases hx with hx | hx
              · exact List.mem_cons_of_mem _ hx
              · rw [hx]; exact List.mem_cons_self
            have x0 : 0 < x := by
              rcases hx with hx | hx
              · exact hpos x hx
              · rw [hx]; exact hv0
            have w0 : 0 < w := by
              rcases pair_cases p with e | e | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, e⟩ | ⟨_, e⟩
              · omega
              · rw [e]; exact Nat.mul_pos hv0 x0
              · exact h
              · exact h
              · exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at e; omega)
              · exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at e; omega)
            have q3 := anyRes_false (by simpa using List.any_eq_false.1 q1 x hx') hv0 x0 hw p
            simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff] at q3
            have small : ∀ {y : Nat}, y ≤ w → Nat.ble y w = false → False := by
              intro y hy hb; rw [Nat.ble_eq_true_of_le hy] at hb; cases hb
            have hlo' : minL (eh v) lo ≤ lo := minL_le
            have nfix : ¬ w ∈ fixL := by
              intro hm
              rcases q3 with q3 | q3
              · exact small (Nat.le_trans hlo' (hfix w hm)) q3
              · exact not_mem_ofList q3.2.1 hm
            obtain ⟨f1, f2, f3⟩ := fix_false w0 hw nfix
            refine ⟨fun i => ⟨fun hd => ?_, f1 i⟩, f2, f3, ?_⟩
            · rcases q3 with q3 | q3
              · exact small (Nat.le_trans hlo' (hD i w hw hd).2.2) q3
              · have := hcont i w hw hd
                rw [q3.1] at this; cases this
            · intro t ht pt
              have hm := mem_eh ht (mem_resL (T_pos ht) hv0 hw pt)
              rcases q3 with q3 | q3
              · exact small (minL_mem hm) q3
              · exact memb_false q3.2.2 hm
          · intro t z ht pt hz
            have q3 := anyRes_false (by simpa using List.any_eq_false.1 q2 t (mem_Ts.1 ht))
              (T_pos ht) hv0 hz pt
            simp only [Bool.or_eq_false_iff] at q3
            obtain ⟨r1, r2, r3⟩ := q3
            refine ⟨fun hn => contains_false r1 (next_mem hn), ?_⟩
            intro j hj
            refine ⟨fun hd => ?_, soHas_false r2 (grp_lt t) hz hj⟩
            rw [(hD j z hz hd).1] at r3
            simp only [bne_eq_false_iff_eq] at r3
            exact hj r3
        · -- the plain test for K + v
          have := two_sound h2
          rw [cons_eq, ← hcl] at this
          exact this hr
  · exact slow3_sound h

/-! ## 6. The levels -/

theorem foldl_keep {α : Type} {f : HashSet Key → α → HashSet Key} {k : Key}
    (mono : ∀ s x, k ∈ s → k ∈ f s x) : ∀ (l : List α) (s : HashSet Key), k ∈ s → k ∈ l.foldl f s
  | [], _, h => h
  | x :: xs, s, h => by rw [List.foldl_cons]; exact foldl_keep mono xs _ (mono s x h)

theorem foldl_hit {α : Type} {f : HashSet Key → α → HashSet Key} {k : Key} {x0 : α}
    (mono : ∀ s x, k ∈ s → k ∈ f s x) (hit : ∀ s, k ∈ f s x0) :
    ∀ (l : List α) (s : HashSet Key), x0 ∈ l → k ∈ l.foldl f s
  | x :: xs, s, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with h | h
    · rw [← h]; exact foldl_keep mono xs _ (hit s)
    · exact foldl_hit mono hit xs _ h

/-- `gather` finds every child that is asked for and is not excluded by S1. -/
theorem gather_mem {sel : Key → Nat → Bool} {r : Nat} {L : List Key} {P : Key} {h : Nat}
    (hP : P ∈ L) (hh : h ∈ nextS P) (hs : sel P h = true) (hd : drop r (child P h) = false) :
    child P h ∈ gather sel r L := by
  unfold gather
  have mono1 : ∀ (P' : Key) (s : HashSet Key) (x : Nat), child P h ∈ s → child P h ∈
      (if sel P' x then (if drop r (child P' x) then s else s.insert (child P' x)) else s) := by
    intro P' s x hk
    split
    · split
      · exact hk
      · exact HashSet.mem_insert.2 (Or.inr hk)
    · exact hk
  refine foldl_hit (x0 := P) ?_ ?_ L ∅ hP
  · intro s P' hk
    simp only [HashSet.fold_eq_foldl_toList]
    exact foldl_keep (mono1 P') _ s hk
  · intro s
    simp only [HashSet.fold_eq_foldl_toList]
    refine foldl_hit (x0 := h) (mono1 P) ?_ _ s (HashSet.mem_toList.2 hh)
    intro s
    simp [hs, hd]

theorem expand_sound {r : Nat} {L : List Key}
    (h : ∀ K ∈ expand r L, ¬ Reach lim60 T60 r (fun x => x ∈ K)) {P : Key} (hP : P ∈ L)
    (ha : hasAll P = false) : ¬ Reach lim60 T60 (r + 1) (fun x => x ∈ P) := by
  rintro (hall | ⟨v, hv, hr⟩)
  · exact hasAll_false ha hall
  · rw [← child_eq] at hr
    cases hd : drop r (child P v) with
    | true => exact drop_sound hd hr
    | false => exact h _ (HashSet.mem_toList.2 (gather_mem hP (next_mem hv) rfl hd)) hr

theorem part_sound {n : Nat} {L : List Key} (hn : 0 < n) (h : ∀ i, i < n → part n i L = false)
    {P : Key} (hP : P ∈ L) (ha : hasAll P = false) :
    ¬ Reach lim60 T60 4 (fun x => x ∈ P) := by
  rintro (hall | ⟨v, hv, hr⟩)
  · exact hasAll_false ha hall
  · rw [← child_eq] at hr
    cases hd : drop 3 (child P v) with
    | true => exact drop_sound hd hr
    | false =>
      have hi : cls n P v < n := Nat.mod_lt _ hn
      have hm := gather_mem (sel := fun Q x => cls n Q x == cls n P v) hP (next_mem hv)
        (by simp) hd
      exact fast_sound (any_false (h _ hi) hm) hr

/-- **The search skips nothing.**  `nh = d + 4` helpers are allowed.  If no set on the levels
`0 .. d` holds all targets and every part of the last level says "no", then the start values 3 and
5 cannot be finished with `nh` helpers. -/
theorem search_sound {nh d n : Nat} (hd : nh = d + 4) (hn : 0 < n)
    (ha : ∀ e, e ≤ d → (alive nh e).any hasAll = false)
    (hp : ∀ i, i < n → part n i (alive nh d) = false) :
    ¬ Reach lim60 T60 nh (fun x => x ∈ [3, 5]) := by
  have key : ∀ k e, e + k = d → ∀ P ∈ alive nh e, ¬ Reach lim60 T60 (nh - e) (fun x => x ∈ P) := by
    intro k
    induction k with
    | zero =>
      intro e he P hP
      have e1 : e = d := by omega
      have e2 : nh - e = 4 := by omega
      rw [e2]
      rw [e1] at hP
      exact part_sound hn hp hP (by simpa using List.any_eq_false.1 (ha d (Nat.le_refl d)) P hP)
    | succ k ih =>
      intro e he P hP
      have e2 : nh - e = nh - (e + 1) + 1 := by omega
      rw [e2]
      refine expand_sound (L := alive nh e) ?_ hP
        (by simpa using List.any_eq_false.1 (ha e (by omega)) P hP)
      exact ih (e + 1) (by omega)
  have := key d 0 (by omega) [3, 5] (by simp [alive])
  rwa [Nat.sub_zero] at this

/-- The start values 3 and 5 are closed. -/
theorem start_eq : Close lim60 T60 S60 = fun x => x ∈ [3, 5] := by
  have e : S60 = fun x => x ∈ [3, 5] := by
    funext x; exact propext ((S60_iff x).trans (by simp))
  rw [e]
  exact closed_of_anyPair (by decide +kernel)

/-- **From the search to the puzzle.**  If the start values cannot be finished with `r` helpers,
every program of the real 6-register puzzle that makes all seven targets has at least `r + 8`
instructions. -/
theorem bound_from_search {r : Nat} (hs : ¬ Reach lim60 T60 r (fun x => x ∈ [3, 5]))
    {R : Regs} {seen : VSet} {m : Nat} (hm : Machine lim60 regs60 R seen m)
    (hall : ∀ t, T60 t → seen t) : r + 8 ≤ m := by
  obtain ⟨A, nt, nh, hp, hle, hs', _⟩ := prog_of_machine (T := T60) hm
  have hA : Has T60 A := fun t ht => hs' t (hall t ht)
  have h7 : targets60.length ≤ nt := by
    refine target_count hp targets60 (by decide) ?_
    intro t ht
    refine ⟨ht, ?_, hA t ht⟩
    intro hS
    have := (S60_iff t).1 hS
    have := T_big (t := t) ht
    omega
  have h7' : 7 ≤ nt := h7
  have h9 : ¬ nh ≤ r := fun h => hs (by rw [← start_eq]; exact reach_of_program hp hA h)
  omega

/-- **What the parts of the search give.** -/
theorem bound_from_parts {nh d n : Nat} (hd : nh = d + 4) (hn : 0 < n)
    (ha : ∀ e, e ≤ d → (alive nh e).any hasAll = false)
    (hp : ∀ i, i < n → part n i (alive nh d) = false)
    {R : Regs} {seen : VSet} {m : Nat} (hm : Machine lim60 regs60 R seen m)
    (hall : ∀ t, T60 t → seen t) : nh + 8 ≤ m :=
  bound_from_search (search_sound hd hn ha hp) hm hall

end Search17
