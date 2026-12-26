/-
Double Lily Pad: the two pruning rules S1 and S2 behind the lower bound 17 <= L_min of the
60-bit puzzle, stated and proved in Lean 4.  Core Lean only: this file imports nothing.

The text these theorems follow is in the public repository `60-bit-lower-bound-17`:
`task3-double-lilypad/LEMMAS-V3.md` (S1 and S2) and `task1/PROOF-SKETCH.md` (the setting, the
canonical form L1 and the last-helper search L3).
`STATEMENTS-VS-TEXT.md` puts every statement of this file beside that text.
-/

namespace DoubleLilyPad

/-! ## 1. The setting -/

/-- A set of numbers, for example "the values that are available". -/
abbrev VSet := Nat → Prop

/-- The four operations of the puzzle. -/
inductive Op where
  | add | sub | mul | div
  deriving DecidableEq, Repr

/-- The result of the instruction `a op b`, if it is allowed: a difference has to be positive
and a quotient has to be exact. -/
def Op.res : Op → Nat → Nat → Option Nat
  | .add, a, b => some (a + b)
  | .sub, a, b => if b < a then some (a - b) else none
  | .mul, a, b => some (a * b)
  | .div, a, b => if 0 < b ∧ a % b = 0 then some (a / b) else none

/-- `v` is one instruction away from `K`: `v = a op b` with `a`, `b` in `K` and `1 ≤ v ≤ lim`. -/
def One (lim : Nat) (K : VSet) (v : Nat) : Prop :=
  1 ≤ v ∧ v ≤ lim ∧ ∃ (o : Op) (a b : Nat), K a ∧ K b ∧ o.res a b = some v

/-- `K + h`. -/
def add1 (K : VSet) (h : Nat) : VSet := fun x => K x ∨ x = h

/-- `close(K)`: `K` plus every target that becomes computable in one instruction, repeated until
nothing changes (the least set with that property). -/
inductive Close (lim : Nat) (T K : VSet) : Nat → Prop
  | base {v : Nat} : K v → Close lim T K v
  | step {o : Op} {a b t : Nat} : Close lim T K a → Close lim T K b → T t → 1 ≤ t → t ≤ lim →
      o.res a b = some t → Close lim T K t

/-- `next(K)`: the new values that are no targets and are one instruction away from `K`. -/
def Next (lim : Nat) (T K : VSet) (h : Nat) : Prop := One lim K h ∧ ¬ K h ∧ ¬ T h

/-- `X` holds all targets. -/
def Has (T X : VSet) : Prop := ∀ t, T t → X t

/-- All targets can be produced from the closed set `K` with at most `r` further helpers, in the
canonical form of the text: each helper is taken from `next`, then the set is closed again.
(The word "closed" matters: for a set that is not closed this notion is stricter, because no target
may be taken before the first helper.  See `reach_of_program_closed`.) -/
def Reach (lim : Nat) (T : VSet) : Nat → VSet → Prop
  | 0, K => Has T K
  | r + 1, K => Has T K ∨ ∃ h, Next lim T K h ∧ Reach lim T r (Close lim T (add1 K h))

/-- `m` is the smallest element of `X`. -/
def IsMin (X : VSet) (m : Nat) : Prop := X m ∧ ∀ x, X x → m ≤ x

/-- `m` is the largest element of `X`: this is `M(K)` of the text. -/
def IsMax (X : VSet) (m : Nat) : Prop := X m ∧ ∀ x, X x → x ≤ m

/-- `c` is the cube root of `n`, rounded up. -/
def IsCbrtCeil (n c : Nat) : Prop := n ≤ c ^ 3 ∧ ∀ d, n ≤ d ^ 3 → c ≤ d

/-! ## 2. Small facts about instructions and closures -/

theorem res_add {a b v : Nat} : Op.add.res a b = some v ↔ v = a + b := by
  simp [Op.res, eq_comm]

theorem res_mul {a b v : Nat} : Op.mul.res a b = some v ↔ v = a * b := by
  simp [Op.res, eq_comm]

theorem res_sub {a b v : Nat} : Op.sub.res a b = some v ↔ 0 < v ∧ a = v + b := by
  simp only [Op.res]
  split
  · simp only [Option.some.injEq]; omega
  · constructor
    · intro h; cases h
    · intro h; omega

theorem res_div {a b v : Nat} : Op.div.res a b = some v ↔ 0 < b ∧ a = v * b := by
  simp only [Op.res]
  constructor
  · intro h
    split at h
    · rename_i hc
      have hv : a / b = v := by simpa using h
      have e := Nat.div_add_mod a b
      rw [hc.2, hv, Nat.add_zero] at e
      exact ⟨hc.1, by rw [Nat.mul_comm]; exact e.symm⟩
    · cases h
  · rintro ⟨hb, rfl⟩
    have h1 : v * b % b = 0 := Nat.mul_mod_left v b
    have h2 : v * b / b = v := Nat.mul_div_cancel v hb
    simp [hb, h1, h2]

theorem one_mono {lim : Nat} {X Y : VSet} (h : ∀ x, X x → Y x) {v : Nat} :
    One lim X v → One lim Y v := by
  rintro ⟨h1, h2, o, a, b, ha, hb, hr⟩
  exact ⟨h1, h2, o, a, b, h a ha, h b hb, hr⟩

theorem close_sub {lim : Nat} {T X : VSet} {v : Nat} (h : Close lim T X v) : X v ∨ T v := by
  cases h with
  | base h => exact Or.inl h
  | step _ _ ht _ _ _ => exact Or.inr ht

theorem close_absorb {lim : Nat} {T X Y : VSet} (h : ∀ x, X x → Close lim T Y x) {v : Nat}
    (hv : Close lim T X v) : Close lim T Y v := by
  induction hv with
  | base hx => exact h _ hx
  | step _ _ ht h1 h2 hr iha ihb => exact Close.step iha ihb ht h1 h2 hr

/-- A closure is closed: every target one instruction away is already in it. -/
theorem close_closed {lim : Nat} {T X : VSet} {t : Nat} (ht : T t)
    (h : One lim (Close lim T X) t) : Close lim T X t := by
  obtain ⟨h1, h2, o, a, b, ha, hb, hr⟩ := h
  exact Close.step ha hb ht h1 h2 hr

/-- **The first target of a group.** If the closure of `X` holds a target of the group `g` and
`X` itself holds none, then some target of `g` is one instruction away from `X` together with the
targets outside `g`. -/
theorem first_of_group {lim : Nat} {T X g : VSet} (hX : ∀ t, g t → ¬ X t) {v : Nat}
    (hv : Close lim T X v) :
    g v → ∃ t, g t ∧ One lim (fun x => X x ∨ (T x ∧ ¬ g x)) t := by
  induction hv with
  | base hx => intro hg; exact absurd hx (hX _ hg)
  | @step o a b t ha hb ht h1 h2 hr iha ihb =>
    intro hg
    by_cases hga : g a
    · exact iha hga
    · by_cases hgb : g b
      · exact ihb hgb
      · refine ⟨t, hg, h1, h2, o, a, b, ?_, ?_, hr⟩
        · exact (close_sub ha).elim Or.inl (fun hT => Or.inr ⟨hT, hga⟩)
        · exact (close_sub hb).elim Or.inl (fun hT => Or.inr ⟨hT, hgb⟩)

/-- One instruction from values up to `B` gives at most `max(B*B, 2*B)`. -/
theorem one_le {lim : Nat} {X : VSet} {B v : Nat} (hB : ∀ x, X x → x ≤ B) (h : One lim X v) :
    v ≤ max (B * B) (2 * B) := by
  obtain ⟨_, _, o, a, b, ha, hb, hr⟩ := h
  have ha' := hB a ha
  have hb' := hB b hb
  cases o with
  | add => have e := res_add.1 hr; omega
  | sub => have e := (res_sub.1 hr).2; omega
  | mul =>
    have e := res_mul.1 hr
    have := Nat.mul_le_mul ha' hb'
    omega
  | div =>
    obtain ⟨hb0, e⟩ := res_div.1 hr
    have : v * 1 ≤ v * b := Nat.mul_le_mul_left v hb0
    omega

/-- For `M ≥ 2` that is `M * M`. -/
theorem one_le_sq {lim : Nat} {X : VSet} {M v : Nat} (hM : ∀ x, X x → x ≤ M) (h2 : 2 ≤ M)
    (h : One lim X v) : v ≤ M * M := by
  have h1 := one_le hM h
  have h3 : 2 * M ≤ M * M := Nat.mul_le_mul_right M h2
  omega

theorem cube_eq (M : Nat) : M ^ 3 = M * (M * M) := by
  rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]

theorem sq_pow (M s : Nat) : (M * M) ^ 2 ^ s = M ^ 2 ^ (s + 1) := by
  rw [Nat.pow_succ 2 s, Nat.mul_comm (2 ^ s) 2, Nat.pow_mul, Nat.pow_two]

theorem le_pow_two_pow (M s : Nat) : M ≤ M ^ 2 ^ s := by
  have h : 2 ^ s ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pow_pos (by omega))
  exact Nat.le_self_pow h M

/-! ## 3. Rule S1: the non-square growth bound -/

/-- The first Top target after a set of values up to `M` and one helper up to `M*M`: at most
`M^3`.  With `Top = T` (no Low target at all) this is the case of the weak bound. -/
theorem first_top_le_cube {lim : Nat} {K T Top : VSet} {M h t : Nat}
    (hM : ∀ x, K x → x ≤ M) (h2 : 2 ≤ M) (hh : h ≤ M * M)
    (C4 : ∀ a, t ≠ a * a)
    (C1 : ∀ l, T l → ¬ Top l → 2 * l < t)
    (C2 : ∀ l, T l → ¬ Top l → ¬ l ∣ t)
    (ht : One lim (fun x => add1 K h x ∨ (T x ∧ ¬ Top x)) t) : t ≤ M ^ 3 := by
  obtain ⟨_, _, o, a, b, ha, hb, hr⟩ := ht
  have hMM : M ≤ M * M := Nat.le_mul_self M
  have h3 : 2 * (M * M) ≤ M * (M * M) := Nat.mul_le_mul_right (M * M) h2
  have bound : ∀ x, add1 K h x → x ≤ M * M := by
    intro x hx
    cases hx with
    | inl hx => exact Nat.le_trans (hM x hx) hMM
    | inr hx => rw [hx]; exact hh
  rw [cube_eq]
  cases o with
  | add =>
    have e := res_add.1 hr
    cases ha with
    | inl ha =>
      have ba := bound a ha
      cases hb with
      | inl hb => have bb := bound b hb; omega
      | inr hb => have lb := C1 b hb.1 hb.2; omega
    | inr ha =>
      have la := C1 a ha.1 ha.2
      cases hb with
      | inl hb => have bb := bound b hb; omega
      | inr hb => have lb := C1 b hb.1 hb.2; omega
  | sub =>
    have e := (res_sub.1 hr).2
    cases ha with
    | inl ha => have ba := bound a ha; omega
    | inr ha => have la := C1 a ha.1 ha.2; omega
  | mul =>
    have e := res_mul.1 hr
    cases ha with
    | inr ha => exact absurd ⟨b, e⟩ (C2 a ha.1 ha.2)
    | inl ha =>
      cases hb with
      | inr hb => exact absurd ⟨a, by rw [Nat.mul_comm]; exact e⟩ (C2 b hb.1 hb.2)
      | inl hb =>
        cases ha with
        | inl ka =>
          have p := Nat.mul_le_mul (hM a ka) (bound b hb)
          omega
        | inr ea =>
          cases hb with
          | inl kb =>
            have p := Nat.mul_le_mul (hM b kb) (bound a (Or.inr ea))
            rw [Nat.mul_comm b a] at p
            omega
          | inr eb => exact absurd (by rw [e, ea, eb]) (C4 h)
  | div =>
    obtain ⟨hb0, e⟩ := res_div.1 hr
    have p : t * 1 ≤ t * b := Nat.mul_le_mul_left t hb0
    cases ha with
    | inl ha => have ba := bound a ha; omega
    | inr ha => have la := C1 a ha.1 ha.2; omega

/-- If the closure of `K + h` holds a target and `K` holds none, the smallest target is at most
`M^3`. -/
theorem first_target_le_cube {lim : Nat} {K T : VSet} {M h Tmin : Nat}
    (C4 : ∀ t, T t → ∀ a, t ≠ a * a) (hTmin : ∀ t, T t → Tmin ≤ t)
    (hno : ∀ t, T t → ¬ K t) (hM : ∀ x, K x → x ≤ M) (h2 : 2 ≤ M)
    (hh : Next lim T K h) {v : Nat} (hv : Close lim T (add1 K h) v) (hT : T v) :
    Tmin ≤ M ^ 3 := by
  have hX : ∀ t, T t → ¬ add1 K h t := by
    intro t ht hx
    cases hx with
    | inl hx => exact hno t ht hx
    | inr hx => rw [hx] at ht; exact hh.2.2 ht
  obtain ⟨t, ht, ho⟩ := first_of_group hX hv hT
  have b := first_top_le_cube (Top := T) hM h2 (one_le_sq hM h2 hh.1) (C4 t ht)
    (fun l hl hn => absurd hl hn) (fun l hl hn => absurd hl hn) ho
  exact Nat.le_trans (hTmin t ht) b

/-- A closure without targets adds nothing: its values are those of `K + h`. -/
theorem close_no_target_le {lim : Nat} {K T : VSet} {M h : Nat}
    (hM : ∀ x, K x → x ≤ M) (h2 : 2 ≤ M) (hh : Next lim T K h)
    (hn : ∀ t, T t → ¬ Close lim T (add1 K h) t) :
    ∀ x, Close lim T (add1 K h) x → x ≤ M * M := by
  intro x hx
  cases close_sub hx with
  | inr hT => exact absurd hx (hn x hT)
  | inl hx =>
    cases hx with
    | inl hx => exact Nat.le_trans (hM x hx) (Nat.le_mul_self M)
    | inr hx => rw [hx]; exact one_le_sq hM h2 hh.1

theorem S1_weak_core {lim : Nat} {T : VSet} {Tmin : Nat}
    (C4 : ∀ t, T t → ∀ a, t ≠ a * a) (hTmin : ∀ t, T t → Tmin ≤ t) (hne : ∃ t, T t) :
    ∀ (s : Nat) (K : VSet) (M : Nat), (∀ t, T t → ¬ K t) → (∀ x, K x → x ≤ M) → 2 ≤ M →
      Reach lim T (s + 1) K → Tmin ≤ (M ^ 2 ^ s) ^ 3 := by
  intro s
  induction s with
  | zero =>
    intro K M hno hM h2 hr
    obtain ⟨t0, ht0⟩ := hne
    cases hr with
    | inl hr => exact absurd (hr t0 ht0) (hno t0 ht0)
    | inr hr =>
      obtain ⟨h, hh, hr⟩ := hr
      have := first_target_le_cube C4 hTmin hno hM h2 hh (hr t0 ht0) ht0
      simpa using this
  | succ s ih =>
    intro K M hno hM h2 hr
    obtain ⟨t0, ht0⟩ := hne
    cases hr with
    | inl hr => exact absurd (hr t0 ht0) (hno t0 ht0)
    | inr hr =>
      obtain ⟨h, hh, hr⟩ := hr
      by_cases hc : ∃ v, T v ∧ Close lim T (add1 K h) v
      · obtain ⟨v, hTv, hv⟩ := hc
        have b := first_target_le_cube C4 hTmin hno hM h2 hh hv hTv
        exact Nat.le_trans b (Nat.pow_le_pow_left (le_pow_two_pow M (s + 1)) 3)
      · have hn : ∀ t, T t → ¬ Close lim T (add1 K h) t := fun t ht hx => hc ⟨t, ht, hx⟩
        have b := ih _ (M * M) hn (close_no_target_le hM h2 hh hn)
          (Nat.le_trans h2 (Nat.le_mul_self M)) hr
        rwa [sq_pow] at b

/-- **S1-weak.**  No target is a perfect square (C4), `c0` is the cube root of the smallest
target rounded up.  If a closed set `K` without targets, with largest value `M ≥ 2`, can still
reach all targets with at most `r ≥ 1` further helpers, then `M^(2^(r-1)) ≥ c0`.  ("Closed" is no
hypothesis here, but only for a closed `K` does `Reach` mean what these words say.) -/
theorem S1_weak {lim : Nat} {T K : VSet} {Tmin c0 M r : Nat}
    (C4 : ∀ t, T t → ∀ a, t ≠ a * a)
    (hTmin : IsMin T Tmin) (hc0 : IsCbrtCeil Tmin c0)
    (hno : ∀ t, T t → ¬ K t) (hM : IsMax K M) (h2 : 2 ≤ M) (hr : 1 ≤ r)
    (hreach : Reach lim T r K) :
    c0 ≤ M ^ 2 ^ (r - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  exact hc0.2 _ (S1_weak_core C4 hTmin.2 ⟨Tmin, hTmin.1⟩ s K M hno hM.2 h2 hreach)

theorem S1_strong_core {lim : Nat} {T Top : VSet} {Tmin c0 : Nat}
    (hTop : ∀ t, Top t → T t) (hneTop : ∃ t, Top t)
    (C4 : ∀ t, T t → ∀ a, t ≠ a * a)
    (C1 : ∀ u l, Top u → T l → ¬ Top l → 2 * l < u)
    (C2 : ∀ u l, Top u → T l → ¬ Top l → ¬ l ∣ u)
    (hTmin : ∀ t, T t → Tmin ≤ t) (hc0 : ∀ d, Tmin ≤ d ^ 3 → c0 ≤ d) :
    ∀ (s : Nat) (K : VSet) (M : Nat), (∀ t, T t → ¬ K t) → (∀ x, K x → x ≤ M) → 2 ≤ M →
      Reach lim T (s + 1) K →
      (∃ u, Top u ∧ u ≤ (M ^ 2 ^ s) ^ 3) ∨ c0 ^ 2 ≤ M ^ 2 ^ s := by
  intro s
  induction s with
  | zero =>
    intro K M hno hM h2 hr
    obtain ⟨u0, hu0⟩ := hneTop
    cases hr with
    | inl hr => exact absurd (hr u0 (hTop u0 hu0)) (hno u0 (hTop u0 hu0))
    | inr hr =>
      obtain ⟨h, hh, hr⟩ := hr
      have hX : ∀ t, Top t → ¬ add1 K h t := by
        intro t ht hx
        cases hx with
        | inl hx => exact hno t (hTop t ht) hx
        | inr hx => rw [hx] at ht; exact hh.2.2 (hTop h ht)
      obtain ⟨t, ht, ho⟩ := first_of_group hX (hr u0 (hTop u0 hu0)) hu0
      have b := first_top_le_cube hM h2 (one_le_sq hM h2 hh.1) (C4 t (hTop t ht))
        (fun l => C1 t l ht) (fun l => C2 t l ht) ho
      exact Or.inl ⟨t, ht, by simpa using b⟩
  | succ s ih =>
    intro K M hno hM h2 hr
    obtain ⟨u0, hu0⟩ := hneTop
    cases hr with
    | inl hr => exact absurd (hr u0 (hTop u0 hu0)) (hno u0 (hTop u0 hu0))
    | inr hr =>
      obtain ⟨h, hh, hr⟩ := hr
      by_cases hc : ∃ v, T v ∧ Close lim T (add1 K h) v
      · obtain ⟨v, hTv, hv⟩ := hc
        have b := hc0 M (first_target_le_cube C4 hTmin hno hM h2 hh hv hTv)
        right
        have p1 : c0 ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left b 2
        have p2 : 2 ≤ 2 ^ (s + 1) := by
          have : 1 ≤ 2 ^ s := Nat.pow_pos (by omega)
          rw [Nat.pow_succ]; omega
        exact Nat.le_trans p1 (Nat.pow_le_pow_right (by omega) p2)
      · have hn : ∀ t, T t → ¬ Close lim T (add1 K h) t := fun t ht hx => hc ⟨t, ht, hx⟩
        have b := ih _ (M * M) hn (close_no_target_le hM h2 hh hn)
          (Nat.le_trans h2 (Nat.le_mul_self M)) hr
        rwa [sq_pow] at b

/-- **S1-strong.**  In addition the targets are split into `Top` and the rest (`Low`), with
(C1) `min(Top) > 2 max(Low)` and (C2) no Low target divides a Top target.  Then
`M^(2^(r-1)) ≥ G_ns = min(ceil(cbrt(min Top)), c0^2)`. -/
theorem S1_strong {lim : Nat} {T Top K : VSet} {Tmin c0 minTop cTop M r : Nat}
    (hTop : ∀ t, Top t → T t)
    (C4 : ∀ t, T t → ∀ a, t ≠ a * a)
    (C1 : ∀ u l, Top u → T l → ¬ Top l → 2 * l < u)
    (C2 : ∀ u l, Top u → T l → ¬ Top l → ¬ l ∣ u)
    (hTmin : IsMin T Tmin) (hc0 : IsCbrtCeil Tmin c0)
    (hminTop : IsMin Top minTop) (hcTop : IsCbrtCeil minTop cTop)
    (hno : ∀ t, T t → ¬ K t) (hM : IsMax K M) (h2 : 2 ≤ M) (hr : 1 ≤ r)
    (hreach : Reach lim T r K) :
    min cTop (c0 ^ 2) ≤ M ^ 2 ^ (r - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have h := S1_strong_core hTop ⟨minTop, hminTop.1⟩ C4 C1 C2 hTmin.2 hc0.2 s K M hno hM.2 h2 hreach
  cases h with
  | inl h =>
    obtain ⟨u, hu, hle⟩ := h
    have := hcTop.2 _ (Nat.le_trans (hminTop.2 u hu) hle)
    exact Nat.le_trans (Nat.min_le_left _ _) this
  | inr h => exact Nat.le_trans (Nat.min_le_right _ _) h

/-! ## 4. Rule S2: the two-helper collapse

The targets are split into `n` groups: `grp t` is the number (0, 1, ..., n-1) of the group that
holds the target `t`. -/

/-- `A_g = K + (T \ g)` for the group `g` with number `i`. -/
def Avail (T K : VSet) (grp : Nat → Nat) (i : Nat) : VSet := fun x => K x ∨ (T x ∧ grp x ≠ i)

/-- The group `i` is forcing: none of its targets is one instruction away from `A_g`. -/
def Forcing (lim : Nat) (T K : VSet) (grp : Nat → Nat) (i : Nat) : Prop :=
  ∀ t, T t → grp t = i → ¬ One lim (Avail T K grp i) t

/-- `h` is one of `t - x`, `x - t`, `t + x`, `t / x`, `x / t`, `t * x` (with `t` in the group `i`
and `x` in `A_g`) or `t / 2` or `sqrt(t)`.  Each form is written as an equation without
subtraction, division or root, so only whole numbers count. -/
def Solves (T K : VSet) (grp : Nat → Nat) (i h : Nat) : Prop :=
  ∃ t, T t ∧ grp t = i ∧
    ((∃ x, Avail T K grp i x ∧
        (h + x = t            -- h = t - x
          ∨ h + t = x         -- h = x - t
          ∨ h = t + x         -- h = t + x
          ∨ h * x = t         -- h = t / x
          ∨ h * t = x         -- h = x / t
          ∨ h = t * x))       -- h = t * x
      ∨ 2 * h = t             -- h = t / 2
      ∨ h * h = t)            -- h = sqrt(t)

/-- The inverse set `B_g(b)`: such numbers with `1 ≤ h ≤ b` that are not in `K` and no targets. -/
def Inv (T K : VSet) (grp : Nat → Nat) (i b h : Nat) : Prop :=
  1 ≤ h ∧ h ≤ b ∧ ¬ K h ∧ ¬ T h ∧ Solves T K grp i h

/-- `min(lim, max(M^2, 2M))`: this is `b1` for `M = M(K)`, and `b2` for `M = b1`. -/
def stepBound (lim M : Nat) : Nat := min lim (max (M ^ 2) (2 * M))

/-- The exact last-helper search on `X` succeeds: one more helper completes the program. -/
def Last (lim : Nat) (T X : VSet) : Prop :=
  ∃ h, Next lim T X h ∧ Has T (Close lim T (add1 X h))

/-- A completion of `K`: with one helper, or with two helpers. -/
def Completion (lim : Nat) (T K : VSet) : Prop :=
  (∃ h1, Next lim T K h1 ∧ Has T (Close lim T (add1 K h1))) ∨
  (∃ h1 h2, Next lim T K h1 ∧ Next lim T (Close lim T (add1 K h1)) h2 ∧
    Has T (Close lim T (add1 (Close lim T (add1 K h1)) h2)))

/-- **Path 1**: some `h1` in the union of the inverse sets. -/
def Path1 (lim : Nat) (T K : VSet) (grp : Nat → Nat) (n b1 : Nat) : Prop :=
  ∃ i h1, i < n ∧ Inv T K grp i b1 h1 ∧ One lim K h1 ∧
    (Has T (Close lim T (add1 K h1)) ∨ Last lim T (Close lim T (add1 K h1)))

/-- **Path 2a**: two different operations of one pair `a > b` give targets of two groups. -/
def Path2a (lim : Nat) (T K : VSet) (grp : Nat → Nat) : Prop :=
  ∃ a b, b < a ∧
    (∃ (o o' : Op) (t t' : Nat), o ≠ o' ∧ o.res a b = some t ∧ o'.res a b = some t' ∧
      T t ∧ T t' ∧ grp t ≠ grp t') ∧
    ∃ h1, (h1 = a ∨ h1 = b) ∧ Next lim T K h1 ∧ Last lim T (Close lim T (add1 K h1))

/-- The step (beta) of Path 2b: `h2` is computed from `h1` and a value of `K + h1`. -/
def Beta (lim : Nat) (T K : VSet) (b1 h2 h1 : Nat) : Prop :=
  h1 ≤ b1 ∧ Next lim T K h1 ∧
    (∃ o : Op, (∃ x, K x ∧ (o.res h1 x = some h2 ∨ o.res x h1 = some h2)) ∨
      o.res h1 h1 = some h2) ∧
    Has T (Close lim T (add1 (Close lim T (add1 K h1)) h2))

/-- **Path 2b**: some `h2` in the inverse sets of two different groups. -/
def Path2b (lim : Nat) (T K : VSet) (grp : Nat → Nat) (n b1 b2 : Nat) : Prop :=
  ∃ i j h2, i < j ∧ j < n ∧ Inv T K grp i b2 h2 ∧ Inv T K grp j b2 h2 ∧
    ((One lim K h2 ∧ Last lim T (Close lim T (add1 K h2))) ∨ (∃ h1, Beta lim T K b1 h2 h1))

/-- Path 2b exactly as the search program runs it (see the remarks after S2 in the text): the
step (beta) is skipped when `h2` is one instruction away from `K`, and it asks that `h2` is not
already present. -/
def Path2bProgram (lim : Nat) (T K : VSet) (grp : Nat → Nat) (n b1 b2 : Nat) : Prop :=
  ∃ i j h2, i < j ∧ j < n ∧ Inv T K grp i b2 h2 ∧ Inv T K grp j b2 h2 ∧
    ((One lim K h2 ∧ Last lim T (Close lim T (add1 K h2))) ∨
     (¬ One lim K h2 ∧ ∃ h1, ¬ Close lim T (add1 K h1) h2 ∧ Beta lim T K b1 h2 h1))

/-! ### The equations behind the inverse sets -/

section
variable {lim : Nat} {T K : VSet} {grp : Nat → Nat} {i : Nat}

theorem solves_left {h x t : Nat} {o : Op} (ht : T t) (hi : grp t = i)
    (hx : Avail T K grp i x) (hr : o.res h x = some t) : Solves T K grp i h := by
  refine ⟨t, ht, hi, Or.inl ⟨x, hx, ?_⟩⟩
  cases o with
  | add => exact Or.inl (res_add.1 hr).symm
  | sub => exact Or.inr (Or.inr (Or.inl (res_sub.1 hr).2))
  | mul => exact Or.inr (Or.inr (Or.inr (Or.inl (res_mul.1 hr).symm)))
  | div => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (res_div.1 hr).2))))

theorem solves_right {h x t : Nat} {o : Op} (ht : T t) (hi : grp t = i)
    (hx : Avail T K grp i x) (hr : o.res x h = some t) : Solves T K grp i h := by
  refine ⟨t, ht, hi, Or.inl ⟨x, hx, ?_⟩⟩
  cases o with
  | add => have e := res_add.1 hr; exact Or.inl (by omega)
  | sub => have e := (res_sub.1 hr).2; exact Or.inr (Or.inl (by omega))
  | mul =>
    have e := res_mul.1 hr
    exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [Nat.mul_comm]; exact e.symm))))
  | div =>
    have e := (res_div.1 hr).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [Nat.mul_comm]; exact e.symm)))))

/-- `h` used twice: only `h + h` and `h * h` can matter.  `h - h` is no value, and `h / h = 1`
would be a target that every group has for free, against "forcing". -/
theorem solves_self {h p t : Nat} {o : Op} (hf : Forcing lim T K grp i) (hp : K p) (hp0 : 0 < p)
    (ht : T t) (hi : grp t = i) (hl : t ≤ lim) (hr : o.res h h = some t) :
    Solves T K grp i h := by
  cases o with
  | add => have e := res_add.1 hr; exact ⟨t, ht, hi, Or.inr (Or.inl (by omega))⟩
  | sub => have e := res_sub.1 hr; omega
  | mul => exact ⟨t, ht, hi, Or.inr (Or.inr (res_mul.1 hr).symm)⟩
  | div =>
    obtain ⟨h0, e⟩ := res_div.1 hr
    have t1 : t = 1 := by
      have e' : t * h = 1 * h := by rw [Nat.one_mul]; exact e.symm
      exact Nat.eq_of_mul_eq_mul_right h0 e'
    refine absurd ?_ (hf t ht hi)
    exact ⟨by omega, hl, .div, p, p, Or.inl hp, Or.inl hp,
      res_div.2 ⟨hp0, by rw [t1, Nat.one_mul]⟩⟩

/-- **The three types.**  If all is said and done with the helpers `h1` and `h2` and a target of
the forcing group `i` is there, then the first target of that group was made with `h1` (type 1),
with `h2` (type 2), or from the pair `h1`, `h2` (type 12). -/
theorem group_type {h1 h2 p v : Nat} (hf : Forcing lim T K grp i) (hp : K p) (hp0 : 0 < p)
    (hno : ∀ t, T t → ¬ K t) (h1T : ¬ T h1) (h2T : ¬ T h2)
    (hv : Close lim T (add1 (add1 K h1) h2) v) (hT : T v) (hi : grp v = i) :
    Solves T K grp i h1 ∨ Solves T K grp i h2 ∨
      ∃ t, T t ∧ grp t = i ∧ ∃ o : Op, o.res h1 h2 = some t ∨ o.res h2 h1 = some t := by
  have hX : ∀ t, (T t ∧ grp t = i) → ¬ add1 (add1 K h1) h2 t := by
    intro t ht hx
    rcases hx with (hx | hx) | hx
    · exact hno t ht.1 hx
    · rw [hx] at ht; exact h1T ht.1
    · rw [hx] at ht; exact h2T ht.1
  obtain ⟨t, ⟨ht, hg⟩, h1t, htl, o, a, b, ha, hb, hr⟩ :=
    first_of_group (g := fun t => T t ∧ grp t = i) hX hv ⟨hT, hi⟩
  have cls : ∀ x, (add1 (add1 K h1) h2 x ∨ (T x ∧ ¬ (T x ∧ grp x = i))) →
      Avail T K grp i x ∨ x = h1 ∨ x = h2 := by
    intro x hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
    · exact Or.inl (Or.inr ⟨hx.1, fun e => hx.2 ⟨hx.1, e⟩⟩)
  rcases cls a ha with ha | ha | ha <;> rcases cls b hb with hb | hb | hb
  · exact absurd ⟨h1t, htl, o, a, b, ha, hb, hr⟩ (hf t ht hg)
  · rw [hb] at hr; exact Or.inl (solves_right ht hg ha hr)
  · rw [hb] at hr; exact Or.inr (Or.inl (solves_right ht hg ha hr))
  · rw [ha] at hr; exact Or.inl (solves_left ht hg hb hr)
  · rw [ha, hb] at hr; exact Or.inl (solves_self hf hp hp0 ht hg htl hr)
  · rw [ha, hb] at hr; exact Or.inr (Or.inr ⟨t, ht, hg, o, Or.inl hr⟩)
  · rw [ha] at hr; exact Or.inr (Or.inl (solves_left ht hg hb hr))
  · rw [ha, hb] at hr; exact Or.inr (Or.inr ⟨t, ht, hg, o, Or.inr hr⟩)
  · rw [ha, hb] at hr; exact Or.inr (Or.inl (solves_self hf hp hp0 ht hg htl hr))

/-- The same with one helper: a target of the forcing group `i` was made with `h1`. -/
theorem solves_of_close {h1 p v : Nat} (hf : Forcing lim T K grp i) (hp : K p) (hp0 : 0 < p)
    (hno : ∀ t, T t → grp t = i → ¬ K t) (h1T : ¬ T h1)
    (hv : Close lim T (add1 K h1) v) (hT : T v) (hi : grp v = i) : Solves T K grp i h1 := by
  have hX : ∀ t, (T t ∧ grp t = i) → ¬ add1 K h1 t := by
    intro t ht hx
    rcases hx with hx | hx
    · exact hno t ht.1 ht.2 hx
    · rw [hx] at ht; exact h1T ht.1
  obtain ⟨t, ⟨ht, hg⟩, h1t, htl, o, a, b, ha, hb, hr⟩ :=
    first_of_group (g := fun t => T t ∧ grp t = i) hX hv ⟨hT, hi⟩
  have cls : ∀ x, (add1 K h1 x ∨ (T x ∧ ¬ (T x ∧ grp x = i))) → Avail T K grp i x ∨ x = h1 := by
    intro x hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
    · exact Or.inl (Or.inr ⟨hx.1, fun e => hx.2 ⟨hx.1, e⟩⟩)
  rcases cls a ha with ha | ha <;> rcases cls b hb with hb | hb
  · exact absurd ⟨h1t, htl, o, a, b, ha, hb, hr⟩ (hf t ht hg)
  · rw [hb] at hr; exact solves_right ht hg ha hr
  · rw [ha] at hr; exact solves_left ht hg hb hr
  · rw [ha, hb] at hr; exact solves_self hf hp hp0 ht hg htl hr

end

/-- For `b < a`, the instruction `b op a` gives nothing that `a op b` does not give. -/
theorem res_swap {o : Op} {a b t : Nat} (hab : b < a) (hb : 0 < b) (h : o.res b a = some t) :
    o.res a b = some t := by
  cases o with
  | add => have e := res_add.1 h; exact res_add.2 (by omega)
  | sub => have e := res_sub.1 h; omega
  | mul => have e := res_mul.1 h; exact res_mul.2 (by rw [Nat.mul_comm]; exact e)
  | div =>
    obtain ⟨_, e⟩ := res_div.1 h
    cases t with
    | zero => omega
    | succ t =>
      have : 1 * a ≤ (t + 1) * a := Nat.mul_le_mul_right a (by omega)
      omega

theorem le_stepBound {lim M v : Nat} {X : VSet} (hM : ∀ x, X x → x ≤ M) (h : One lim X v) :
    v ≤ stepBound lim M := by
  have h1 := h.2.1
  have h2 := one_le hM h
  unfold stepBound
  rw [Nat.pow_two]
  omega

/-- Values up to `b1 = stepBound lim M` and one instruction: at most `stepBound lim b1`, also
when `K` itself has values above `b1` (then `b1 = lim`). -/
theorem le_stepBound_two {lim M h1 v : Nat} {K : VSet} (hM : ∀ x, K x → x ≤ M)
    (h1b : h1 ≤ stepBound lim M) (h : One lim (add1 K h1) v) :
    v ≤ stepBound lim (stepBound lim M) := by
  have hl := h.2.1
  by_cases hc : M ≤ stepBound lim M
  · refine le_stepBound ?_ h
    intro x hx
    rcases hx with hx | hx
    · exact Nat.le_trans (hM x hx) hc
    · rw [hx]; exact h1b
  · have e : stepBound lim M = lim := by unfold stepBound at hc ⊢; omega
    rw [e]
    unfold stepBound
    omega

/-- The order of two helpers does not matter for the closure. -/
theorem close_swap {lim : Nat} {T K : VSet} {h1 h2 v : Nat}
    (hv : Close lim T (add1 (Close lim T (add1 K h1)) h2) v) :
    Close lim T (add1 (Close lim T (add1 K h2)) h1) v := by
  refine close_absorb ?_ hv
  intro x hx
  rcases hx with hx | hx
  · refine close_absorb ?_ hx
    intro y hy
    rcases hy with hy | hy
    · exact Close.base (Or.inl (Close.base (Or.inl hy)))
    · exact Close.base (Or.inr hy)
  · exact Close.base (Or.inl (Close.base (Or.inr hx)))

theorem close_flat {lim : Nat} {T K : VSet} {h1 h2 v : Nat}
    (hv : Close lim T (add1 (Close lim T (add1 K h1)) h2) v) :
    Close lim T (add1 (add1 K h1) h2) v := by
  refine close_absorb ?_ hv
  intro x hx
  rcases hx with hx | hx
  · exact close_absorb (fun y hy => Close.base (Or.inl hy)) hx
  · exact Close.base (Or.inr hx)

/-! ### The collapse -/

/-- **S2, "only if"** (the direction an EXCLUDED verdict needs), in the sharp form the search
program uses: if `K` has a completion with at most two helpers, one of the paths finds one. -/
theorem S2_only_if {lim n M : Nat} {T K : VSet} {grp : Nat → Nat}
    (hno : ∀ t, T t → ¬ K t) (hM : IsMax K M) (hM2 : 2 ≤ M)
    (hn : 3 ≤ n) (hgrp : ∀ t, T t → grp t < n) (hne : ∀ i, i < n → ∃ t, T t ∧ grp t = i)
    (hf : ∀ i, i < n → Forcing lim T K grp i)
    (hc : Completion lim T K) :
    Path1 lim T K grp n (stepBound lim M) ∨ Path2a lim T K grp ∨
      Path2bProgram lim T K grp n (stepBound lim M) (stepBound lim (stepBound lim M)) := by
  have hp0 : 0 < M := by omega
  have path1 : ∀ i h1, i < n → Next lim T K h1 → Solves T K grp i h1 →
      (Has T (Close lim T (add1 K h1)) ∨ Last lim T (Close lim T (add1 K h1))) →
      Path1 lim T K grp n (stepBound lim M) := fun i h1 hi hh hs hx =>
    ⟨i, h1, hi, ⟨hh.1.1, le_stepBound hM.2 hh.1, hh.2.1, hh.2.2, hs⟩, hh.1, hx⟩
  rcases hc with ⟨h1, hh1, hall⟩ | ⟨h1, h2, hh1, hh2, hall⟩
  · -- a completion with one helper
    obtain ⟨t0, ht0, hg0⟩ := hne 0 (by omega)
    have s := solves_of_close (hf 0 (by omega)) hM.1 hp0 (fun t ht _ => hno t ht) hh1.2.2
      (hall t0 ht0) ht0 hg0
    exact Or.inl (path1 0 h1 (by omega) hh1 s (Or.inl hall))
  · by_cases hs : ∃ i, i < n ∧ Solves T K grp i h1
    · -- some group has type (1)
      obtain ⟨i, hi, hs⟩ := hs
      exact Or.inl (path1 i h1 hi hh1 hs (Or.inr ⟨h2, hh2, hall⟩))
    · right
      -- no target appears right after h1
      have hnc : ∀ t, T t → ¬ Close lim T (add1 K h1) t := fun t ht hcl =>
        hs ⟨grp t, hgrp t ht,
          solves_of_close (hf _ (hgrp t ht)) hM.1 hp0 (fun t ht _ => hno t ht) hh1.2.2 hcl ht rfl⟩
      have hsub : ∀ x, Close lim T (add1 K h1) x → add1 K h1 x := fun x hx =>
        (close_sub hx).elim id (fun hT => absurd hx (hnc x hT))
      have ho2 : One lim (add1 K h1) h2 := one_mono hsub hh2.1
      have h2b := le_stepBound_two hM.2 (le_stepBound hM.2 hh1.1) ho2
      have h2K : ¬ K h2 := fun hk => hh2.2.1 (Close.base (Or.inl hk))
      have h21 : h2 ≠ h1 := fun e => hh2.2.1 (Close.base (Or.inr e))
      have hty : ∀ i, i < n → Solves T K grp i h2 ∨
          ∃ t, T t ∧ grp t = i ∧ ∃ o : Op, o.res h1 h2 = some t ∨ o.res h2 h1 = some t := by
        intro i hi
        obtain ⟨t, ht, hg⟩ := hne i hi
        rcases group_type (hf i hi) hM.1 hp0 hno hh1.2.2 hh2.2.2 (close_flat (hall t ht)) ht hg
          with h | h | h
        · exact absurd ⟨i, hi, h⟩ hs
        · exact Or.inl h
        · exact Or.inr h
      -- two groups of type (2)
      have two2 : ∀ i j, i < j → j < n → Solves T K grp i h2 → Solves T K grp j h2 →
          Path2bProgram lim T K grp n (stepBound lim M) (stepBound lim (stepBound lim M)) := by
        intro i j hij hj si sj
        refine ⟨i, j, h2, hij, hj, ⟨hh2.1.1, h2b, h2K, hh2.2.2, si⟩,
          ⟨hh2.1.1, h2b, h2K, hh2.2.2, sj⟩, ?_⟩
        by_cases ho : One lim K h2
        · refine Or.inl ⟨ho, h1, ⟨?_, ?_, hh1.2.2⟩, fun t ht => close_swap (hall t ht)⟩
          · exact one_mono (fun x hx => Close.base (Or.inl hx)) hh1.1
          · intro hcl
            rcases close_sub hcl with (hk | he) | hT
            · exact hh1.2.1 hk
            · exact h21 he.symm
            · exact hh1.2.2 hT
        · refine Or.inr ⟨ho, h1, hh2.2.1, le_stepBound hM.2 hh1.1, hh1, ?_, hall⟩
          obtain ⟨_, _, o, a, b, ha, hb, hr⟩ := ho2
          refine ⟨o, ?_⟩
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact absurd ⟨hh2.1.1, hh2.1.2.1, o, a, b, ha, hb, hr⟩ ho
          · rw [hb] at hr; exact Or.inl ⟨a, ha, Or.inr hr⟩
          · rw [ha] at hr; exact Or.inl ⟨b, hb, Or.inl hr⟩
          · rw [ha, hb] at hr; exact Or.inr hr
      -- two groups of type (12)
      have two12 : ∀ i j, i ≠ j →
          (∃ t, T t ∧ grp t = i ∧ ∃ o : Op, o.res h1 h2 = some t ∨ o.res h2 h1 = some t) →
          (∃ t, T t ∧ grp t = j ∧ ∃ o : Op, o.res h1 h2 = some t ∨ o.res h2 h1 = some t) →
          Path2a lim T K grp := by
        rintro i j hij ⟨t, ht, hg, o, hr⟩ ⟨t', ht', hg', o', hr'⟩
        have h1p : 0 < h1 := hh1.1.1
        have h2p : 0 < h2 := hh2.1.1
        have hgg : grp t ≠ grp t' := by rw [hg, hg']; exact hij
        have fin : ∀ a b, b < a → (h1 = a ∨ h1 = b) → o.res a b = some t → o'.res a b = some t' →
            Path2a lim T K grp := by
          intro a b hab h1ab r r'
          refine ⟨a, b, hab, ⟨o, o', t, t', ?_, r, r', ht, ht', hgg⟩, h1, h1ab, hh1, h2, hh2, hall⟩
          intro e
          rw [e, r'] at r
          exact hgg (by rw [Option.some.inj r])
        rcases Nat.lt_or_gt_of_ne h21 with hlt | hgt
        · exact fin h1 h2 hlt (Or.inl rfl) (hr.elim id (res_swap hlt h2p))
            (hr'.elim id (res_swap hlt h2p))
        · exact fin h2 h1 hgt (Or.inr rfl) (hr.elim (res_swap hgt h1p) id)
            (hr'.elim (res_swap hgt h1p) id)
      -- among three groups two have the same type
      rcases hty 0 (by omega) with a0 | a0 <;> rcases hty 1 (by omega) with a1 | a1 <;>
        rcases hty 2 (by omega) with a2 | a2
      · exact Or.inr (two2 0 1 (by omega) (by omega) a0 a1)
      · exact Or.inr (two2 0 1 (by omega) (by omega) a0 a1)
      · exact Or.inr (two2 0 2 (by omega) (by omega) a0 a2)
      · exact Or.inl (two12 1 2 (by omega) a1 a2)
      · exact Or.inr (two2 1 2 (by omega) (by omega) a1 a2)
      · exact Or.inl (two12 0 2 (by omega) a0 a2)
      · exact Or.inl (two12 0 1 (by omega) a0 a1)
      · exact Or.inl (two12 0 1 (by omega) a0 a1)

/-- What the program runs for Path 2b is one case of Path 2b as the text writes it. -/
theorem path2b_of_program {lim n b1 b2 : Nat} {T K : VSet} {grp : Nat → Nat}
    (h : Path2bProgram lim T K grp n b1 b2) : Path2b lim T K grp n b1 b2 := by
  obtain ⟨i, j, h2, hij, hj, hi2, hj2, hx⟩ := h
  refine ⟨i, j, h2, hij, hj, hi2, hj2, ?_⟩
  rcases hx with hx | ⟨_, h1, _, hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨h1, hx⟩

/-- **S2, "if"**: whatever one of the paths finds is a completion with at most two helpers. -/
theorem S2_if {lim n M : Nat} {T K : VSet} {grp : Nat → Nat}
    (h : Path1 lim T K grp n (stepBound lim M) ∨ Path2a lim T K grp ∨
      Path2b lim T K grp n (stepBound lim M) (stepBound lim (stepBound lim M))) :
    Completion lim T K := by
  rcases h with ⟨i, h1, _, hI, ho, hx⟩ | ⟨a, b, _, _, h1, _, hh, h2, hh2, hall⟩ |
    ⟨i, j, h2, _, _, hI, _, hx⟩
  · have hh : Next lim T K h1 := ⟨ho, hI.2.2.1, hI.2.2.2.1⟩
    rcases hx with hx | ⟨h2, hh2, hall⟩
    · exact Or.inl ⟨h1, hh, hx⟩
    · exact Or.inr ⟨h1, h2, hh, hh2, hall⟩
  · exact Or.inr ⟨h1, h2, hh, hh2, hall⟩
  · rcases hx with ⟨ho, h', hh', hall⟩ | ⟨h1, _, hh1, ⟨o, hc⟩, hall⟩
    · exact Or.inr ⟨h2, h', ⟨ho, hI.2.2.1, hI.2.2.2.1⟩, hh', hall⟩
    · by_cases hin : Close lim T (add1 K h1) h2
      · -- h2 was already there: one helper is enough
        refine Or.inl ⟨h1, hh1, fun t ht => close_absorb ?_ (hall t ht)⟩
        intro x hx
        rcases hx with hx | hx
        · exact hx
        · rw [hx]; exact hin
      · refine Or.inr ⟨h1, h2, hh1, ⟨?_, hin, hI.2.2.2.1⟩, hall⟩
        have hl : h2 ≤ lim := Nat.le_trans hI.2.1 (Nat.min_le_left _ _)
        have c1 : Close lim T (add1 K h1) h1 := Close.base (Or.inr rfl)
        rcases hc with ⟨x, hx, hr | hr⟩ | hr
        · exact ⟨hI.1, hl, o, h1, x, c1, Close.base (Or.inl hx), hr⟩
        · exact ⟨hI.1, hl, o, x, h1, Close.base (Or.inl hx), c1, hr⟩
        · exact ⟨hI.1, hl, o, h1, h1, c1, c1, hr⟩

/-- **S2, the two-helper collapse**, as the text states it: with no target in `K`, `M = M(K)`,
at least three non-empty groups that are all forcing, a completion with at most two helpers
exists if and only if Path 1, Path 2a or Path 2b finds one. -/
theorem S2 {lim n M : Nat} {T K : VSet} {grp : Nat → Nat}
    (hno : ∀ t, T t → ¬ K t) (hM : IsMax K M) (hM2 : 2 ≤ M)
    (hn : 3 ≤ n) (hgrp : ∀ t, T t → grp t < n) (hne : ∀ i, i < n → ∃ t, T t ∧ grp t = i)
    (hf : ∀ i, i < n → Forcing lim T K grp i) :
    Completion lim T K ↔
      (Path1 lim T K grp n (stepBound lim M) ∨ Path2a lim T K grp ∨
        Path2b lim T K grp n (stepBound lim M) (stepBound lim (stepBound lim M))) :=
  ⟨fun hc => (S2_only_if hno hM hM2 hn hgrp hne hf hc).imp id (Or.imp id path2b_of_program),
    S2_if⟩

/-- The same with Path 2b exactly as the search program runs it. -/
theorem S2_program {lim n M : Nat} {T K : VSet} {grp : Nat → Nat}
    (hno : ∀ t, T t → ¬ K t) (hM : IsMax K M) (hM2 : 2 ≤ M)
    (hn : 3 ≤ n) (hgrp : ∀ t, T t → grp t < n) (hne : ∀ i, i < n → ∃ t, T t ∧ grp t = i)
    (hf : ∀ i, i < n → Forcing lim T K grp i) :
    Completion lim T K ↔
      (Path1 lim T K grp n (stepBound lim M) ∨ Path2a lim T K grp ∨
        Path2bProgram lim T K grp n (stepBound lim M) (stepBound lim (stepBound lim M))) :=
  ⟨S2_only_if hno hM hM2 hn hgrp hne hf,
    fun h => S2_if (h.imp id (Or.imp id path2b_of_program))⟩

/-- The completions of S2 are the case `r = 2` of `Reach`, the notion that S1 uses. -/
theorem completion_iff_reach {lim : Nat} {T K : VSet} (hno : ∀ t, T t → ¬ K t) (hne : ∃ t, T t) :
    Completion lim T K ↔ Reach lim T 2 K := by
  obtain ⟨t0, ht0⟩ := hne
  constructor
  · rintro (⟨h1, hh1, hall⟩ | ⟨h1, h2, hh1, hh2, hall⟩)
    · exact Or.inr ⟨h1, hh1, Or.inl hall⟩
    · exact Or.inr ⟨h1, hh1, Or.inr ⟨h2, hh2, hall⟩⟩
  · rintro (h | ⟨h1, hh1, h | ⟨h2, hh2, hall⟩⟩)
    · exact absurd (h t0 ht0) (hno t0 ht0)
    · exact Or.inl ⟨h1, hh1, h⟩
    · exact Or.inr ⟨h1, h2, hh1, hh2, hall⟩

/-! ## 5. The last helper (L3): why "the exact last-helper search" is exact

S2 speaks of "the exact last-helper search on X succeeds".  Above this is `Last`: some last helper
completes the program.  The text finds such a helper through inverse sets.  This theorem says that
nothing is lost that way. -/

/-- **L3.**  A last helper that completes `X` solves the equations of EVERY forcing group that has
no target in `X`; so looking only at such candidates, and testing each one, is exact. -/
theorem last_helper_exact {lim n p : Nat} {T X : VSet} {grp : Nat → Nat}
    (hp : X p) (hp0 : 0 < p) (hne : ∀ i, i < n → ∃ t, T t ∧ grp t = i) :
    Last lim T X ↔
      ∃ h, (∀ i, i < n → (∀ t, T t → grp t = i → ¬ X t) → Forcing lim T X grp i →
              Solves T X grp i h) ∧
        Next lim T X h ∧ Has T (Close lim T (add1 X h)) := by
  constructor
  · rintro ⟨h, hh, hall⟩
    refine ⟨h, ?_, hh, hall⟩
    intro i hi hno hf
    obtain ⟨t, ht, hg⟩ := hne i hi
    exact solves_of_close hf hp hp0 hno hh.2.2 (hall t ht) ht hg
  · rintro ⟨h, _, hh, hall⟩
    exact ⟨h, hh, hall⟩

/-! ## 6. The canonical form (L1): every program is covered by `Reach` -/

/-- `Prog lim T S A nt nh`: starting from the values `S`, some program makes exactly the values
`A` available, with `nt` instructions that give a target and `nh` other ones (helpers).  Any
number of values may be kept; every instruction gives a value that was not available before. -/
inductive Prog (lim : Nat) (T S : VSet) : VSet → Nat → Nat → Prop
  | start : Prog lim T S S 0 0
  | target {A : VSet} {nt nh t : Nat} : Prog lim T S A nt nh → One lim A t → ¬ A t → T t →
      Prog lim T S (add1 A t) (nt + 1) nh
  | helper {A : VSet} {nt nh h : Nat} : Prog lim T S A nt nh → One lim A h → ¬ A h → ¬ T h →
      Prog lim T S (add1 A h) nt (nh + 1)

/-- The canonical sequence `K_0, K_1, ...` of the text, written from the front. -/
inductive Chain (lim : Nat) (T K : VSet) : Nat → VSet → Prop
  | nil : Chain lim T K 0 K
  | snoc {k h : Nat} {L : VSet} : Chain lim T K k L → Next lim T L h →
      Chain lim T K (k + 1) (Close lim T (add1 L h))

theorem reach_mono {lim : Nat} {T : VSet} : ∀ {r r' : Nat} {K : VSet}, r ≤ r' →
    Reach lim T r K → Reach lim T r' K := by
  intro r
  induction r with
  | zero =>
    intro r' K _ h
    cases r' with
    | zero => exact h
    | succ r' => exact Or.inl h
  | succ r ih =>
    intro r' K hle h
    cases r' with
    | zero => omega
    | succ r' =>
      rcases h with h | ⟨x, hx, hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, ih (by omega) hr⟩

theorem reach_of_chain {lim : Nat} {T K : VSet} {k : Nat} {L : VSet} (hc : Chain lim T K k L) :
    ∀ m, Reach lim T m L → Reach lim T (k + m) K := by
  induction hc with
  | nil => intro m h; rwa [Nat.zero_add]
  | @snoc k h L _ hn ih =>
    intro m hr
    have := ih (m + 1) (Or.inr ⟨h, hn, hr⟩)
    have e : k + 1 + m = k + (m + 1) := by omega
    rwa [e]

/-- The induction of L1: whatever a program has made is in the canonical set with the same number
of helpers, and that set holds nothing else but targets. -/
theorem chain_of_prog {lim nt nh : Nat} {T S A : VSet} (h : Prog lim T S A nt nh) :
    ∃ L, Chain lim T (Close lim T S) nh L ∧ (∀ x, A x → L x) ∧ (∀ x, L x → A x ∨ T x) ∧
      (∀ t, T t → One lim L t → L t) := by
  induction h with
  | start =>
    exact ⟨_, Chain.nil, fun _ hx => Close.base hx, fun _ hx => close_sub hx,
      fun _ ht h => close_closed ht h⟩
  | @target A nt nh t _ ho _ ht ih =>
    obtain ⟨L, hc, h1, h2, h3⟩ := ih
    refine ⟨L, hc, ?_, ?_, h3⟩
    · intro x hx
      rcases hx with hx | hx
      · exact h1 x hx
      · rw [hx]; exact h3 t ht (one_mono h1 ho)
    · intro x hx
      exact (h2 x hx).imp Or.inl id
  | @helper A nt nh h _ ho hnew hnT ih =>
    obtain ⟨L, hc, h1, h2, _⟩ := ih
    have hn : Next lim T L h :=
      ⟨one_mono h1 ho, fun hL => (h2 h hL).elim hnew hnT, hnT⟩
    refine ⟨_, Chain.snoc hc hn, ?_, ?_, fun _ ht h => close_closed ht h⟩
    · intro x hx
      exact Close.base (hx.imp (h1 x) id)
    · intro x hx
      rcases close_sub hx with (hx | hx) | hx
      · exact (h2 x hx).imp Or.inl id
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx

/-- **L1, the direction a lower bound needs.**  A program from `S` that makes all targets with at
most `r` helpers is found in canonical form. -/
theorem reach_of_program {lim nt nh r : Nat} {T S A : VSet} (h : Prog lim T S A nt nh)
    (hall : Has T A) (hr : nh ≤ r) : Reach lim T r (Close lim T S) := by
  obtain ⟨L, hc, h1, _, _⟩ := chain_of_prog h
  have := reach_of_chain hc 0 (fun t ht => h1 t (hall t ht))
  exact reach_mono hr this

/-- A closed set is its own closure. -/
theorem close_eq_self {lim : Nat} {T K : VSet} (hcl : ∀ t, T t → One lim K t → K t) :
    Close lim T K = K := by
  funext x
  refine propext ⟨fun h => ?_, Close.base⟩
  induction h with
  | base hx => exact hx
  | @step o a b t _ _ ht h1 h2 hr iha ihb => exact hcl t ht ⟨h1, h2, o, a, b, iha, ihb, hr⟩

/-- **What `Reach` means for a closed set.**  Let `K` be closed (every target one instruction away
is already in it).  If any program that starts from the values `K` makes all targets with at most
`r` helpers, then `Reach lim T r K`.  So "not `Reach`" excludes every such program. -/
theorem reach_of_program_closed {lim nt nh r : Nat} {T K A : VSet}
    (hcl : ∀ t, T t → One lim K t → K t) (h : Prog lim T K A nt nh)
    (hall : Has T A) (hr : nh ≤ r) : Reach lim T r K := by
  have := reach_of_program h hall hr
  rwa [close_eq_self hcl] at this

/-- Different targets that are no start values need one target instruction each. -/
theorem target_count {lim nt nh : Nat} {T S A : VSet} (h : Prog lim T S A nt nh) :
    ∀ L : List Nat, L.Nodup → (∀ t, t ∈ L → T t ∧ ¬ S t ∧ A t) → L.length ≤ nt := by
  induction h with
  | start =>
    intro L _ hL
    cases L with
    | nil => simp
    | cons x l => have := hL x (by simp); exact absurd this.2.2 this.2.1
  | @target A nt nh t _ _ _ _ ih =>
    intro L hnd hL
    by_cases hmem : t ∈ L
    · have h1 := ih (L.erase t) (hnd.erase t) (by
        intro x hx
        have hx' := (List.Nodup.mem_erase_iff hnd).1 hx
        obtain ⟨a, b, c⟩ := hL x hx'.2
        exact ⟨a, b, c.resolve_right hx'.1⟩)
      rw [List.length_erase_of_mem hmem] at h1
      omega
    · have h1 := ih L hnd (by
        intro x hx
        obtain ⟨a, b, c⟩ := hL x hx
        exact ⟨a, b, c.resolve_right (fun e => hmem (by rw [← e]; exact hx))⟩)
      omega
  | @helper A nt nh h _ _ _ hnT ih =>
    intro L hnd hL
    exact ih L hnd (by
      intro x hx
      obtain ⟨a, b, c⟩ := hL x hx
      exact ⟨a, b, c.resolve_right (fun e => hnT (by rw [← e]; exact a))⟩)

/-! ## 7. The 60-bit puzzle itself -/

/-- Six registers; `none` is an empty register. -/
abbrev Regs := Fin 6 → Option Nat

/-- A run of the real puzzle, as `earlier-pack/verify_witness.py` replays it: the instruction
`[op, i, j, k]` writes (register i) op (register j) into register k; every value stays in
`1 .. lim`.  `Machine lim R0 R seen n`: after `n` instructions from the registers `R0` the
registers are `R`, and `seen` are the start values and all values made so far. -/
inductive Machine (lim : Nat) (R0 : Regs) : Regs → VSet → Nat → Prop
  | start : Machine lim R0 R0 (fun x => ∃ i, R0 i = some x) 0
  | step {R : Regs} {seen : VSet} {n : Nat} {o : Op} {i j k : Fin 6} {a b v : Nat} :
      Machine lim R0 R seen n → R i = some a → R j = some b → o.res a b = some v →
      1 ≤ v → v ≤ lim →
      Machine lim R0 (fun r => if r = k then some v else R r) (add1 seen v) (n + 1)

/-- A run of the real puzzle is a program of the model with at most as many instructions: forget
the register numbers and leave out every instruction that repeats a value. -/
theorem prog_of_machine {lim n : Nat} {T : VSet} {R0 R : Regs} {seen : VSet}
    (h : Machine lim R0 R seen n) :
    ∃ A nt nh, Prog lim T (fun x => ∃ i, R0 i = some x) A nt nh ∧ nt + nh ≤ n ∧
      (∀ x, seen x → A x) ∧ (∀ i x, R i = some x → A x) := by
  induction h with
  | start => exact ⟨_, 0, 0, Prog.start, by omega, fun _ hx => hx, fun i x hx => ⟨i, hx⟩⟩
  | @step R seen n o i j k a b v _ hi hj hr h1 h2 ih =>
    obtain ⟨A, nt, nh, hp, hle, hs, hR⟩ := ih
    have ho : One lim A v := ⟨h1, h2, o, a, b, hR i a hi, hR j b hj, hr⟩
    by_cases hv : A v
    · refine ⟨A, nt, nh, hp, by omega, ?_, ?_⟩
      · intro x hx
        rcases hx with hx | hx
        · exact hs x hx
        · rw [hx]; exact hv
      · intro r x hx
        by_cases hk : r = k
        · simp only [hk, ite_true, Option.some.injEq] at hx; rw [← hx]; exact hv
        · simp only [hk, ite_false] at hx; exact hR r x hx
    · have regs : ∀ r x, (if r = k then some v else R r) = some x → add1 A v x := by
        intro r x hx
        by_cases hk : r = k
        · simp only [hk, ite_true, Option.some.injEq] at hx; exact Or.inr hx.symm
        · simp only [hk, ite_false] at hx; exact Or.inl (hR r x hx)
      by_cases hT : T v
      · exact ⟨add1 A v, nt + 1, nh, Prog.target hp ho hv hT, by omega,
          fun x hx => hx.imp (hs x) id, regs⟩
      · exact ⟨add1 A v, nt, nh + 1, Prog.helper hp ho hv hT, by omega,
          fun x hx => hx.imp (hs x) id, regs⟩

/-- The limit, the start values and the seven targets of the 60-bit puzzle. -/
def lim60 : Nat := 10 ^ 18
def regs60 : Regs := fun i => if i = 0 then some 3 else if i = 1 then some 5 else none
def S60 : VSet := fun x => ∃ i, regs60 i = some x
def targets60 : List Nat :=
  [1000000007, 1000000012, 2000000014, 1000000000039, 1000000000044, 2 ^ 58 - 1, 2 ^ 58 + 2]
def T60 : VSet := fun t => t ∈ targets60
def Top60 : VSet := fun t => t = 2 ^ 58 - 1 ∨ t = 2 ^ 58 + 2

theorem S60_iff (x : Nat) : S60 x ↔ x = 3 ∨ x = 5 := by
  constructor
  · rintro ⟨i, hi⟩
    unfold regs60 at hi
    split at hi
    · exact Or.inl (Option.some.inj hi).symm
    · split at hi
      · exact Or.inr (Option.some.inj hi).symm
      · cases hi
  · rintro (h | h)
    · exact ⟨0, by rw [h]; rfl⟩
    · exact ⟨1, by rw [h]; rfl⟩

/-- **What the computer search has to deliver.**  If no canonical sequence with at most 9 helpers
reaches the seven targets (this is the EXCLUDED verdict of the search program), then every program
of the real 6-register puzzle that makes all seven targets has at least 17 instructions. -/
theorem bound_17_from_search
    (hsearch : ¬ Reach lim60 T60 9 (Close lim60 T60 S60))
    {R : Regs} {seen : VSet} {n : Nat} (hm : Machine lim60 regs60 R seen n)
    (hall : ∀ t, T60 t → seen t) : 17 ≤ n := by
  obtain ⟨A, nt, nh, hp, hle, hs, _⟩ := prog_of_machine (T := T60) hm
  have hA : Has T60 A := fun t ht => hs t (hall t ht)
  have h7 : targets60.length ≤ nt := by
    refine target_count hp targets60 (by decide) ?_
    intro t ht
    refine ⟨ht, ?_, hA t ht⟩
    intro hS
    have hS' := (S60_iff t).1 hS
    have hbig : ∀ t ∈ targets60, ¬ (t = 3 ∨ t = 5) := by decide
    exact hbig t ht hS'
  have h7' : 7 ≤ nt := h7
  have h9 : ¬ nh ≤ 9 := fun h => hsearch (reach_of_program hp hA h)
  omega

/-! ### S1 for the 60-bit targets: the thresholds of the search program -/

theorem not_square {q t : Nat} (h1 : q * q < t) (h2 : t < (q + 1) * (q + 1)) :
    ∀ a, t ≠ a * a := by
  intro a e
  rw [e] at h1 h2
  by_cases hq : a ≤ q
  · have := Nat.mul_le_mul hq hq
    omega
  · have hq' : q + 1 ≤ a := by omega
    have := Nat.mul_le_mul hq' hq'
    omega

theorem isCbrtCeil_of {n c : Nat} (h1 : c ^ 3 < n) (h2 : n ≤ (c + 1) ^ 3) :
    IsCbrtCeil n (c + 1) := by
  refine ⟨h2, ?_⟩
  intro d hd
  by_cases hdc : d ≤ c
  · have := Nat.pow_le_pow_left hdc 3; omega
  · omega

/-- C4 for the seven targets: none is a perfect square. -/
theorem C4_60 : ∀ t, T60 t → ∀ a, t ≠ a * a := by
  intro t ht
  simp only [T60, targets60, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h | h | h | h | h | h | h <;> rw [h]
  · exact not_square (q := 31622) (by decide) (by decide)
  · exact not_square (q := 31622) (by decide) (by decide)
  · exact not_square (q := 44721) (by decide) (by decide)
  · exact not_square (q := 1000000) (by decide) (by decide)
  · exact not_square (q := 1000000) (by decide) (by decide)
  · exact not_square (q := 536870911) (by decide) (by decide)
  · exact not_square (q := 536870912) (by decide) (by decide)

/-- C1 and C2 for the seven targets, with the two largest ones as `Top`. -/
theorem C12_60 : ∀ u l, Top60 u → T60 l → ¬ Top60 l → 2 * l < u ∧ ¬ l ∣ u := by
  intro u l hu hl hn
  have key : ∀ u ∈ [2 ^ 58 - 1, 2 ^ 58 + 2],
      ∀ l ∈ [1000000007, 1000000012, 2000000014, 1000000000039, 1000000000044],
        2 * l < u ∧ ¬ l ∣ u := by decide
  refine key u ?_ l ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hu
  · simp only [T60, targets60, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    unfold Top60 at hn
    omega

theorem min_T60 : IsMin T60 1000000007 := by
  refine ⟨(by decide : 1000000007 ∈ targets60), ?_⟩
  have : ∀ x ∈ targets60, 1000000007 ≤ x := by decide
  exact this

theorem min_Top60 : IsMin Top60 (2 ^ 58 - 1) := by
  refine ⟨Or.inl rfl, ?_⟩
  intro x hx
  unfold Top60 at hx
  omega

theorem c0_60 : IsCbrtCeil 1000000007 1001 := isCbrtCeil_of (c := 1000) (by decide) (by decide)

theorem cTop_60 : IsCbrtCeil (2 ^ 58 - 1) 660562 :=
  isCbrtCeil_of (c := 660561) (by decide) (by decide)

/-- **S1 for the 60-bit puzzle**: `G_ns = 660562`. -/
theorem S1_60 {K : VSet} {M r : Nat} (hno : ∀ t, T60 t → ¬ K t) (hM : IsMax K M) (h2 : 2 ≤ M)
    (hr : 1 ≤ r) (hreach : Reach lim60 T60 r K) : 660562 ≤ M ^ 2 ^ (r - 1) := by
  have hTop : ∀ t, Top60 t → T60 t := by
    intro t ht
    rcases ht with h | h <;> rw [h]
    · exact (by decide : 2 ^ 58 - 1 ∈ targets60)
    · exact (by decide : 2 ^ 58 + 2 ∈ targets60)
  have h := S1_strong hTop C4_60 (fun u l hu hl hn => (C12_60 u l hu hl hn).1)
    (fun u l hu hl hn => (C12_60 u l hu hl hn).2) min_T60 c0_60 min_Top60 cTop_60 hno hM h2 hr hreach
  have e : min 660562 (1001 ^ 2) = 660562 := by decide
  rwa [e] at h

/-- The four thresholds of the text: a closed set without targets whose largest value is below
660562, 813, 29 or 6 cannot be completed with 1, 2, 3 or 4 further helpers. -/
theorem thresholds_60 {K : VSet} {M : Nat} (hno : ∀ t, T60 t → ¬ K t) (hM : IsMax K M)
    (h2 : 2 ≤ M) :
    (M < 660562 → ¬ Reach lim60 T60 1 K) ∧ (M < 813 → ¬ Reach lim60 T60 2 K) ∧
    (M < 29 → ¬ Reach lim60 T60 3 K) ∧ (M < 6 → ¬ Reach lim60 T60 4 K) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hlt hr
  · have h := S1_60 hno hM h2 (by omega) hr
    have p : M ^ 2 ^ (1 - 1) ≤ 660561 ^ 2 ^ (1 - 1) := Nat.pow_le_pow_left (by omega) _
    exact absurd (Nat.le_trans h p) (by decide)
  · have h := S1_60 hno hM h2 (by omega) hr
    have p : M ^ 2 ^ (2 - 1) ≤ 812 ^ 2 ^ (2 - 1) := Nat.pow_le_pow_left (by omega) _
    exact absurd (Nat.le_trans h p) (by decide)
  · have h := S1_60 hno hM h2 (by omega) hr
    have p : M ^ 2 ^ (3 - 1) ≤ 28 ^ 2 ^ (3 - 1) := Nat.pow_le_pow_left (by omega) _
    exact absurd (Nat.le_trans h p) (by decide)
  · have h := S1_60 hno hM h2 (by omega) hr
    have p : M ^ 2 ^ (4 - 1) ≤ 5 ^ 2 ^ (4 - 1) := Nat.pow_le_pow_left (by omega) _
    exact absurd (Nat.le_trans h p) (by decide)

/-! ## 8. The same notions as programs that run

`closeL`, `nextL` and `reachB` compute `Close`, `Next` and `Reach` for finite lists, and the
theorems below say that they compute exactly that.  They are used for the worked examples and for
the comparison with a Python version that was written from the text (`check.py`). -/

def allOps : List Op := [.add, .sub, .mul, .div]

theorem mem_allOps (o : Op) : o ∈ allOps := by cases o <;> simp [allOps]

/-- All results of one instruction from the list `K` (before the limits). -/
def results (K : List Nat) : List Nat :=
  K.flatMap fun a => K.flatMap fun b => allOps.filterMap fun o => o.res a b

theorem mem_results {K : List Nat} {v : Nat} :
    v ∈ results K ↔ ∃ (o : Op) (a b : Nat), a ∈ K ∧ b ∈ K ∧ o.res a b = some v := by
  simp only [results, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, o, _, hr⟩
    exact ⟨o, a, b, ha, hb, hr⟩
  · rintro ⟨o, a, b, ha, hb, hr⟩
    exact ⟨a, ha, b, hb, o, mem_allOps o, hr⟩

/-- Is `v` one instruction away from the list `K`? -/
def oneB (lim : Nat) (K : List Nat) (v : Nat) : Bool :=
  decide (1 ≤ v) && (decide (v ≤ lim) && decide (v ∈ results K))

theorem oneB_iff {lim : Nat} {K : List Nat} {v : Nat} :
    oneB lim K v = true ↔ One lim (fun x => x ∈ K) v := by
  simp only [oneB, One, Bool.and_eq_true, decide_eq_true_eq, mem_results]

/-- `next(K)` as a list without repetitions. -/
def nextL (lim : Nat) (T K : List Nat) : List Nat :=
  ((results K).filter fun v =>
    decide (1 ≤ v) && (decide (v ≤ lim) && (decide (v ∉ K) && decide (v ∉ T)))).eraseDups

theorem mem_nextL {lim : Nat} {T K : List Nat} {v : Nat} :
    v ∈ nextL lim T K ↔ Next lim (fun x => x ∈ T) (fun x => x ∈ K) v := by
  simp only [nextL, List.mem_eraseDups, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    mem_results, Next, One]
  constructor
  · rintro ⟨h, h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2, h⟩, h3, h4⟩; exact ⟨h, h1, h2, h3, h4⟩

/-- Add one computable target after the other; `rest` are the targets not yet added. -/
def closeAux (lim : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, K => K
  | n + 1, rest, K =>
    match rest.find? (oneB lim K) with
    | none => K
    | some t => closeAux lim n (rest.erase t) (t :: K)

/-- `close(K)` as a list. -/
def closeL (lim : Nat) (T K : List Nat) : List Nat := closeAux lim T.length T K

theorem closeAux_sound {lim : Nat} {T K0 : List Nat} : ∀ (n : Nat) (rest K : List Nat),
    (∀ t, t ∈ rest → t ∈ T) →
    (∀ v, v ∈ K → Close lim (fun x => x ∈ T) (fun x => x ∈ K0) v) →
    ∀ v, v ∈ closeAux lim n rest K → Close lim (fun x => x ∈ T) (fun x => x ∈ K0) v := by
  intro n
  induction n with
  | zero => intro rest K _ hK v hv; exact hK v hv
  | succ n ih =>
    intro rest K hrest hK v hv
    unfold closeAux at hv
    split at hv
    · exact hK v hv
    · rename_i t hf
      have ht : t ∈ rest := List.mem_of_find?_eq_some hf
      have ho : oneB lim K t = true := by simpa using List.find?_some hf
      refine ih _ _ (fun x hx => hrest x (List.mem_of_mem_erase hx)) ?_ v hv
      intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        exact close_closed (hrest t ht) (one_mono hK (oneB_iff.1 ho))
      · exact hK x hx

theorem closeAux_sub {lim : Nat} : ∀ (n : Nat) (rest K : List Nat) (v : Nat),
    v ∈ K → v ∈ closeAux lim n rest K := by
  intro n
  induction n with
  | zero => intro rest K v hv; exact hv
  | succ n ih =>
    intro rest K v hv
    unfold closeAux
    split
    · exact hv
    · exact ih _ _ v (List.mem_cons_of_mem _ hv)

theorem closeAux_closed {lim : Nat} {T : List Nat} : ∀ (n : Nat) (rest K : List Nat),
    rest.length ≤ n → (∀ t, t ∈ T → t ∈ rest ∨ t ∈ K) →
    ∀ t, t ∈ T → One lim (fun x => x ∈ closeAux lim n rest K) t → t ∈ closeAux lim n rest K := by
  intro n
  induction n with
  | zero =>
    intro rest K hlen hT t ht _
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    rcases hT t ht with h | h
    · rw [this] at h; cases h
    · exact h
  | succ n ih =>
    intro rest K hlen hT t ht ho
    unfold closeAux at ho ⊢
    split at ho
    · rename_i hf
      rcases hT t ht with h | h
      · have := List.find?_eq_none.1 hf t h
        exact absurd (oneB_iff.2 ho) this
      · exact h
    · rename_i u hf
      have hu : u ∈ rest := List.mem_of_find?_eq_some hf
      refine ih (rest.erase u) (u :: K) ?_ ?_ t ht ho
      · rw [List.length_erase_of_mem hu]; omega
      · intro x hx
        rcases hT x hx with h | h
        · by_cases hxu : x = u
          · exact Or.inr (by rw [hxu]; exact List.mem_cons_self)
          · exact Or.inl ((List.mem_erase_of_ne hxu).2 h)
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-- `closeL` computes exactly the closure of the model. -/
theorem mem_closeL {lim : Nat} {T K : List Nat} {v : Nat} :
    v ∈ closeL lim T K ↔ Close lim (fun x => x ∈ T) (fun x => x ∈ K) v := by
  constructor
  · intro h
    exact closeAux_sound _ _ _ (fun _ ht => ht) (fun _ hv => Close.base hv) v h
  · intro h
    induction h with
    | base h => exact closeAux_sub _ _ _ _ h
    | step _ _ ht h1 h2 hr iha ihb =>
      exact closeAux_closed _ _ _ (Nat.le_refl _) (fun _ ht => Or.inl ht) _ ht
        ⟨h1, h2, _, _, _, iha, ihb, hr⟩

/-- Can all targets be reached from the list `K` with at most `r` helpers?  Plain enumeration. -/
def reachB (lim : Nat) (T : List Nat) : Nat → List Nat → Bool
  | 0, K => T.all fun t => decide (t ∈ K)
  | r + 1, K => (T.all fun t => decide (t ∈ K)) ||
      (nextL lim T K).any fun h => reachB lim T r (closeL lim T (h :: K))

theorem reachB_iff {lim : Nat} {T : List Nat} : ∀ (r : Nat) (K : List Nat),
    reachB lim T r K = true ↔ Reach lim (fun x => x ∈ T) r (fun x => x ∈ K) := by
  intro r
  induction r with
  | zero => intro K; simp [reachB, Reach, Has]
  | succ r ih =>
    intro K
    have e : ∀ h, (fun x => x ∈ closeL lim T (h :: K)) =
        Close lim (fun x => x ∈ T) (add1 (fun x => x ∈ K) h) := by
      intro h
      have e1 : (fun x => x ∈ h :: K) = add1 (fun x => x ∈ K) h := by
        funext x
        simp only [List.mem_cons, add1]
        exact propext Or.comm
      funext x
      rw [← e1]
      exact propext mem_closeL
    simp only [reachB, Reach, Has, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.any_eq_true, mem_nextL, ih, e]

/-! ## 9. Worked examples: the conditions can be met, and C4 is needed

A theorem whose conditions can never hold says nothing.  These small cases show that this is not
so here. -/

/-- "Forcing" can be checked on lists. -/
theorem forcing_of_check {lim i : Nat} {T K : List Nat} {grp : Nat → Nat}
    (h : ∀ t ∈ T, grp t = i →
      oneB lim (K ++ T.filter fun x => decide (grp x ≠ i)) t = false) :
    Forcing lim (fun x => x ∈ T) (fun x => x ∈ K) grp i := by
  intro t ht hi ho
  have h1 := h t ht hi
  have h2 : oneB lim (K ++ T.filter fun x => decide (grp x ≠ i)) t = true := by
    refine oneB_iff.2 (one_mono ?_ ho)
    intro x hx
    rcases hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨hx.1, by simpa using hx.2⟩)
  rw [h1] at h2
  cases h2

/-- All conditions of S2 together. -/
def S2Conditions (lim n M : Nat) (T K : VSet) (grp : Nat → Nat) : Prop :=
  (∀ t, T t → ¬ K t) ∧ IsMax K M ∧ 2 ≤ M ∧ 3 ≤ n ∧ (∀ t, T t → grp t < n) ∧
    (∀ i, i < n → ∃ t, T t ∧ grp t = i) ∧ (∀ i, i < n → Forcing lim T K grp i)

/-- Three groups: `{a}`, `{b}` and the rest. -/
def three (a b t : Nat) : Nat := if t = a then 0 else if t = b then 1 else 2

theorem conditions_of_check {lim M a b : Nat} {T K : List Nat}
    (h1 : ∀ t ∈ T, t ∉ K) (h2 : M ∈ K ∧ ∀ x ∈ K, x ≤ M) (h3 : 2 ≤ M)
    (h4 : ∀ t ∈ T, three a b t < 3) (h5 : ∀ i, i < 3 → ∃ t, t ∈ T ∧ three a b t = i)
    (h6 : ∀ i, i < 3 → ∀ t ∈ T, three a b t = i →
      oneB lim (K ++ T.filter fun x => decide (three a b x ≠ i)) t = false) :
    S2Conditions lim 3 M (fun x => x ∈ T) (fun x => x ∈ K) (three a b) :=
  ⟨h1, h2, h3, Nat.le_refl 3, h4, h5, fun i hi => forcing_of_check (h6 i hi)⟩

/-- An example with a completion: from 2 and 3 with the helpers 6 and 36 one gets
30 = 36 - 6, 42 = 36 + 6 and 38 = 36 + 2.  (Only Path 2a finds it.) -/
theorem S2_example_yes :
    S2Conditions 60 3 3 (fun x => x ∈ [30, 38, 42]) (fun x => x ∈ [2, 3]) (three 30 38) ∧
    Completion 60 (fun x => x ∈ [30, 38, 42]) (fun x => x ∈ [2, 3]) := by
  refine ⟨conditions_of_check (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), ?_⟩
  exact (completion_iff_reach (by decide) ⟨30, by decide⟩).2 ((reachB_iff 2 [2, 3]).1
    (by decide +kernel))

/-- An example without a completion: the same start, one target changed from 38 to 37. -/
theorem S2_example_no :
    S2Conditions 60 3 3 (fun x => x ∈ [30, 37, 42]) (fun x => x ∈ [2, 3]) (three 30 37) ∧
    ¬ Completion 60 (fun x => x ∈ [30, 37, 42]) (fun x => x ∈ [2, 3]) := by
  refine ⟨conditions_of_check (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), ?_⟩
  intro h
  have h' := (reachB_iff 2 [2, 3]).2
    ((completion_iff_reach (by decide) ⟨30, by decide⟩).1 h)
  exact absurd h' (by decide +kernel)

/-- S1 is sharp for `r = 1`: from 2, with the helper 4, one gets 8 = 4 * 2, and
`c0 = 2 = M^(2^0)`. -/
theorem S1_example_sharp :
    (∀ t, t ∈ [8] → ∀ a, t ≠ a * a) ∧ IsMin (fun x => x ∈ [8]) 8 ∧ IsCbrtCeil 8 2 ∧
    (∀ t, t ∈ [8] → ¬ t ∈ [2]) ∧ IsMax (fun x => x ∈ [2]) 2 ∧
    Reach 100 (fun x => x ∈ [8]) 1 (fun x => x ∈ [2]) ∧ 2 = 2 ^ 2 ^ (1 - 1) := by
  refine ⟨?_, ⟨by decide, by decide⟩, isCbrtCeil_of (c := 1) (by decide) (by decide), by decide,
    ⟨by decide, by decide⟩, (reachB_iff 1 [2]).1 (by decide +kernel), by decide⟩
  intro t ht
  rw [List.mem_singleton.1 ht]
  exact not_square (q := 2) (by decide) (by decide)

/-- Without C4 rule S1 is false: from 2, with the helper 4, one gets the square 16 = 4 * 4, but
the cube root of 16 rounded up is 3, more than `M = 2`. -/
theorem S1_needs_C4 :
    IsMin (fun x => x ∈ [16]) 16 ∧ IsCbrtCeil 16 3 ∧ (∀ t, t ∈ [16] → ¬ t ∈ [2]) ∧
    IsMax (fun x => x ∈ [2]) 2 ∧ Reach 100 (fun x => x ∈ [16]) 1 (fun x => x ∈ [2]) ∧
    ¬ 3 ≤ 2 ^ 2 ^ (1 - 1) :=
  ⟨⟨by decide, by decide⟩, isCbrtCeil_of (c := 2) (by decide) (by decide), by decide,
    ⟨by decide, by decide⟩, (reachB_iff 1 [2]).1 (by decide +kernel), by decide⟩

end DoubleLilyPad
