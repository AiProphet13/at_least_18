/-
Quiet sets: nothing speaks for a completion with two more helpers.

`quiet_no`: a quiet set cannot be finished with two more helpers.
`quiet_add`: what has to be checked so that `K + h` is quiet again.  So the same test works level
after level, and only what `h` adds has to be looked at.
Everything here is about sets, not about the program.
-/
import Proof

namespace Search18
open DoubleLilyPad Std Search17

/-! ## 1. Quiet sets -/

/-- Nothing speaks for a completion of `K` with two more helpers. -/
structure Quiet (K : VSet) : Prop where
  pos : ∀ x, K x → 0 < x
  mem : ∃ p, K p
  noT : ∀ t, T60 t → ¬ K t
  forc : ∀ i, i < 3 → Forcing lim60 T60 K grp i
  k1 : ∀ v, Next lim60 T60 K v → (∀ i, ¬ D K i v ∧ ¬ S i v) ∧ ¬ PP v ∧ ¬ HS v
  k2 : ∀ z i j, z ≤ lim → i ≠ j → D K i z → ¬ D K j z ∧ ¬ S j z

/-- A quiet set cannot be finished with two more helpers. -/
theorem quiet_no {K : VSet} (q : Quiet K) : ¬ Reach lim60 T60 2 K := by
  obtain ⟨p, hp⟩ := q.mem
  intro hr
  rcases two_left q.pos hp q.noT q.forc hr with ⟨v, hv, hc, _⟩ | ⟨z, i, j, _, zl, hij, di, dj⟩
  · obtain ⟨b1, b2, b3⟩ := q.k1 v hv
    rcases hc with ⟨i, d | s⟩ | c | c
    · exact (b1 i).1 d
    · exact (b1 i).2 s
    · exact b2 c
    · exact b3 c
  · rcases dj with dj | dj
    · exact (q.k2 z i j zl hij di).1 dj
    · exact (q.k2 z i j zl hij di).2 dj

/-- The inverse set of `K + h`: that of `K`, and what `h` gives. -/
theorem D_split {K : VSet} {h i z : Nat} (hd : D (add1 K h) i z) :
    D K i z ∨ ∃ t, T60 t ∧ grp t = i ∧ Pair t h z := by
  obtain ⟨t, ht, hg, ⟨a, ha | ha, q⟩ | e⟩ := hd
  · exact Or.inl ⟨t, ht, hg, Or.inl ⟨a, ha, q⟩⟩
  · rw [ha] at q; exact Or.inr ⟨t, ht, hg, q⟩
  · exact Or.inl ⟨t, ht, hg, Or.inr e⟩

theorem pair_pos {a b v : Nat} (a0 : 0 < a) (b0 : 0 < b) (p : Pair a b v) : 0 < v := by
  rcases pair_cases p with e | e | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, e⟩ | ⟨_, e⟩
  · omega
  · rw [e]; exact Nat.mul_pos a0 b0
  · exact h
  · exact h
  · exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at e; omega)
  · exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at e; omega)

/-- **From a quiet set to the next one.**  `h1` and `h2` are the checks for this `h`. -/
theorem quiet_add {K : VSet} {h : Nat} (q : Quiet K) (hh : Next lim60 T60 K h)
    (h1 : ∀ x v, (K x ∨ x = h) → Pair h x v → v ≤ lim →
      (∀ i, ¬ D K i v ∧ ¬ S i v) ∧ ¬ PP v ∧ ¬ HS v ∧ ∀ t, T60 t → ¬ Pair t h v)
    (h2 : ∀ t z, T60 t → Pair t h z → z ≤ lim →
      ¬ Next lim60 T60 K z ∧ ∀ j, j ≠ grp t → ¬ D K j z ∧ ¬ S j z) :
    Quiet (add1 K h) := by
  have h0 : 0 < h := hh.1.1
  have hn := (q.k1 h hh).1
  refine ⟨?_, q.mem.imp fun _ hp => Or.inl hp, ?_, forcing_step q.pos h0 q.forc hn, ?_, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    · exact q.pos x hx
    · rw [hx]; exact h0
  · intro t ht hx
    rcases hx with hx | hx
    · exact q.noT t ht hx
    · rw [hx] at ht; exact hh.2.2 ht
  · intro v hv
    have vl : v ≤ lim := by have := hv.1.2.1; rwa [lim_eq] at this
    rcases one_add1 hv.1 with ho | ⟨x, hx, p⟩
    · have nv : Next lim60 T60 K v := ⟨ho, fun hk => hv.2.1 (Or.inl hk), hv.2.2⟩
      obtain ⟨b1, b2, b3⟩ := q.k1 v nv
      refine ⟨fun i => ⟨fun d => ?_, (b1 i).2⟩, b2, b3⟩
      rcases D_split d with d | ⟨t, ht, _, p⟩
      · exact (b1 i).1 d
      · exact (h2 t v ht p vl).1 nv
    · obtain ⟨b1, b2, b3, b4⟩ := h1 x v hx p vl
      refine ⟨fun i => ⟨fun d => ?_, (b1 i).2⟩, b2, b3⟩
      rcases D_split d with d | ⟨t, ht, _, p'⟩
      · exact (b1 i).1 d
      · exact b4 t ht p'
  · intro z i j zl hij di
    rcases D_split di with di | ⟨t, ht, hg, p⟩
    · refine ⟨fun dj => ?_, (q.k2 z i j zl hij di).2⟩
      rcases D_split dj with dj | ⟨u, hu, hg', p'⟩
      · exact (q.k2 z i j zl hij di).1 dj
      · exact ((h2 u z hu p' zl).2 i (by rw [hg']; exact hij)).1 di
    · have hjt : j ≠ grp t := by rw [hg]; exact hij.symm
      refine ⟨fun dj => ?_, ((h2 t z ht p zl).2 j hjt).2⟩
      rcases D_split dj with dj | ⟨u, hu, hg', p'⟩
      · exact ((h2 t z ht p zl).2 j hjt).1 dj
      · have z0 : 0 < z := pair_pos (T_pos ht) h0 p
        exact (q.k1 h hh).2.1 ⟨z, t, u, z0, ht, hu, by rw [hg, hg']; exact hij,
          pair_back (T_pos ht) h0 z0 p, pair_back (T_pos hu) h0 z0 p'⟩

/-- After a possible helper a quiet set stays closed. -/
theorem quiet_closed {K : VSet} {h : Nat} (q : Quiet K) (hh : Next lim60 T60 K h) :
    Close lim60 T60 (add1 K h) = add1 K h :=
  closed_step q.pos hh.1.1 q.forc (q.k1 h hh).1

/-- A quiet set does not hold all targets. -/
theorem quiet_has {K : VSet} (q : Quiet K) : ¬ Has T60 K :=
  fun h => q.noT _ min_T60.1 (h _ min_T60.1)

theorem isMax_add1 {K : VSet} {m h : Nat} (hm : IsMax K m) : IsMax (add1 K h) (max m h) := by
  constructor
  · by_cases hle : h ≤ m
    · have : max m h = m := by omega
      rw [this]; exact Or.inl hm.1
    · have : max m h = h := by omega
      exact Or.inr this
  · intro x hx
    rcases hx with hx | hx
    · have := hm.2 x hx; omega
    · rw [hx]; omega

/-! ## 2. Values in range -/

/-- All values are in the range of the puzzle. -/
def Rng (K : VSet) : Prop := ∀ x, K x → 0 < x ∧ x ≤ lim

theorem T_le {t : Nat} (h : T60 t) : t ≤ lim := by
  have key : ∀ t ∈ Ts, t ≤ lim := by decide
  exact key t (mem_Ts.1 h)

theorem next_rng {K : VSet} {h : Nat} (hh : Next lim60 T60 K h) : 0 < h ∧ h ≤ lim :=
  ⟨hh.1.1, by have := hh.1.2.1; rwa [lim_eq] at this⟩

theorem rng_close {K : VSet} {h : Nat} (hr : Rng K) (hh : 0 < h ∧ h ≤ lim) :
    Rng (Close lim60 T60 (add1 K h)) := by
  intro x hx
  rcases close_sub hx with (hx | hx) | hx
  · exact hr x hx
  · rw [hx]; exact hh
  · exact ⟨T_pos hx, T_le hx⟩

/-- The list of results holds nothing else. -/
theorem resL_sound {a b v : Nat} (a0 : 0 < a ∧ a ≤ lim) (b0 : 0 < b ∧ b ≤ lim)
    (h : v ∈ resL a b) : Pair a b v ∧ v ≤ lim := by
  unfold resL at h
  simp only [List.mem_append] at h
  rcases h with h | h | h
  · split at h
    · rename_i hl
      have e : v = a + b := by simpa using h
      rw [e]; exact ⟨pair_add a b, hl⟩
    · cases h
  · split at h
    · rename_i hl
      have e : v = a * b := by simpa using h
      rw [e]; exact ⟨pair_mul a b, (Nat.le_div_iff_mul_le b0.1).1 hl⟩
    · cases h
  · split at h
    · rcases List.mem_cons.1 h with h | h
      · exact ⟨pair_comm (pair_sub (by omega) (by omega)), by omega⟩
      · split at h
        · rename_i hm
          have e : v = b / a := by simpa using h
          rw [e]
          exact ⟨pair_comm (pair_div a0.1 (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm),
            Nat.le_trans (Nat.div_le_self b a) b0.2⟩
        · cases h
    · split at h
      · rcases List.mem_cons.1 h with h | h
        · exact ⟨pair_sub (by omega) (by omega), by omega⟩
        · split at h
          · rename_i hm
            have e : v = a / b := by simpa using h
            rw [e]
            exact ⟨pair_div b0.1 (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm,
              Nat.le_trans (Nat.div_le_self a b) a0.2⟩
          · cases h
      · have e : v = 1 := by simpa using h
        have e' : a = b := by omega
        rw [e, e']; exact ⟨pair_div b0.1 (Nat.one_mul b).symm, by omega⟩

theorem mem_pairL_inv {v : Nat} : ∀ {K : List Nat}, v ∈ pairL K →
    ∃ a, a ∈ K ∧ ∃ b, b ∈ K ∧ v ∈ resL a b
  | x :: xs, h => by
    rw [pairL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y, hy, hv⟩ := List.mem_flatMap.1 h
      exact ⟨x, List.mem_cons_self, y, hy, hv⟩
    · obtain ⟨a, ha, b, hb, hv⟩ := mem_pairL_inv h
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hv⟩

theorem one_of_pairL {K : Key} (hr : Rng (fun x => x ∈ K)) {v : Nat} (h : v ∈ pairL K) :
    One lim60 (fun x => x ∈ K) v := by
  obtain ⟨a, ha, b, hb, hv⟩ := mem_pairL_inv h
  obtain ⟨p, hl⟩ := resL_sound (hr a ha) (hr b hb) hv
  have v0 := pair_pos (hr a ha).1 (hr b hb).1 p
  obtain ⟨o, e | e⟩ := p
  · exact ⟨v0, by rw [lim_eq]; exact hl, o, a, b, ha, hb, e⟩
  · exact ⟨v0, by rw [lim_eq]; exact hl, o, b, a, hb, ha, e⟩

/-- `nextS` is exactly the set of possible helpers. -/
theorem next_iff {K : Key} (hr : Rng (fun x => x ∈ K)) {h : Nat} :
    h ∈ nextS K ↔ Next lim60 T60 (fun x => x ∈ K) h := by
  refine ⟨fun hh => ?_, next_mem⟩
  unfold nextS at hh
  rw [foldPair_eq, foldl_insert (c := fun v => memb v K || isT v)] at hh
  rcases hh with hh | ⟨hh, hc⟩
  · simp at hh
  · simp only [Bool.or_eq_false_iff] at hc
    exact ⟨one_of_pairL hr hh, memb_false hc.1, isT_false hc.2⟩

/-! ## 3. Small values

If `v` and `x` are below 3 * 10^8 and `v` does not divide the target `t`, no value comes from `v`
and `x` and also from `t` and `v`. -/

theorem pair_le {a b w : Nat} (a0 : 0 < a) (b0 : 0 < b) (p : Pair a b w) :
    w = a * b ∨ w ≤ a + b := by
  rcases pair_cases p with e | e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
  · right; omega
  · left; exact e
  · right; omega
  · right; omega
  · have := Nat.le_mul_of_pos_right w b0; right; omega
  · have := Nat.le_mul_of_pos_right w a0; right; omega

theorem small_no {v x w t : Nat} (v0 : 0 < v) (x0 : 0 < x) (hv : v < 300000000)
    (hx : x < 300000000) (ht : T60 t) (hd : t % v ≠ 0) (p : Pair v x w) : ¬ Pair t v w := by
  have tb := T_big ht
  have key : ∀ k, t = k * v → False := fun k e => hd (by rw [e]; exact Nat.mul_mod_left k v)
  have tv : t ≤ t * v := Nat.le_mul_of_pos_right t v0
  intro q
  rcases pair_cases q with e | e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
  · rcases pair_le v0 x0 p with e' | e'
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      refine key y ?_
      rw [Nat.mul_add, Nat.mul_one] at e'
      rw [Nat.mul_comm]; omega
    · omega
  · rcases pair_le v0 x0 p with e' | e'
    · have : v * t = v * x := by rw [← e', e, Nat.mul_comm]
      have := Nat.eq_of_mul_eq_mul_left v0 this
      omega
    · omega
  · rcases pair_le v0 x0 p with e' | e'
    · refine key (x + 1) ?_
      rw [e, e', Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    · omega
  · omega
  · exact key w e
  · have w0 : 0 < w := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at e; omega)
    have := Nat.le_mul_of_pos_left t w0
    omega

/-! ## 4. Folds -/

theorem fold_inv {σ α : Type} {f : σ → α → σ} {I : σ → Prop} (hi : ∀ s x, I s → I (f s x)) :
    ∀ (l : List α) (s : σ), I s → I (l.foldl f s)
  | [], _, h => h
  | x :: xs, s, h => by rw [List.foldl_cons]; exact fold_inv hi xs _ (hi s x h)

theorem fold_hit {σ α : Type} {f : σ → α → σ} {I p : σ → Prop} {x0 : α}
    (hi : ∀ s x, I s → I (f s x)) (hk : ∀ s x, I s → p s → p (f s x))
    (hh : ∀ s, I s → p (f s x0)) : ∀ (l : List α) (s : σ), I s → x0 ∈ l → p (l.foldl f s)
  | x :: xs, s, h, hx => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with e | hx
    · rw [← e]
      exact (fold_inv (I := fun s => I s ∧ p s) (fun s x h => ⟨hi s x h.1, hk s x h.1 h.2⟩) xs _
        ⟨hi s x0 h, hh s h⟩).2
    · exact fold_hit hi hk hh xs _ (hi s x h) hx

end Search18
