/-
The search of `Search18.lean` skips nothing.

Main results:
* `loud_quiet`: if the quick test says nothing, the set stays quiet with this helper;
* `four_sound`, `walk_sound`: if the program says "no" for a set, that set cannot be finished with
  the helpers that are left, taken in the fixed order of `Order.lean`;
* `run_sound`: if every part says "no", then the start values 3 and 5 cannot be finished with
  `j + k + 4` helpers;
* `bound_from_runs`: then every program of the real 6-register puzzle is that long.
No theorem here runs the big search; the answers of its parts are the hypotheses.
-/
import Order
import Tools18

namespace Search18
open DoubleLilyPad Std Search17

/-! ## 1. The fast loops over one instruction -/

theorem mulS_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a * b < 2 ^ 64) :
    mulS a b = a * b := by
  unfold mulS
  rw [UInt64.toNat_mul]
  simp only [Nat.toUInt64, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h]

theorem anyResT_false {v t : Nat} {p : Nat → Bool} {d : Unit → Bool}
    (h : anyResT v t (lim / t) p d = false) (t0 : 0 < t) :
    anyRes v t p = false ∧ (v < t → t % v = 0 → d () = false) := by
  have hm : v ≤ lim / t → mulS v t = v * t := by
    intro hv
    have h1 : v * t ≤ lim := (Nat.le_div_iff_mul_le t0).1 hv
    have h2 : v ≤ v * t := Nat.le_mul_of_pos_right v t0
    have h3 : lim = 1000000000000000000 := rfl
    by_cases v0 : v = 0
    · rw [v0]; unfold mulS; rw [UInt64.toNat_mul]; simp
    · have h4 : t ≤ v * t := Nat.le_mul_of_pos_left t (Nat.pos_of_ne_zero v0)
      exact mulS_eq (by omega) (by omega) (by omega)
  have e : anyResT v t (lim / t) p d =
      (anyRes v t p || (decide (v < t) && (decide (t % v = 0) && d ()))) := by
    unfold anyResT anyRes
    by_cases c2 : v ≤ lim / t
    · rw [hm c2]
      by_cases c3 : v < t
      · by_cases c5 : t % v = 0
        · simp [c2, c3, c5, Bool.or_assoc]
        · simp [c2, c3, c5]
      · simp [c2, c3]
    · by_cases c3 : v < t
      · by_cases c5 : t % v = 0
        · simp [c2, c3, c5, Bool.or_assoc]
        · simp [c2, c3, c5]
      · simp [c2, c3]
  rw [e, Bool.or_eq_false_iff] at h
  refine ⟨h.1, fun h1 h2 => ?_⟩
  simpa [h1, h2] using h.2

theorem anyUp_false {lo v x w : Nat} {p : Nat → Bool} (h : anyUp lo v x p = false)
    (hl : lo ≤ loMax) (v0 : 0 < v) (x0 : 0 < x) (hw : w ≤ lim) (q : Pair v x w) (hlw : lo ≤ w) :
    p w = false := by
  unfold anyUp at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2⟩ := hc
    simp only [Bool.or_eq_false_iff] at h
    obtain ⟨g1, g2⟩ := h
    have hx : loMax = 1000000002 := rfl
    rcases pair_cases q with e | e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · rw [← e, Nat.ble_eq_true_of_le hlw] at g1; simpa using g1
    · have hb : v * x ≤ 1000000002 * 1000000002 := Nat.mul_le_mul (by omega) (by omega)
      have hm : mulS v x = v * x := mulS_eq (by omega) (by omega) (by omega)
      rw [hm, ← e, Nat.ble_eq_true_of_le hlw, Nat.ble_eq_true_of_le hw] at g2; simpa using g2
    · omega
    · omega
    · have := Nat.le_mul_of_pos_right w x0; omega
    · have := Nat.le_mul_of_pos_right w v0; omega
  · have h1 := anyRes_false h v0 x0 hw q
    rw [Nat.ble_eq_true_of_le hlw] at h1; simpa using h1

/-- `v` and `x` give no value that `v` and a target give, too. -/
theorem eAny_no {v x w t : Nat} (v0 : 0 < v) (x0 : 0 < x) (h : anyRes v x (eAny v) = false)
    (p : Pair v x w) (hw : w ≤ lim) (ht : T60 t) : ¬ Pair t v w := by
  intro q
  have w0 := pair_pos v0 x0 p
  have h1 := anyRes_false h v0 x0 hw p
  unfold eAny at h1
  have h2 := anyRes_false h1 w0 v0 (T_le ht) (pair_comm (pair_back (T_pos ht) v0 w0 q))
  rw [isT_iff.2 ht] at h2; cases h2

theorem pick {A : Nat → List Nat} {g j z : Nat} (hg : g < 3) (hj : j < 3) (h : j ≠ g)
    (hm : z ∈ A j) :
    z ∈ if g = 0 then A 1 ++ A 2 else if g = 1 then A 0 ++ A 2 else A 0 ++ A 1 := by
  have h1 : g = 0 ∨ g = 1 ∨ g = 2 := by omega
  have h2 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h1 with e | e | e <;> rcases h2 with e' | e' | e' <;> subst e <;> subst e' <;>
    simp_all

/-- The fixed list `hbL` is complete. -/
theorem mem_hbL {t z v j : Nat} (ht : T60 t) (hj : j ≠ grp t) (hs : S j z) (zl : z ≤ lim)
    (v0 : 0 < v) (vl : v ≤ lim) (z0 : 0 < z) (p : Pair t v z) : v ∈ hbL := by
  have hm := mem_sl zl hs
  have hv : v ∈ resL t z := mem_resL (T_pos ht) z0 vl
    (pair_inv z0 v0 (T_pos ht) (pair_comm (pair_back (T_pos ht) v0 z0 p)))
  unfold hbL
  rw [List.mem_flatMap]
  refine ⟨t, mem_Ts.1 ht, ?_⟩
  rw [List.mem_flatMap]
  exact ⟨z, pick (grp_lt t) (S_lt hs) hj hm, hv⟩

/-! ## 2. What the fields of `Ctx` mean -/

/-- `c` describes the quiet set `c.K`. -/
structure Good (c : Ctx) : Prop where
  quiet : Quiet (fun x => x ∈ c.K)
  h0 : 0 < c.h
  size : c.F.size = 8192
  next : ∀ v, Next lim60 T60 (fun x => x ∈ c.K) v → (v ∈ c.nx ∨ v ∈ c.new) ∧ Is c.F 4 v
  dtab : ∀ i z, z ≤ lim → D (fun x => x ∈ c.K) i z →
    (c.dm[z]? = some i ∨ ∃ t, T60 t ∧ grp t = i ∧ Pair t c.h z) ∧ Is c.F (gm i) z ∧ c.lo ≤ z
  fix : ∀ z, z ∈ fixL → Is c.F 4 z ∧ c.lo ≤ z
  lo : c.lo ≤ loMax
  big : c.big = false → ∀ x, x ∈ c.K → x < small

/-- For a set with four helpers left everything is in the tables. -/
structure Full (c : Ctx) : Prop where
  good : Good c
  rng : Rng (fun x => x ∈ c.K)
  nx : c.nx = nextS c.K
  new : c.new = []
  tab : ∀ i z, z ≤ lim → D (fun x => x ∈ c.K) i z → c.dm[z]? = some i
  max : 2 ≤ maxL c.K

theorem hitT_false {c : Ctx} {z i : Nat} (h0 : 0 < c.h) (h : hitT c z i = false) :
    ¬ (z ∈ c.nx ∨ z ∈ c.new) ∧
      ∀ j, j ≠ i → ¬ (c.dm[z]? = some j ∨ ∃ t, T60 t ∧ grp t = j ∧ Pair t c.h z) := by
  unfold hitT at h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact contains_false h1 h
    · exact memb_false h2 h
  · rintro j hj (h | ⟨t, ht, hg, p⟩)
    · unfold other at h3
      rw [h] at h3
      exact hj (by simpa using h3)
    · have z0 := pair_pos (T_pos ht) h0 p
      unfold eOther at h4
      have h5 := anyRes_false h4 z0 h0 (T_le ht) (pair_comm (pair_back (T_pos ht) h0 z0 p))
      rw [isT_iff.2 ht, hg] at h5
      exact hj (by simpa using h5)

theorem hitK_false {c : Ctx} {w : Nat} (h0 : 0 < c.h) (h : hitK c w = false) :
    (∀ i, ¬ (c.dm[w]? = some i ∨ ∃ t, T60 t ∧ grp t = i ∧ Pair t c.h w)) ∧ ¬ w ∈ fixL := by
  unfold hitK at h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, not_mem_ofList h2⟩
  rintro i (h | ⟨t, ht, _, p⟩)
  · rw [HashMap.contains_eq_isSome_getElem?, h] at h1; cases h1
  · have w0 := pair_pos (T_pos ht) h0 p
    unfold eAny at h3
    have h5 := anyRes_false h3 w0 h0 (T_le ht) (pair_comm (pair_back (T_pos ht) h0 w0 p))
    rw [isT_iff.2 ht] at h5; cases h5

/-! ## 3. The quick test -/

/-- **If the quick test says nothing, the set stays quiet with `v`.** -/
theorem loud_quiet {c : Ctx} (g : Good c) {v : Nat}
    (hv : Next lim60 T60 (fun x => x ∈ c.K) v) (h : loud c v = false) :
    Quiet (add1 (fun x => x ∈ c.K) v) := by
  obtain ⟨v0, vl⟩ := next_rng hv
  unfold loud at h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨hb, hT, hK, hE⟩ := h
  have hb' : ¬ v ∈ hbL := by
    intro hm
    have h1 : hbMin ≤ v := minL_mem hm
    rw [Nat.ble_eq_true_of_le h1, Bool.true_and] at hb
    exact not_mem_ofList hb hm
  have hT' : ∀ t, T60 t → anyRes v t (fun z =>
      !(c.F.get! (slot z) == 0 || c.F.get! (slot z) == gm (grp t)) && hitT c z (grp t)) = false ∧
        (v < t → t % v = 0 → loudD c.K v = false) := by
    intro t ht
    have h1 := List.any_eq_false.1 hT ⟨t, lim / t, gm (grp t)⟩
      (List.mem_map.2 ⟨t, mem_Ts.1 ht, rfl⟩)
    exact anyResT_false (Bool.eq_false_iff.2 h1) (T_pos ht)
  have inK : ∀ {x : Nat}, (x ∈ c.K ∨ x = v) → x ∈ v :: c.K ∧ 0 < x := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨List.mem_cons_of_mem _ hx, g.quiet.pos x hx⟩
    · rw [hx]; exact ⟨List.mem_cons_self, v0⟩
  -- no value comes from `v` and a value of the set and also from `v` and a target
  have noE : ∀ x w, (x ∈ c.K ∨ x = v) → Pair v x w → w ≤ lim → ∀ t, T60 t → ¬ Pair t v w := by
    intro x w hx p hw t ht
    obtain ⟨hx', x0⟩ := inK hx
    by_cases hd : ∃ s, T60 s ∧ v < s ∧ s % v = 0
    · obtain ⟨s, hs, h1, h2⟩ := hd
      have h3 := (hT' s hs).2 h1 h2
      unfold loudD at h3
      have h4 := List.any_eq_false.1 h3 x hx'
      exact eAny_no v0 x0 (by simpa using h4) p hw ht
    · have hsm : small = 300000000 := rfl
      by_cases hs : v < small ∧ x < small
      · rw [hsm] at hs
        have tb := T_big ht
        exact small_no v0 x0 hs.1 hs.2 ht (fun e => hd ⟨t, ht, by omega, e⟩) p
      · unfold loudE at hE
        have b1 : (!Nat.blt v small || c.big) = true := by
          by_cases h1 : v < small
          · have h2 : ¬ x < small := fun h => hs ⟨h1, h⟩
            have h3 : c.big = true := by
              cases e : c.big with
              | true => rfl
              | false =>
                rcases hx with hx | hx
                · exact absurd (g.big e x hx) h2
                · rw [hx] at h2; exact absurd h1 h2
            rw [h3, Bool.or_true]
          · have : Nat.blt v small = false := by
              cases e : Nat.blt v small with
              | false => rfl
              | true => exact absurd (by simpa [Nat.blt_eq] using e) h1
            rw [this]; rfl
        have b2 : (!Nat.blt v small || !Nat.blt x small) = true := by
          rw [← Bool.not_and, Bool.not_eq_true']
          cases e : (Nat.blt v small && Nat.blt x small) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true, Nat.blt_eq] at e
            exact absurd e hs
        simp only [b1, Bool.true_and] at hE
        have h4 := List.any_eq_false.1 hE x hx'
        rw [b2, Bool.true_and] at h4
        exact eAny_no v0 x0 (by simpa using h4) p hw ht
  refine quiet_add g.quiet hv ?_ ?_
  · intro x w hx p hw
    obtain ⟨hx', x0⟩ := inK hx
    have w0 := pair_pos v0 x0 p
    -- either `w` is below everything, or it was looked up
    have look : c.lo ≤ w → (c.F.get! (slot w) != 0 && hitK c w) = false := by
      intro hlw
      unfold loudK at hK
      have h1 := List.any_eq_false.1 hK x hx'
      exact anyUp_false (p := fun w => c.F.get! (slot w) != 0 && hitK c w)
        (by simpa using h1) g.lo v0 x0 hw p hlw
    have marked : ∀ a, a ≠ 0 → Is c.F a w → c.lo ≤ w → hitK c w = false := by
      intro a a0 ha hlw
      have h1 := look hlw
      have h2 : (c.F.get! (slot w) != 0) = true := by
        rcases ha with ha | ha
        · rw [ha]; simpa using a0
        · rw [ha]; decide
      rwa [h2, Bool.true_and] at h1
    have nD : ∀ i, ¬ D (fun x => x ∈ c.K) i w := by
      intro i hd
      obtain ⟨h1, h2, h3⟩ := g.dtab i w hw hd
      exact (hitK_false g.h0 (marked _ (gm_ne i).1 h2 h3)).1 i h1
    have nfix : ¬ w ∈ fixL := by
      intro hm
      obtain ⟨h1, h2⟩ := g.fix w hm
      exact (hitK_false g.h0 (marked _ (by decide) h1 h2)).2 hm
    obtain ⟨f1, f2, f3⟩ := fix_false w0 hw nfix
    exact ⟨fun i => ⟨nD i, f1 i⟩, f2, f3, noE x w hx p hw⟩
  · intro t z ht p hz
    have z0 := pair_pos (T_pos ht) v0 p
    have h1 := anyRes_false (hT' t ht).1 v0 (T_pos ht) hz (pair_comm p)
    have marked : ∀ a, a ≠ 0 → a ≠ gm (grp t) → Is c.F a z → hitT c z (grp t) = false := by
      intro a a0 a1 ha
      have h2 : (!(c.F.get! (slot z) == 0 || c.F.get! (slot z) == gm (grp t))) = true := by
        have g4 := (gm_ne (grp t)).2
        rcases ha with ha | ha
        · rw [ha]; simp [a0, a1]
        · rw [ha]; simp [Ne.symm g4]
      rwa [h2, Bool.true_and] at h1
    refine ⟨fun hn => ?_, fun j hj => ⟨fun hd => ?_, fun hs => ?_⟩⟩
    · obtain ⟨h2, h3⟩ := g.next z hn
      exact (hitT_false g.h0 (marked 4 (by decide) (Ne.symm (gm_ne _).2) h3)).1 h2
    · obtain ⟨h2, h3, _⟩ := g.dtab j z hz hd
      refine (hitT_false g.h0 (marked _ (gm_ne j).1 (fun e => hj ?_) h3)).2 j hj h2
      exact gm_inj (D_lt hd) (grp_lt t) e
    · exact hb' (mem_hbL ht hj hs hz v0 vl z0 p)

/-! ## 4. From one set to the next -/

theorem fixMin_le : fixMin ≤ loMax := by decide +kernel

/-- `step` keeps the meaning of the fields. -/
theorem step_good {c : Ctx} (f : Full c) {h : Nat}
    (hh : Next lim60 T60 (fun x => x ∈ c.K) h) (hl : loud c h = false) : Good (step c h) := by
  have g := f.good
  have hr := next_rng hh
  have q : Quiet (fun x => x ∈ h :: c.K) := by rw [cons_eq]; exact loud_quiet g hh hl
  obtain ⟨m1, m2, m3⟩ := markT_spec (h := h) g.size
  obtain ⟨l1, l2⟩ := low_spec h c.lo
  have posx : ∀ {x : Nat}, (x ∈ c.K ∨ x = h) → 0 < x := by
    intro x hx
    rcases hx with hx | hx
    · exact g.quiet.pos x hx
    · rw [hx]; exact hr.1
  refine {
    quiet := q, h0 := hr.1, size := marks_size _ m1, next := ?_, dtab := ?_, fix := ?_,
    lo := Nat.le_trans l1 g.lo, big := ?_ }
  · intro v hv
    show (v ∈ c.nx ∨ v ∈ fresh c.K c.nx h) ∧
      Is ((fresh c.K c.nx h).foldl (mark 4) (Ts.foldl (markT h) c.F)) 4 v
    have hv : Next lim60 T60 (fun x => x ∈ h :: c.K) v := hv
    by_cases hn : v ∈ c.nx
    · have hn' := hn
      rw [f.nx, next_iff f.rng] at hn'
      exact ⟨Or.inl hn, marks_keep _ (by decide) m1 (m2 _ _ (by decide) (g.next v hn').2)⟩
    · have hm : v ∈ fresh c.K c.nx h := by
        have ho := hv.1
        rw [cons_eq] at ho
        rcases one_add1 ho with ho | ⟨x, hx, p⟩
        · have hk : Next lim60 T60 (fun x => x ∈ c.K) v :=
            ⟨ho, fun hk => hv.2.1 (List.mem_cons_of_mem _ hk), hv.2.2⟩
          rcases (g.next v hk).1 with h1 | h1
          · exact absurd h1 hn
          · rw [f.new] at h1; cases h1
        · have hx' : x ∈ h :: c.K := by
            rcases hx with hx | hx
            · exact List.mem_cons_of_mem _ hx
            · rw [hx]; exact List.mem_cons_self
          exact fresh_mem hx' (mem_resL hr.1 (posx hx) (next_rng hv).2 p) hn hv.2.2 hv.2.1
      exact ⟨Or.inr hm, marks_self _ (by decide) m1 hm⟩
  · intro i z hz hd
    show (c.dm[z]? = some i ∨ ∃ t, T60 t ∧ grp t = i ∧ Pair t h z) ∧
      Is ((fresh c.K c.nx h).foldl (mark 4) (Ts.foldl (markT h) c.F)) (gm i) z ∧ low h c.lo ≤ z
    have hd : D (add1 (fun x => x ∈ c.K) h) i z := by rw [← cons_eq]; exact hd
    rcases D_split hd with hd | ⟨t, ht, hg, p⟩
    · obtain ⟨_, h2, h3⟩ := g.dtab i z hz hd
      exact ⟨Or.inl (f.tab i z hz hd), marks_keep _ (gm_ne i).1 m1 (m2 _ _ (gm_ne i).1 h2),
        Nat.le_trans l1 h3⟩
    · have hm := mem_resL (T_pos ht) hr.1 hz p
      have h2 := m3 t (mem_Ts.1 ht) z hm
      rw [hg] at h2
      exact ⟨Or.inr ⟨t, ht, hg, p⟩, marks_keep _ (gm_ne i).1 m1 h2, l2 t (mem_Ts.1 ht) z hm⟩
  · intro z hz
    obtain ⟨h1, h2⟩ := g.fix z hz
    exact ⟨marks_keep _ (by decide) m1 (m2 _ _ (by decide) h1), Nat.le_trans l1 h2⟩
  · intro hb x hx
    have hb : (c.big || !Nat.blt h small) = false := hb
    rw [Bool.or_eq_false_iff] at hb
    rcases List.mem_cons.1 hx with e | hx
    · rw [e]; simpa [Nat.blt_eq] using hb.2
    · exact g.big hb.1 x hx

/-- What `start` returns describes the set. -/
theorem start_full {P : Key} (hr : Rng (fun x => x ∈ P)) {c : Ctx}
    (h : start P (nextS P) = some c) : Full c ∧ c.K = P := by
  unfold start at h
  split at h
  · rename_i hp
    obtain ⟨hm2, hpos, hno, hf⟩ := pre_spec hp
    simp only at h
    split at h
    · cases h
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      obtain ⟨hc1, hc2⟩ := hc
      have tab := table_spec hpos hc1
      have hcont : ∀ i z, z ≤ lim → D (fun x => x ∈ P) i z →
          (buildD (dl P 0) (dl P 1) (dl P 2)).1.contains z = true := by
        intro i z hz hd
        rw [HashMap.contains_eq_isSome_getElem?, (tab i z hz hd).1]; rfl
      have k1 : ∀ v, Next lim60 T60 (fun x => x ∈ P) v →
          (∀ i, ¬ D (fun x => x ∈ P) i v ∧ ¬ S i v) ∧ ¬ PP v ∧ ¬ HS v := by
        intro v hv
        have vl := (next_rng hv).2
        have h1 := any_false hc2 (next_mem hv)
        rw [Bool.or_eq_false_iff] at h1
        obtain ⟨f1, f2, f3⟩ := fix_false hv.1.1 vl (not_mem_ofList h1.2)
        refine ⟨fun i => ⟨fun hd => ?_, f1 i⟩, f2, f3⟩
        have := hcont i v vl hd
        rw [h1.1] at this; cases this
      have k2 : ∀ z i j, z ≤ lim → i ≠ j → D (fun x => x ∈ P) i z →
          ¬ D (fun x => x ∈ P) j z ∧ ¬ S j z := by
        intro z i j hz hij hd
        obtain ⟨e1, e2⟩ := tab i z hz hd
        refine ⟨fun hd' => ?_, soHas_false e2 (D_lt hd) hz (Ne.symm hij)⟩
        have := (tab j z hz hd').1
        rw [e1] at this
        exact hij (Option.some.inj this)
      have h := Option.some.inj h
      -- the marks, one list after the other
      have s0 := marks_size (a := 1) (dl P 0) F1_size
      have s1 := marks_size (a := 2) (dl P 1) s0
      have s2 := marks_size (a := 3) (dl P 2) s1
      have l0 : minL (dl P 0) (minL (dl P 1) (minL (dl P 2) fixMin)) ≤
        minL (dl P 1) (minL (dl P 2) fixMin) := minL_le
      have l1 : minL (dl P 1) (minL (dl P 2) fixMin) ≤ minL (dl P 2) fixMin := minL_le
      have l2 : minL (dl P 2) fixMin ≤ fixMin := minL_le
      have hh0 : 0 < P.headD 3 := by
        cases P with
        | nil => decide
        | cons x xs => exact hpos x List.mem_cons_self
      subst h
      refine ⟨{
        good := {
          quiet := ⟨hpos, ⟨_, (isMax_maxL hm2).1⟩, hno, hf, k1, k2⟩
          h0 := hh0, size := ?_, next := ?_, dtab := ?_, fix := ?_
          lo := Nat.le_trans l0 (Nat.le_trans l1 (Nat.le_trans l2 fixMin_le)), big := ?_ }
        rng := hr, nx := rfl, new := rfl, tab := fun i z hz hd => (tab i z hz hd).1
        max := hm2 }, rfl⟩
      · show ((nextS P).fold (mark 4) _).size = 8192
        rw [HashSet.fold_eq_foldl_toList]; exact marks_size _ s2
      · intro v hv
        refine ⟨Or.inl (next_mem hv), ?_⟩
        show Is ((nextS P).fold (mark 4) _) 4 v
        rw [HashSet.fold_eq_foldl_toList]
        exact marks_self _ (by decide) s2 (HashSet.mem_toList.2 (next_mem hv))
      · intro i z hz hd
        refine ⟨Or.inl (tab i z hz hd).1, ?_, ?_⟩
        · show Is ((nextS P).fold (mark 4) _) (gm i) z
          rw [HashSet.fold_eq_foldl_toList]
          refine marks_keep _ (gm_ne i).1 s2 ?_
          have hi := D_lt hd
          have hm := mem_dl hpos hz hd
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with e | e | e <;> rw [e] at hm ⊢
          · exact marks_keep _ (gm_ne 0).1 s1 (marks_keep _ (gm_ne 0).1 s0
              (marks_self (a := gm 0) _ (gm_ne 0).1 F1_size hm))
          · exact marks_keep _ (gm_ne 1).1 s1 (marks_self (a := gm 1) _ (gm_ne 1).1 s0 hm)
          · exact marks_self (a := gm 2) _ (gm_ne 2).1 s1 hm
        · show minL (dl P 0) (minL (dl P 1) (minL (dl P 2) fixMin)) ≤ z
          have hi := D_lt hd
          have hm := mem_dl hpos hz hd
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with e | e | e <;> rw [e] at hm
          · exact minL_mem hm
          · exact Nat.le_trans l0 (minL_mem hm)
          · exact Nat.le_trans l0 (Nat.le_trans l1 (minL_mem hm))
      · intro z hz
        refine ⟨?_, Nat.le_trans l0 (Nat.le_trans l1 (Nat.le_trans l2 (minL_mem hz)))⟩
        show Is ((nextS P).fold (mark 4) _) 4 z
        rw [HashSet.fold_eq_foldl_toList]
        exact marks_keep _ (by decide) s2 (marks_keep _ (by decide) s1 (marks_keep _ (by decide) s0
          (marks_keep _ (by decide) F1_size (F1_fix hz))))
      · intro hb x hx
        have hb : (P.any fun x => !Nat.blt x small) = false := hb
        have := List.any_eq_false.1 hb x hx
        simpa [Nat.blt_eq] using this
  · cases h

/-! ## 5. Three and four helpers left -/

/-- **Three helpers left.** -/
theorem three_sound {c : Ctx} (f : Full c) {A : List Nat} {h : Nat}
    (hh : Next lim60 T60 (fun x => x ∈ c.K) h) (hl : loud c h = false)
    (ht : three c (maxL c.K) A h = false) :
    ¬ ROrd lim60 T60 3 (Close lim60 T60 (add1 (fun x => x ∈ c.K) h))
      (After lim60 T60 (fun x => x ∈ c.K) (fun x => x ∈ A) h) := by
  have gd := step_good f hh hl
  have q := loud_quiet f.good hh hl
  have hcl := quiet_closed f.good.quiet hh
  have hmx := isMax_add1 (h := h) (isMax_maxL f.max)
  have hm2 : 2 ≤ max (maxL c.K) h := by have := f.max; omega
  have hK : (fun x => x ∈ (step c h).K) = add1 (fun x => x ∈ c.K) h := cons_eq c.K h
  have hrg : Rng (fun x => x ∈ (step c h).K) := rng_cons f.rng (next_rng hh)
  rw [hcl]
  intro hr
  unfold three at ht
  simp only at ht
  split at ht
  · rename_i hlt
    rw [Nat.blt_eq] at hlt
    exact (thresholds_60 q.noT hmx hm2).2.2.1 hlt (reach_of_ord hr)
  · rw [Bool.or_eq_false_iff] at ht
    obtain ⟨t1, t2⟩ := ht
    rcases hr with hr | ⟨v, ha, hv, hr⟩
    · exact quiet_has q hr
    · -- `v` was tried
      have tried : (!(Nat.blt (max (maxL c.K) h) 813 && Nat.blt v 813) &&
          (loud (step c h) v && twoF (v :: (step c h).K))) = false := by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 := List.any_eq_false.1 t1 v h1
          have h4 : Nat.blt h v = true := by rw [Nat.blt_eq]; exact h2
          rw [h4, Bool.true_and] at h3
          exact Bool.eq_false_iff.2 h3
        · have h3 := (gd.next v (by rw [hK]; exact hv)).1
          rcases h3 with h3 | h3
          · refine absurd ?_ h2
            have h3 : v ∈ c.nx := h3
            rwa [f.nx, next_iff f.rng] at h3
          · exact Bool.eq_false_iff.2 (List.any_eq_false.1 t2 v h3)
      have hr := reach_of_ord hr
      rw [quiet_closed q hv] at hr
      have hv' : Next lim60 T60 (fun x => x ∈ (step c h).K) v := by rw [hK]; exact hv
      rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff] at tried
      rcases tried with h1 | h1 | h1
      · -- S1
        simp only [Bool.not_eq_false', Bool.and_eq_true, Nat.blt_eq] at h1
        refine (thresholds_60 ?_ (isMax_add1 (h := v) hmx) (by omega)).2.1 (by omega) hr
        intro t ht hx
        rcases hx with hx | hx
        · exact q.noT t ht hx
        · rw [hx] at ht; exact hv.2.2 ht
      · have h2 := quiet_no (loud_quiet gd hv' h1)
        rw [hK] at h2
        exact h2 hr
      · have h2 := twoF_sound (rng_cons hrg (next_rng hv)) h1
        rw [cons_eq, hK] at h2
        exact h2 hr

/-- The slow way with three helpers left. -/
theorem slow3F_sound {P : Key} (hr : Rng (fun x => x ∈ P)) {A : List Nat} {h : Nat}
    (hh : Next lim60 T60 (fun x => x ∈ P) h) (ht : slow3F P (nextS P) A h = false) :
    ¬ ROrd lim60 T60 3 (Close lim60 T60 (add1 (fun x => x ∈ P) h))
      (After lim60 T60 (fun x => x ∈ P) (fun x => x ∈ A) h) := by
  have hrg := rng_childF hr (next_rng hh)
  have e := childF_eq hr (next_rng hh)
  rw [← e]
  intro hc
  unfold slow3F at ht
  simp only [Bool.and_eq_false_iff, Bool.not_eq_false', Bool.or_eq_false_iff] at ht
  rcases ht with ht | ⟨t1, t2⟩
  · exact drop_sound ht (reach_of_ord hc)
  · rcases hc with hc | ⟨v, ha, hv, hc⟩
    · exact hasAll_false t1 hc
    · have hm : v ∈ allow (nextS P) (nextS (childF P h)) A h := by
        refine allow_mem ?_
        rcases ha with ha | ⟨h1, h2⟩
        · exact Or.inl ha
        · exact Or.inr ⟨next_mem hv, fun h3 => h2 ((next_iff hr).1 h3)⟩
      have h3 := twoF_sound (rng_childF hrg (next_rng hv))
        (Bool.eq_false_iff.2 (List.any_eq_false.1 t2 v hm))
      rw [childF_eq hrg (next_rng hv)] at h3
      exact h3 (reach_of_ord hc)

/-- **Four helpers left.** -/
theorem four_sound {P : Key} (hr : Rng (fun x => x ∈ P)) {A : List Nat}
    (h : four P (nextS P) A = false) :
    ¬ ROrd lim60 T60 4 (fun x => x ∈ P) (fun x => x ∈ A) := by
  unfold four at h
  split at h
  · rw [Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := h
    rintro (hc | ⟨v, ha, hv, hc⟩)
    · exact hasAll_false h1 hc
    · exact slow3F_sound hr hv (Bool.eq_false_iff.2 (List.any_eq_false.1 h2 v ha)) hc
  · rename_i c hc
    obtain ⟨f, e⟩ := start_full hr hc
    simp only at h
    rintro (hc | ⟨v, ha, hv, hc⟩)
    · have q := f.good.quiet
      rw [e] at q
      exact quiet_has q hc
    · have h1 := Bool.eq_false_iff.2 (List.any_eq_false.1 h v ha)
      split at h1
      · exact slow3F_sound hr hv h1 hc
      · rename_i hl
        rw [← e] at h1 hv hc
        exact three_sound f hv (Bool.eq_false_iff.2 hl) h1 hc

/-! ## 6. The levels -/

theorem rng_child {K : Key} (hr : Rng (fun x => x ∈ K)) {h : Nat} (hh : 0 < h ∧ h ≤ lim) :
    Rng (fun x => x ∈ child K h) := by
  rw [child_eq]; exact rng_close hr hh

/-- What may come after `h` is in the list of the program. -/
theorem after_allow {r : Nat} {K : Key} (hr : Rng (fun x => x ∈ K)) {A : List Nat} {h : Nat}
    (hc : ROrd lim60 T60 r (Close lim60 T60 (add1 (fun x => x ∈ K) h))
      (After lim60 T60 (fun x => x ∈ K) (fun x => x ∈ A) h)) :
    ROrd lim60 T60 r (fun x => x ∈ child K h)
      (fun x => x ∈ allow (nextS K) (nextS (child K h)) A h) := by
  rw [← child_eq] at hc
  refine ord_mono ?_ hc
  intro x hx hx'
  refine allow_mem ?_
  rcases hx with hx | ⟨_, h2⟩
  · exact Or.inl hx
  · exact Or.inr ⟨next_mem hx', fun h3 => h2 ((next_iff hr).1 h3)⟩

theorem walk_sound : ∀ (k : Nat) {K : Key} {A : List Nat}, Rng (fun x => x ∈ K) →
    walk k K (nextS K) A = false →
      ¬ ROrd lim60 T60 (k + 4) (fun x => x ∈ K) (fun x => x ∈ A)
  | 0, _, _, hr, h => by rw [Nat.zero_add]; exact four_sound hr h
  | k + 1, K, A, hr, h => by
    unfold walk at h
    rw [Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := h
    have e : k + 1 + 4 = k + 4 + 1 := by omega
    rw [e]
    rintro (hc | ⟨v, ha, hv, hc⟩)
    · exact hasAll_false h1 hc
    · exact walk_sound k (rng_child hr (next_rng hv))
        (Bool.eq_false_iff.2 (List.any_eq_false.1 h2 v ha)) (after_allow hr hc)

theorem walkPart_sound {n k : Nat} (hn : 0 < n) : ∀ (j : Nat) {K : Key} {A : List Nat},
    Rng (fun x => x ∈ K) → (∀ i, i < n → walkPart n i k j K (nextS K) A = false) →
      ¬ ROrd lim60 T60 (j + k + 4) (fun x => x ∈ K) (fun x => x ∈ A)
  | 0, _, _, hr, h => by rw [Nat.zero_add]; exact walk_sound k hr (h 0 hn)
  | j + 1, K, A, hr, h => by
    have e : j + 1 + k + 4 = j + k + 4 + 1 := by omega
    rw [e]
    rintro (hc | ⟨v, ha, hv, hc⟩)
    · have h1 := h 0 hn
      unfold walkPart at h1
      rw [Bool.or_eq_false_iff] at h1
      exact hasAll_false h1.1 hc
    · have hr' := rng_child hr (next_rng hv)
      have hc' := after_allow hr hc
      -- every part that has to look at this set says "no"
      have h1 : ∀ i, i < n → (j != 0 || cls n (child K v) == i) = true →
          walkPart n i k j (child K v) (nextS (child K v))
            (allow (nextS K) (nextS (child K v)) A v) = false := by
        intro i hi hs
        have h1 := h i hi
        unfold walkPart at h1
        rw [Bool.or_eq_false_iff] at h1
        have h2 := List.any_eq_false.1 h1.2 v ha
        simp only [hs, Bool.true_and] at h2
        exact Bool.eq_false_iff.2 h2
      by_cases hj : j = 0
      · subst hj
        have hi : cls n (child K v) < n := Nat.mod_lt _ hn
        have h2 := h1 _ hi (by simp)
        rw [Nat.zero_add] at hc'
        exact walk_sound k hr' h2 hc'
      · exact walkPart_sound hn j hr' (fun i hi => h1 i hi (by simp [hj])) hc'

theorem start_rng : Rng (fun x => x ∈ [3, 5]) := by
  intro x hx
  have h : x = 3 ∨ x = 5 := by simpa using hx
  have hl : lim = 1000000000000000000 := rfl
  omega

/-- **The search skips nothing.**  If every part says "no", then the start values 3 and 5 cannot be
finished with `j + k + 4` helpers. -/
theorem run_sound {j k n : Nat} (hn : 0 < n) (h : ∀ i, i < n → run j k n i = false) :
    ¬ Reach lim60 T60 (j + k + 4) (fun x => x ∈ [3, 5]) := by
  intro hr
  refine walkPart_sound (A := (nextS [3, 5]).toList) hn j start_rng h
    (ord_mono ?_ (ord_of_reach hr))
  intro x hx _
  exact HashSet.mem_toList.2 (next_mem hx)

/-- **What the parts of the search give.**  If every part says "no", every program of the real
6-register puzzle that makes all seven targets has at least `j + k + 12` instructions. -/
theorem bound_from_runs {j k n : Nat} (hn : 0 < n) (h : ∀ i, i < n → run j k n i = false)
    {R : Regs} {seen : VSet} {m : Nat} (hm : Machine lim60 regs60 R seen m)
    (hall : ∀ t, T60 t → seen t) : j + k + 12 ≤ m := by
  have := bound_from_search (run_sound hn h) hm hall
  omega

end Search18
