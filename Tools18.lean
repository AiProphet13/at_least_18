/-
Tools for the proof about `Search18.lean`: the filter of one byte per slot never forgets a mark, the
lists of the program are complete, and the exact tests for one and two helpers are right when they
say "no" (`twoF_sound`).
-/
import Quiet
import Search18

namespace Search18
open DoubleLilyPad Std Search17

/-! ## 1. The filter -/

theorem slot_lt (z : Nat) : slot z < 8192 := by
  unfold slot
  rw [UInt64.toNat_shiftRight]
  have h := UInt64.toNat_lt (z.toUInt64 * 0x9E3779B97F4A7C15)
  have e : (51 : UInt64).toNat % 64 = 51 := by decide
  rw [e, Nat.shiftRight_eq_div_pow]
  omega

theorem get_set {F : ByteArray} {i j : Nat} {b : UInt8} (hi : i < F.size) :
    (F.set! i b).get! j = if i = j then b else F.get! j := by
  obtain ⟨a⟩ := F
  have hi' : i < a.size := hi
  show (a.set! i b)[j]! = if i = j then b else a[j]!
  rw [Array.set!_eq_setIfInBounds]
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases e : i = j
  · rw [e] at hi' ⊢; simp [hi']
  · simp [e]

theorem size_set (F : ByteArray) (i : Nat) (b : UInt8) : (F.set! i b).size = F.size := by
  obtain ⟨a⟩ := F
  show (a.set! i b).size = a.size
  simp

/-- The slot of `z` has the mark `a` or 4. -/
def Is (F : ByteArray) (a : UInt8) (z : Nat) : Prop := F.get! (slot z) = a ∨ F.get! (slot z) = 4

theorem mark_size {a : UInt8} {F : ByteArray} {z : Nat} : (mark a F z).size = F.size := by
  unfold mark
  simp only
  split
  · exact size_set _ _ _
  · split
    · rfl
    · exact size_set _ _ _

theorem mark_self {a : UInt8} {F : ByteArray} {z : Nat} (hs : F.size = 8192) :
    Is (mark a F z) a z := by
  have hi : slot z < F.size := by rw [hs]; exact slot_lt z
  unfold mark Is
  simp only
  split
  · left; rw [get_set hi, ite_eq_left rfl]
  · split
    · rename_i h; left; simpa using h
    · right; rw [get_set hi, ite_eq_left rfl]

theorem mark_keep {a a' : UInt8} {F : ByteArray} {y z : Nat} (hs : F.size = 8192) (ha : a ≠ 0)
    (h : Is F a z) : Is (mark a' F y) a z := by
  have hi : slot y < F.size := by rw [hs]; exact slot_lt y
  unfold mark
  simp only
  by_cases e : slot y = slot z
  · split
    · rename_i h0
      rw [e] at h0
      have h0 : F.get! (slot z) = 0 := by simpa using h0
      rcases h with h | h
      · exact absurd (h.symm.trans h0) ha
      · rw [h0] at h; exact absurd h (by decide)
    · split
      · exact h
      · right; rw [get_set hi, ite_eq_left e]
  · split
    · unfold Is; rw [get_set hi, ite_eq_right e]; exact h
    · split
      · exact h
      · unfold Is; rw [get_set hi, ite_eq_right e]; exact h

theorem marks_size {a : UInt8} (l : List Nat) {F : ByteArray} (hs : F.size = 8192) :
    (l.foldl (mark a) F).size = 8192 :=
  fold_inv (I := fun F => F.size = 8192) (fun _ _ h => mark_size.trans h) l F hs

theorem marks_keep {a a' : UInt8} {z : Nat} (l : List Nat) {F : ByteArray} (ha : a ≠ 0)
    (hs : F.size = 8192) (h : Is F a z) : Is (l.foldl (mark a') F) a z :=
  (fold_inv (I := fun F => F.size = 8192 ∧ Is F a z)
    (fun _ _ h => ⟨mark_size.trans h.1, mark_keep h.1 ha h.2⟩) l F ⟨hs, h⟩).2

theorem marks_self {a : UInt8} {z : Nat} (l : List Nat) {F : ByteArray} (ha : a ≠ 0)
    (hs : F.size = 8192) (hz : z ∈ l) : Is (l.foldl (mark a) F) a z := by
  refine fold_hit (I := fun F => F.size = 8192) (p := fun F => Is F a z) (x0 := z) ?_ ?_ ?_ l F hs hz
  · intro F y h; exact mark_size.trans h
  · intro F y h h'; exact mark_keep h ha h'
  · intro F h; exact mark_self h

theorem gm_ne (i : Nat) : gm i ≠ 0 ∧ gm i ≠ 4 := by
  unfold gm
  split
  · decide
  · split <;> decide

theorem gm_inj {i j : Nat} (hi : i < 3) (hj : j < 3) (h : gm i = gm j) : i = j := by
  have key : ∀ i < 3, ∀ j < 3, gm i = gm j → i = j := by decide
  exact key i hi j hj h

theorem F0_size : F0.size = 8192 := by
  show (Array.replicate 8192 (0 : UInt8)).size = 8192
  exact Array.size_replicate

theorem F1_size : F1.size = 8192 := marks_size fixL F0_size
theorem F1_fix {z : Nat} (h : z ∈ fixL) : Is F1 4 z := marks_self fixL (by decide) F0_size h

/-- What `h` and the target `t` give, marked with the group of `t`. -/
def markT (h : Nat) (F : ByteArray) (t : Nat) : ByteArray := foldRes t h (mark (gm (grp t))) F

theorem markT_eq (h : Nat) (F : ByteArray) (t : Nat) :
    markT h F t = (resL t h).foldl (mark (gm (grp t))) F := foldRes_eq _ _ _ _

theorem markT_spec {h : Nat} {F : ByteArray} (hs : F.size = 8192) :
    (Ts.foldl (markT h) F).size = 8192 ∧
    (∀ a z, a ≠ 0 → Is F a z → Is (Ts.foldl (markT h) F) a z) ∧
    ∀ t, t ∈ Ts → ∀ z, z ∈ resL t h → Is (Ts.foldl (markT h) F) (gm (grp t)) z := by
  have size : ∀ (F : ByteArray) (t : Nat), F.size = 8192 → (markT h F t).size = 8192 := by
    intro F t hs; rw [markT_eq]; exact marks_size _ hs
  have keep : ∀ (a : UInt8) (z : Nat), a ≠ 0 → ∀ (F : ByteArray) (t : Nat), F.size = 8192 →
      Is F a z → Is (markT h F t) a z := by
    intro a z ha F t hs hz; rw [markT_eq]; exact marks_keep _ ha hs hz
  refine ⟨fold_inv (I := fun F => F.size = 8192) size Ts F hs, ?_, ?_⟩
  · intro a z ha hz
    exact (fold_inv (I := fun F => F.size = 8192 ∧ Is F a z)
      (fun F t h => ⟨size F t h.1, keep a z ha F t h.1 h.2⟩) Ts F ⟨hs, hz⟩).2
  · intro t ht z hz
    refine fold_hit (I := fun F => F.size = 8192) (p := fun F => Is F (gm (grp t)) z) size
      (keep _ z (gm_ne _).1) ?_ Ts F hs ht
    intro F hs
    rw [markT_eq]; exact marks_self _ (gm_ne _).1 hs hz

/-! ## 2. The lists -/

theorem foldMin_spec : ∀ (l : List Nat) (m : Nat),
    l.foldl (fun m z => if z < m then z else m) m ≤ m ∧
      ∀ z, z ∈ l → l.foldl (fun m z => if z < m then z else m) m ≤ z
  | [], m => by simp
  | y :: ys, m => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldMin_spec ys (if y < m then y else m)
    have h3 : (if y < m then y else m) ≤ m ∧ (if y < m then y else m) ≤ y := by split <;> omega
    refine ⟨Nat.le_trans h1 h3.1, ?_⟩
    intro z hz
    rcases List.mem_cons.1 hz with e | hz
    · rw [e]; exact Nat.le_trans h1 h3.2
    · exact h2 z hz

theorem low_spec (h lo : Nat) :
    low h lo ≤ lo ∧ ∀ t, t ∈ Ts → ∀ z, z ∈ resL t h → low h lo ≤ z := by
  have key : ∀ (L : List Nat) (m : Nat),
      L.foldl (fun m t => foldRes t h (fun m z => if z < m then z else m) m) m ≤ m ∧
      ∀ t, t ∈ L → ∀ z, z ∈ resL t h →
        L.foldl (fun m t => foldRes t h (fun m z => if z < m then z else m) m) m ≤ z := by
    intro L
    induction L with
    | nil => intro m; simp
    | cons t ts ih =>
      intro m
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (foldRes t h (fun m z => if z < m then z else m) m)
      have h3 := foldMin_spec (resL t h) m
      rw [← foldRes_eq] at h3
      refine ⟨Nat.le_trans h1 h3.1, ?_⟩
      intro s hs z hz
      rcases List.mem_cons.1 hs with e | hs
      · rw [e] at hz; exact Nat.le_trans h1 (h3.2 z hz)
      · exact h2 s hs z hz
  exact key Ts lo

/-- One step of `fresh`. -/
def addN (K : Key) (nx : HashSet Nat) (l : List Nat) (v : Nat) : List Nat :=
  if nx.contains v || (isT v || (memb v K || memb v l)) then l else v :: l

theorem fresh_eq (K : Key) (nx : HashSet Nat) (h : Nat) :
    fresh K nx h = (h :: K).foldl (fun l x => (resL h x).foldl (addN (h :: K) nx) l) [] := by
  unfold fresh
  simp only [foldRes_eq]
  rfl

/-- `fresh` finds every new value. -/
theorem fresh_mem {K : Key} {nx : HashSet Nat} {h x v : Nat} (hx : x ∈ h :: K)
    (hv : v ∈ resL h x) (h1 : ¬ v ∈ nx) (h2 : ¬ T60 v) (h3 : ¬ v ∈ h :: K) :
    v ∈ fresh K nx h := by
  rw [fresh_eq]
  have keep : ∀ (l : List Nat) (w : Nat), v ∈ l → v ∈ addN (h :: K) nx l w := by
    intro l w hl
    unfold addN
    split
    · exact hl
    · exact List.mem_cons_of_mem _ hl
  have hit : ∀ l : List Nat, v ∈ addN (h :: K) nx l v := by
    intro l
    unfold addN
    split
    · rename_i hc
      simp only [Bool.or_eq_true] at hc
      rcases hc with hc | hc | hc | hc
      · exact absurd (HashSet.contains_iff_mem.1 hc) h1
      · exact absurd (isT_iff.1 hc) h2
      · exact absurd (memb_iff.1 hc) h3
      · exact memb_iff.1 hc
    · exact List.mem_cons_self
  refine fold_hit (I := fun _ => True) (p := fun l => v ∈ l) (x0 := x) (fun _ _ h => h)
    (fun l y _ hl => fold_inv (I := fun l => v ∈ l) keep (resL h y) l hl)
    (fun l _ => fold_hit (I := fun _ => True) (p := fun l => v ∈ l) (x0 := v) (fun _ _ h => h)
      (fun l w _ hl => keep l w hl) (fun l _ => hit l) (resL h x) l trivial hv)
    _ _ trivial hx

theorem allow_mem {nx nx' : HashSet Nat} {A : List Nat} {h v : Nat}
    (hv : (v ∈ A ∧ h < v) ∨ (v ∈ nx' ∧ ¬ v ∈ nx)) : v ∈ allow nx nx' A h := by
  unfold allow
  rw [HashSet.fold_eq_foldl_toList]
  have keep : ∀ (l : List Nat) (w : Nat), v ∈ l →
      v ∈ (if nx.contains w then l else w :: l) := by
    intro l w hl
    split
    · exact hl
    · exact List.mem_cons_of_mem _ hl
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact fold_inv (I := fun l => v ∈ l) keep _ _
      (List.mem_filter.2 ⟨h1, by simpa using h2⟩)
  · refine fold_hit (I := fun _ => True) (p := fun l => v ∈ l) (x0 := v) (fun _ _ h => h)
      (fun l w _ h => keep l w h) ?_ _ _ trivial (HashSet.mem_toList.2 h1)
    intro l _
    split
    · rename_i hc; exact absurd (HashSet.contains_iff_mem.1 hc) h2
    · exact List.mem_cons_self

/-! ## 3. The exact tests for one and two helpers -/

/-- One step of `newT`. -/
def addT (K : Key) (l : List Nat) (v : Nat) : List Nat :=
  if isT v && !(memb v K || memb v l) then v :: l else l

theorem newT_eq (K : Key) : newT K = (pairL K).foldl (addT K) [] := foldPair_eq (addT K) K []

theorem addT_sub {K : Key} {v : Nat} : ∀ (l acc : List Nat), v ∈ l.foldl (addT K) acc →
    v ∈ acc ∨ (isT v = true ∧ v ∈ l)
  | [], _, h => Or.inl h
  | x :: xs, acc, h => by
    rw [List.foldl_cons] at h
    rcases addT_sub xs _ h with h | ⟨h1, h2⟩
    · unfold addT at h
      split at h
      · rename_i hc
        rcases List.mem_cons.1 h with e | h
        · rw [Bool.and_eq_true] at hc
          right; rw [e]; exact ⟨hc.1, List.mem_cons_self⟩
        · exact Or.inl h
      · exact Or.inl h
    · exact Or.inr ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem addT_nil {K : Key} : ∀ (l acc : List Nat), l.foldl (addT K) acc = [] →
    acc = [] ∧ ∀ v, v ∈ l → isT v = true → v ∈ K
  | [], _, h => ⟨h, by simp⟩
  | x :: xs, acc, h => by
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := addT_nil xs _ h
    unfold addT at h1
    split at h1
    · cases h1
    · rename_i hc
      refine ⟨h1, ?_⟩
      intro v hv ht
      rcases List.mem_cons.1 hv with e | hv
      · rw [← e, ht, h1] at hc
        have : memb v K = true := by simpa [memb] using hc
        exact memb_iff.1 this
      · exact h2 v hv ht

theorem rng_cons {K : Key} {h : Nat} (hr : Rng (fun x => x ∈ K)) (hh : 0 < h ∧ h ≤ lim) :
    Rng (fun x => x ∈ h :: K) := by
  intro x hx
  rcases List.mem_cons.1 hx with e | hx
  · rw [e]; exact hh
  · exact hr x hx

theorem closeF_eq : ∀ (n : Nat) {K : Key}, Rng (fun x => x ∈ K) →
    (fun x => x ∈ closeF n K) = Close lim60 T60 (fun x => x ∈ K)
  | 0, K, _ => closeL_eq K
  | n + 1, K, hr => by
    unfold closeF
    split
    · rename_i e
      refine (closed_of_anyPair ?_).symm
      rw [anyPair_eq, List.any_eq_false]
      intro v hv hc
      rw [Bool.and_eq_true] at hc
      have := (addT_nil _ _ (by rw [← newT_eq]; exact e)).2 v hv hc.1
      rw [memb_iff.2 this] at hc
      exact absurd hc.2 (by simp)
    · rename_i t l e
      have hl : ∀ v, v ∈ t :: l → isT v = true ∧ v ∈ pairL K := by
        intro v hv
        rw [← e, newT_eq] at hv
        exact (addT_sub _ _ hv).resolve_left (by simp)
      have hr' : Rng (fun x => x ∈ t :: l ++ K) := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := isT_iff.1 (hl x hx).1
          exact ⟨T_pos this, T_le this⟩
        · exact hr x hx
      rw [closeF_eq n hr']
      funext x
      refine propext ⟨close_absorb ?_, close_absorb ?_⟩
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨h1, h2⟩ := hl y hy
          obtain ⟨g1, g2, o, a, b, ha, hb, hr⟩ := one_of_pairL hr h2
          exact Close.step (Close.base ha) (Close.base hb) (isT_iff.1 h1) g1 g2 hr
        · exact Close.base hy
      · intro y hy
        exact Close.base (List.mem_append_right _ hy)

theorem childF_eq {K : Key} (hr : Rng (fun x => x ∈ K)) {h : Nat} (hh : 0 < h ∧ h ≤ lim) :
    (fun x => x ∈ childF K h) = Close lim60 T60 (add1 (fun x => x ∈ K) h) := by
  unfold childF
  rw [closeF_eq 7 (rng_cons hr hh), cons_eq]

theorem last1F_sound {Y : Key} (hr : Rng (fun x => x ∈ Y)) (h : last1F Y = false) :
    ¬ Reach lim60 T60 1 (fun x => x ∈ Y) := by
  unfold last1F at h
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
        rw [closeF_eq 7 (rng_cons hr (next_rng hv))]; exact hall'

theorem rng_childF {K : Key} (hr : Rng (fun x => x ∈ K)) {h : Nat} (hh : 0 < h ∧ h ≤ lim) :
    Rng (fun x => x ∈ childF K h) := by
  rw [childF_eq hr hh]; exact rng_close hr hh

theorem slow2F_sound {X : Key} (hr : Rng (fun x => x ∈ X))
    (h : (hasAll X || (nextS X).any fun h => last1F (childF X h)) = false) :
    ¬ Reach lim60 T60 2 (fun x => x ∈ X) := by
  rw [Bool.or_eq_false_iff] at h
  obtain ⟨h1, h2⟩ := h
  rintro (hall | ⟨v, hv, hc⟩)
  · exact hasAll_false h1 hall
  · have h3 := last1F_sound (rng_childF hr (next_rng hv)) (any_false h2 (next_mem hv))
    rw [childF_eq hr (next_rng hv)] at h3
    exact h3 hc

/-- The exact test for two helpers is right when it says "no". -/
theorem twoF_sound {X : Key} (hrg : Rng (fun x => x ∈ X)) (h : twoF X = false) :
    ¬ Reach lim60 T60 2 (fun x => x ∈ X) := by
  unfold twoF at h
  split at h
  · rename_i hd; exact drop_sound hd
  · split at h
    · rename_i hp
      obtain ⟨hm2, hpos, hno, hf⟩ := pre_spec hp
      have hmax := isMax_maxL hm2
      simp only at h
      split at h
      · exact slow2F_sound hrg h
      · rename_i hc
        have tab := table_spec hpos (by simpa using hc)
        intro hr
        rcases two_left hpos hmax.1 hno hf hr with
          ⟨v, hv, hl, hr1⟩ | ⟨z, i, j, z0, zl, hij, di, dj⟩
        · have vl : v ≤ lim := (next_rng hv).2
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
          · have h2 := last1F_sound (rng_childF hrg (next_rng hv)) h1
            rw [childF_eq hrg (next_rng hv)] at h2
            exact h2 hr1
        · obtain ⟨e1, e2⟩ := tab i z zl di
          rcases dj with dj | dj
          · have := (tab j z zl dj).1
            rw [e1] at this; exact hij (Option.some.inj this)
          · exact soHas_false e2 (D_lt di) zl (Ne.symm hij) dj
    · exact slow2F_sound hrg h

end Search18
