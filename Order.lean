/-
The order of the helpers.

If some helpers finish a set, they can be taken in this order: always the smallest one that is
possible at that moment.  So a search may leave out every other order (`ord_of_reach`), and then it
meets every set of helpers only once.
-/
import DoubleLilyPad

namespace DoubleLilyPad

variable {lim : Nat} {T : VSet}

/-- The helpers `l`, taken in this order, finish `K`. -/
def Seq (lim : Nat) (T : VSet) : List Nat → VSet → Prop
  | [], K => Has T K
  | h :: l, K => Next lim T K h ∧ Seq lim T l (Close lim T (add1 K h))

/-- What may come after `h`, if `A` was allowed before: the larger values of `A`, and what became
possible through `h`. -/
def After (lim : Nat) (T K A : VSet) (h : Nat) : VSet := fun x =>
  (A x ∧ h < x) ∨ (Next lim T (Close lim T (add1 K h)) x ∧ ¬ Next lim T K x)

/-- `Reach` with the order rule: the next helper has to lie in `A`. -/
def ROrd (lim : Nat) (T : VSet) : Nat → VSet → VSet → Prop
  | 0, K, _ => Has T K
  | r + 1, K, A => Has T K ∨ ∃ h, A h ∧ Next lim T K h ∧
      ROrd lim T r (Close lim T (add1 K h)) (After lim T K A h)

theorem seq_of_reach : ∀ {r : Nat} {K : VSet}, Reach lim T r K → ∃ l, l.length ≤ r ∧ Seq lim T l K
  | 0, _, h => ⟨[], Nat.le_refl _, h⟩
  | r + 1, K, h => by
    rcases h with h | ⟨x, hx, hr⟩
    · exact ⟨[], Nat.zero_le _, h⟩
    · obtain ⟨l, hl, hs⟩ := seq_of_reach hr
      exact ⟨x :: l, by simpa using hl, hx, hs⟩

theorem close_comm (K : VSet) (a b : Nat) :
    Close lim T (add1 (Close lim T (add1 K a)) b) = Close lim T (add1 (Close lim T (add1 K b)) a) := by
  funext v; exact propext ⟨close_swap, close_swap⟩

/-- A possible helper stays possible when another one is added. -/
theorem next_later {K : VSet} {m h : Nat} (hm : Next lim T K m) (hne : m ≠ h) :
    Next lim T (Close lim T (add1 K h)) m := by
  refine ⟨one_mono (fun x hx => Close.base (Or.inl hx)) hm.1, ?_, hm.2.2⟩
  intro hc
  rcases close_sub hc with (hc | hc) | hc
  · exact hm.2.1 hc
  · exact hne hc
  · exact hm.2.2 hc

/-- A helper that is possible at once can be taken first. -/
theorem seq_front {m : Nat} : ∀ {l : List Nat} {K : VSet}, Seq lim T l K → m ∈ l → Next lim T K m →
    Seq lim T (m :: l.erase m) K
  | h :: l, K, hs, hm, hn => by
    by_cases e : h = m
    · rw [e] at hs ⊢; rw [List.erase_cons_head]; exact hs
    · have hm' : m ∈ l := by
        rcases List.mem_cons.1 hm with hm | hm
        · exact absurd hm.symm e
        · exact hm
      obtain ⟨_, hs'⟩ := seq_front hs.2 hm' (next_later hn (Ne.symm e))
      rw [List.erase_cons_tail (by simpa using e)]
      refine ⟨hn, next_later hs.1 e, ?_⟩
      rw [close_comm]; exact hs'

theorem exists_least {p : Nat → Prop} : ∀ {l : List Nat}, (∃ x ∈ l, p x) →
    ∃ m ∈ l, p m ∧ ∀ x ∈ l, p x → m ≤ x
  | [], h => by obtain ⟨x, hx, _⟩ := h; cases hx
  | y :: ys, h => by
    by_cases hys : ∃ x ∈ ys, p x
    · obtain ⟨m, hm, pm, hl⟩ := exists_least hys
      by_cases hy : p y ∧ y ≤ m
      · refine ⟨y, List.mem_cons_self, hy.1, ?_⟩
        intro x hx px
        rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]; exact Nat.le_refl _
        · exact Nat.le_trans hy.2 (hl x hx px)
      · refine ⟨m, List.mem_cons_of_mem _ hm, pm, ?_⟩
        intro x hx px
        rcases List.mem_cons.1 hx with hx | hx
        · rw [hx] at px ⊢
          exact Nat.le_of_not_le fun hle => hy ⟨px, hle⟩
        · exact hl x hx px
    · obtain ⟨x, hx, px⟩ := h
      rcases List.mem_cons.1 hx with e | hx
      · rw [e] at px
        refine ⟨y, List.mem_cons_self, px, ?_⟩
        intro z hz pz
        rcases List.mem_cons.1 hz with hz | hz
        · rw [hz]; exact Nat.le_refl _
        · exact absurd ⟨z, hz, pz⟩ hys
      · exact absurd ⟨x, hx, px⟩ hys

theorem ord_of_seq : ∀ {r : Nat} {l : List Nat} {K A : VSet}, l.length ≤ r → Seq lim T l K →
    (∀ x ∈ l, Next lim T K x → A x) → ROrd lim T r K A
  | 0, l, K, A, hl, hs, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
    rw [this] at hs; exact hs
  | r + 1, [], K, A, _, hs, _ => Or.inl hs
  | r + 1, y :: ys, K, A, hl, hs, hA => by
    obtain ⟨m, hm, nm, least⟩ := exists_least (p := Next lim T K) ⟨y, List.mem_cons_self, hs.1⟩
    obtain ⟨_, hs'⟩ := seq_front hs hm nm
    refine Or.inr ⟨m, hA m hm nm, nm, ord_of_seq (l := (y :: ys).erase m) ?_ hs' ?_⟩
    · rw [List.length_erase_of_mem hm]; simp at hl ⊢; omega
    · intro x hx nx
      have hx' := List.mem_of_mem_erase hx
      by_cases hn : Next lim T K x
      · have hne : x ≠ m := fun e => nx.2.1 (Close.base (Or.inr e))
        have := least x hx' hn
        exact Or.inl ⟨hA x hx' hn, by omega⟩
      · exact Or.inr ⟨nx, hn⟩

/-- **The order rule loses nothing.** -/
theorem ord_of_reach {r : Nat} {K : VSet} (h : Reach lim T r K) :
    ROrd lim T r K (Next lim T K) := by
  obtain ⟨l, hl, hs⟩ := seq_of_reach h
  exact ord_of_seq hl hs fun _ _ h => h

theorem reach_of_ord : ∀ {r : Nat} {K A : VSet}, ROrd lim T r K A → Reach lim T r K
  | 0, _, _, h => h
  | r + 1, K, A, h => by
    rcases h with h | ⟨x, _, hn, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, hn, reach_of_ord hr⟩

/-- Only the values of `A` that are possible helpers matter. -/
theorem ord_mono : ∀ {r : Nat} {K A B : VSet}, (∀ x, A x → Next lim T K x → B x) →
    ROrd lim T r K A → ROrd lim T r K B
  | 0, _, _, _, _, h => h
  | r + 1, K, A, B, hAB, h => by
    rcases h with h | ⟨x, hx, hn, hr⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, hAB x hx hn, hn, ord_mono ?_ hr⟩
      intro y hy hy'
      by_cases hk : Next lim T K y
      · rcases hy with hy | hy
        · exact Or.inl ⟨hAB y hy.1 hk, hy.2⟩
        · exact absurd hk hy.2
      · exact Or.inr ⟨hy', hk⟩

end DoubleLilyPad
