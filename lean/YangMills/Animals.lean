import Mathlib
import YangMills.Basic

/-!
# YangMills.Animals

Animals of the dressing transformation (support of a monomial in plaquette
toggles) and the anchor initial case of the induction: the mod-2 boundary of an
animal, the toggle it defines, and the count that `k` toggle insertions can
reach only animals of size at most `k`.

## Main results

* `animalMask_singleton`: the boundary of a singleton animal is its plaquette
  boundary.
* `animalMask_symmDiff`: the mod-2 boundary is additive under symmetric
  difference of animals.
* `animalMask_isMask`: the boundary of an animal is a mask.
* `card_animalMask_le`: the boundary of an animal of size `k` has at most `4k`
  links.
* `steps_eq_toggleAnimal`: `k` single-plaquette toggle insertions give the
  toggle of an animal of size at most `k`.
-/

namespace YangMills

open scoped symmDiff

variable {Lx Ly : ℕ}

/-! ### Animals and their mod-2 boundary -/

/-- An animal: a finite set of plaquettes.  It is the support of a monomial of
the dressing transformation and need not be connected. -/
abbrev Animal (Lx Ly : ℕ) := Finset (Plaquette Lx Ly)

/-- The plaquettes of `γ` whose boundary contains the link `l`. -/
def animalInc (γ : Animal Lx Ly) (l : Link Lx Ly) : Finset (Plaquette Lx Ly) :=
  γ.filter (fun p => l ∈ plaqLinks p)

/--
The mod-2 boundary of an animal: the links covered by an odd number of its
plaquette boundaries.

The filter runs over `γ.biUnion plaqLinks`, which is finite without any
positivity assumption on `Lx`, `Ly`; this agrees with filtering `Finset.univ`
whenever the torus is finite, because an oddly covered link necessarily lies in
`γ.biUnion plaqLinks` (`mem_biUnion_of_odd_animalInc`).
-/
def animalMask (γ : Animal Lx Ly) : Finset (Link Lx Ly) :=
  (γ.biUnion plaqLinks).filter (fun l => Odd (animalInc γ l).card)

/-- The toggle by an animal: `m ↦ m ∆ ∂γ`. -/
def toggleAnimal (γ : Animal Lx Ly) (m : Finset (Link Lx Ly)) : Finset (Link Lx Ly) :=
  m ∆ animalMask γ

/-! ### Basic boundary facts -/

private lemma animalMask_empty : animalMask (∅ : Animal Lx Ly) = ∅ := by
  unfold animalMask
  rw [Finset.biUnion_empty]
  simp

private lemma mem_biUnion_of_odd_animalInc (γ : Animal Lx Ly) {l : Link Lx Ly}
    (h : Odd (animalInc γ l).card) : l ∈ γ.biUnion plaqLinks := by
  unfold animalInc at h
  have hpos : 0 < (γ.filter (fun p => l ∈ plaqLinks p)).card := by
    obtain ⟨k, hk⟩ := h
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hp
  rw [Finset.mem_biUnion]
  exact ⟨p, hp.1, hp.2⟩

private lemma mem_animalMask_iff (γ : Animal Lx Ly) (l : Link Lx Ly) :
    l ∈ animalMask γ ↔ Odd (animalInc γ l).card := by
  unfold animalMask
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨mem_biUnion_of_odd_animalInc γ h, h⟩

private lemma animalInc_singleton_eq (p : Plaquette Lx Ly) (l : Link Lx Ly) :
    animalInc ({p} : Animal Lx Ly) l = if l ∈ plaqLinks p then {p} else ∅ := by
  unfold animalInc
  rw [Finset.filter_singleton]

private lemma animalInc_symmDiff (γ γ' : Animal Lx Ly) (l : Link Lx Ly) :
    animalInc (γ ∆ γ') l = animalInc γ l ∆ animalInc γ' l := by
  simpa only [animalInc] using
    filter_symmDiff (fun p : Plaquette Lx Ly => l ∈ plaqLinks p) γ γ'

private lemma odd_card_symmDiff_iff {α : Type*} [DecidableEq α] (s t : Finset α) :
    Odd (s ∆ t).card ↔ (Odd s.card ∧ ¬ Odd t.card) ∨ (Odd t.card ∧ ¬ Odd s.card) := by
  have h := card_symmDiff_add_two s t
  have hev : Even (2 * (s ∩ t).card) := even_two_mul _
  have hshift : Odd ((s ∆ t).card + 2 * (s ∩ t).card) ↔ Odd (s ∆ t).card := by
    rw [Nat.odd_add]
    simp [hev]
  have hpar : Odd (s ∆ t).card ↔ Odd (s.card + t.card) := by
    rw [← hshift, h]
  rw [hpar, Nat.odd_add]
  have ht : Even t.card ↔ ¬ Odd t.card := Nat.not_odd_iff_even.symm
  rw [ht]
  by_cases hs : Odd s.card <;> by_cases ht' : Odd t.card <;> simp [hs, ht']

/-! ### Single plaquettes -/

theorem animalMask_singleton (p : Plaquette Lx Ly) :
    animalMask ({p} : Animal Lx Ly) = plaqLinks p := by
  ext l
  rw [mem_animalMask_iff, animalInc_singleton_eq]
  by_cases h : l ∈ plaqLinks p <;> simp [h]

theorem toggleAnimal_singleton (p : Plaquette Lx Ly) (m : Finset (Link Lx Ly)) :
    toggleAnimal ({p} : Animal Lx Ly) m = toggle p m := by
  unfold toggleAnimal toggle
  rw [animalMask_singleton]

/-! ### Additivity of the boundary -/

theorem animalInc_union (γ γ' : Animal Lx Ly) (l : Link Lx Ly) :
    animalInc (γ ∪ γ') l = animalInc γ l ∪ animalInc γ' l := by
  unfold animalInc
  rw [Finset.filter_union]

theorem animalMask_symmDiff (γ γ' : Animal Lx Ly) :
    animalMask (γ ∆ γ') = animalMask γ ∆ animalMask γ' := by
  ext l
  simp only [Finset.mem_symmDiff, mem_animalMask_iff]
  rw [animalInc_symmDiff]
  exact odd_card_symmDiff_iff (animalInc γ l) (animalInc γ' l)

/--
For disjoint animals, the mod-2 boundary of the union is the symmetric
difference of the mod-2 boundaries.

Note: without disjointness the statement with `γ ∪ γ'` is false; the correct
general statement is `animalMask_symmDiff`.
-/
theorem animalMask_union (γ γ' : Animal Lx Ly) (h : Disjoint γ γ') :
    animalMask (γ ∪ γ') = animalMask γ ∆ animalMask γ' := by
  rw [← Finset.symmDiff_eq_union h]
  exact animalMask_symmDiff γ γ'

/-! ### Toggles by animals -/

theorem toggleAnimal_symmDiff_comp (γ γ' : Animal Lx Ly) (m : Finset (Link Lx Ly)) :
    toggleAnimal γ (toggleAnimal γ' m) = toggleAnimal (γ ∆ γ') m := by
  unfold toggleAnimal
  rw [symmDiff_assoc, animalMask_symmDiff,
    symmDiff_comm (animalMask γ') (animalMask γ)]

/--
For disjoint animals, toggling by `γ'` then `γ` is toggling by their union.

Note: without disjointness the statement with `γ ∪ γ'` is false (toggling twice
by the same plaquette cancels); the correct general statement is
`toggleAnimal_symmDiff_comp`.
-/
theorem toggleAnimal_comp (γ γ' : Animal Lx Ly) (m : Finset (Link Lx Ly))
    (h : Disjoint γ γ') :
    toggleAnimal γ (toggleAnimal γ' m) = toggleAnimal (γ ∪ γ') m := by
  rw [toggleAnimal_symmDiff_comp, ← Finset.symmDiff_eq_union h]

theorem toggleAnimal_involutive (γ : Animal Lx Ly) (m : Finset (Link Lx Ly)) :
    toggleAnimal γ (toggleAnimal γ m) = m := by
  unfold toggleAnimal
  rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]

theorem toggleAnimal_comm (γ γ' : Animal Lx Ly) (m : Finset (Link Lx Ly)) :
    toggleAnimal γ (toggleAnimal γ' m) = toggleAnimal γ' (toggleAnimal γ m) := by
  unfold toggleAnimal
  rw [symmDiff_assoc, symmDiff_assoc,
    symmDiff_comm (animalMask γ') (animalMask γ)]

/-! ### Insertion of a plaquette and additivity of the mask -/

private lemma animalInc_insert (p : Plaquette Lx Ly) (s : Animal Lx Ly)
    (l : Link Lx Ly) :
    animalInc (insert p s) l =
      if l ∈ plaqLinks p then insert p (animalInc s l) else animalInc s l := by
  unfold animalInc
  rw [Finset.filter_insert]

private lemma card_animalInc_insert (p : Plaquette Lx Ly) (s : Animal Lx Ly) (hp : p ∉ s)
    (l : Link Lx Ly) :
    (animalInc (insert p s) l).card =
      if l ∈ plaqLinks p then (animalInc s l).card + 1 else (animalInc s l).card := by
  rw [animalInc_insert p s l]
  by_cases h : l ∈ plaqLinks p
  · rw [ite_eq_left h, ite_eq_left h]
    exact Finset.card_insert_of_notMem (by simp [animalInc, hp])
  · rw [ite_eq_right h, ite_eq_right h]

private lemma animalMask_insert (p : Plaquette Lx Ly) (s : Animal Lx Ly) (hp : p ∉ s) :
    animalMask (insert p s) = animalMask s ∆ plaqLinks p := by
  ext l
  simp only [Finset.mem_symmDiff, mem_animalMask_iff]
  rw [card_animalInc_insert p s hp l]
  by_cases h : l ∈ plaqLinks p
  · rw [ite_eq_left h, Nat.odd_add_one]
    simp [h]
  · rw [ite_eq_right h]
    simp [h]

/-! ### Masks and cardinality bounds -/

theorem animalMask_isMask [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (γ : Animal Lx Ly) : IsMask (animalMask γ) := by
  induction γ using Finset.induction_on with
  | empty =>
      rw [animalMask_empty]
      unfold IsMask incidence
      intro v
      simp
  | insert p s hp ih =>
      rw [animalMask_insert p s hp]
      exact even_incidence_symmDiff ih (plaqLinks_isMask hLx hLy p)

private lemma card_plaqLinks_le (p : Plaquette Lx Ly) : (plaqLinks p).card ≤ 4 := by
  unfold plaqLinks
  exact Finset.card_le_four

theorem card_animalMask_le (γ : Animal Lx Ly) : (animalMask γ).card ≤ 4 * γ.card := by
  have hsub : animalMask γ ⊆ γ.biUnion plaqLinks := by
    intro l hl
    exact mem_biUnion_of_odd_animalInc γ ((mem_animalMask_iff γ l).mp hl)
  calc (animalMask γ).card
      ≤ (γ.biUnion plaqLinks).card := Finset.card_le_card hsub
    _ ≤ γ.card * 4 :=
        Finset.card_biUnion_le_card_mul γ plaqLinks 4 (fun p _ => card_plaqLinks_le p)
    _ = 4 * γ.card := Nat.mul_comm _ _

/-! ### The anchor count -/

private lemma foldl_toggle_eq_toggleAnimal (L : List (Plaquette Lx Ly))
    (m₀ : Finset (Link Lx Ly)) :
    ∃ γ : Animal Lx Ly, γ.card ≤ L.length ∧
      List.foldl (fun m p => toggle p m) m₀ L = toggleAnimal γ m₀ := by
  induction L generalizing m₀ with
  | nil =>
      refine ⟨∅, by simp, ?_⟩
      simp only [List.foldl_nil, toggleAnimal, animalMask_empty]
      exact (symmDiff_bot m₀).symm
  | cons p L ih =>
      obtain ⟨γ, hγcard, hfold⟩ := ih (toggle p m₀)
      refine ⟨{p} ∆ γ, ?_, ?_⟩
      · calc ({p} ∆ γ : Animal Lx Ly).card
            ≤ (({p} : Animal Lx Ly) ∪ γ).card := by
              apply Finset.card_le_card
              intro x hx
              rw [Finset.mem_union]
              rw [Finset.mem_symmDiff] at hx
              rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact Or.inl h1
              · exact Or.inr h2
          _ ≤ ({p} : Animal Lx Ly).card + γ.card := Finset.card_union_le _ _
          _ ≤ 1 + L.length := by
              rw [Finset.card_singleton]
              omega
          _ = (p :: L).length := by simp [Nat.add_comm]
      · rw [List.foldl_cons, hfold, ← toggleAnimal_singleton]
        rw [toggleAnimal_symmDiff_comp γ ({p} : Animal Lx Ly) m₀]
        rw [symmDiff_comm γ ({p} : Animal Lx Ly)]

theorem steps_eq_toggleAnimal (m₀ : Finset (Link Lx Ly)) {k : ℕ}
    (P : Fin k → Plaquette Lx Ly) :
    ∃ γ : Animal Lx Ly, γ.card ≤ k ∧
      (List.foldl (fun m i => toggle (P i) m) m₀ (List.finRange k)) = toggleAnimal γ m₀ := by
  have hfold : List.foldl (fun m p => toggle p m) m₀ ((List.finRange k).map P)
      = List.foldl (fun m i => toggle (P i) m) m₀ (List.finRange k) := by
    rw [List.foldl_map]
  obtain ⟨γ, hγcard, hγfold⟩ :=
    foldl_toggle_eq_toggleAnimal ((List.finRange k).map P) m₀
  refine ⟨γ, ?_, ?_⟩
  · simpa using hγcard
  · exact hfold.symm.trans hγfold

/-! ### Stretch goals -/

/-- The toggle by an animal preserves masks. -/
theorem isMask_toggleAnimal [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {m : Finset (Link Lx Ly)} (hm : IsMask m) (γ : Animal Lx Ly) :
    IsMask (toggleAnimal γ m) := by
  unfold toggleAnimal
  exact even_incidence_symmDiff hm (animalMask_isMask hLx hLy γ)

/-- The animals of size 1 are exactly the singletons: the leading term of the
dressing at `|γ| = 1` is a single-plaquette animal. -/
theorem card_eq_one_iff (γ : Animal Lx Ly) : γ.card = 1 ↔ ∃ p, γ = {p} :=
  Finset.card_eq_one

end YangMills
