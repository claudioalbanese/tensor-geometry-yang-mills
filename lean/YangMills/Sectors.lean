import YangMills.Basic

/-!
# YangMills.Sectors

The two cut characters `χ_x, χ_y` on masks and their invariance under
plaquette toggles.  These are the components of the class
`[m] ∈ H¹(T²; ℤ/2)` (the charge of the centre one-form symmetry).
-/

namespace YangMills

open scoped symmDiff

variable {Lx Ly : ℕ}

/-- The vertical cut: horizontal links based at `x = 0`. -/
def cutX [NeZero Lx] [NeZero Ly] : Finset (Link Lx Ly) :=
  Finset.univ.filter (fun l => l.1.1 = 0 ∧ l.2 = 0)

/-- The horizontal cut: vertical links based at `y = 0`. -/
def cutY [NeZero Lx] [NeZero Ly] : Finset (Link Lx Ly) :=
  Finset.univ.filter (fun l => l.1.2 = 0 ∧ l.2 = 1)

/-- The parity character of a link set with respect to a cut. -/
def parity (S m : Finset (Link Lx Ly)) : ZMod 2 := ((m ∩ S).card : ZMod 2)

lemma mem_cutX [NeZero Lx] [NeZero Ly] {l : Link Lx Ly} :
    l ∈ cutX ↔ l.1.1 = 0 ∧ l.2 = 0 := by
  simp [cutX]

lemma mem_cutY [NeZero Lx] [NeZero Ly] {l : Link Lx Ly} :
    l ∈ cutY ↔ l.1.2 = 0 ∧ l.2 = 1 := by
  simp [cutY]

/-- A plaquette boundary meets the vertical cut in an even number of links. -/
lemma even_plaqLinks_inter_cutX [NeZero Lx] [NeZero Ly] (hLy : 2 ≤ Ly)
    (p : Plaquette Lx Ly) : Even ((plaqLinks p ∩ cutX).card) := by
  have hy1 : p.2 + 1 ≠ p.2 := zmod_add_one_ne Ly hLy p.2
  by_cases hx : p.1 = 0
  · have hf : plaqLinks p ∩ cutX = {(p, 0), ((p.1, p.2 + 1), 0)} := by
      ext l
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        plaqLinks, Finset.mem_insert, Finset.mem_singleton, mem_cutX]
      constructor
      · rintro ⟨h, h1, h2⟩
        rcases h with rfl | rfl | rfl | rfl <;>
          simp_all [Fin.one_eq_zero_iff]
      · rintro (rfl | rfl) <;> simp [hx]
    rw [hf]
    have hne : (p, (0 : Fin 2)) ≠ ((p.1, p.2 + 1), (0 : Fin 2)) := by
      intro h
      simp only [Prod.ext_iff, Prod.mk.injEq] at h
      exact hy1 h.1.2.symm
    have hc : ({(p, 0), ((p.1, p.2 + 1), 0)} : Finset (Link Lx Ly)).card = 2 :=
      Finset.card_pair hne
    rw [hc]
    exact ⟨1, rfl⟩
  · have hf : plaqLinks p ∩ cutX = ∅ := by
      ext l
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        plaqLinks, Finset.mem_insert, Finset.mem_singleton, mem_cutX,
        Finset.notMem_empty, iff_false]
      rintro ⟨h, h1, h2⟩
      rcases h with rfl | rfl | rfl | rfl <;> simp_all [Fin.one_eq_zero_iff, hx]
    rw [hf]
    simp

/-- A plaquette boundary meets the horizontal cut in an even number of links. -/
lemma even_plaqLinks_inter_cutY [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx)
    (p : Plaquette Lx Ly) : Even ((plaqLinks p ∩ cutY).card) := by
  have hx1 : p.1 + 1 ≠ p.1 := zmod_add_one_ne Lx hLx p.1
  by_cases hy : p.2 = 0
  · have hf : plaqLinks p ∩ cutY = {((p.1 + 1, p.2), 1), (p, 1)} := by
      ext l
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        plaqLinks, Finset.mem_insert, Finset.mem_singleton, mem_cutY]
      constructor
      · rintro ⟨h, h1, h2⟩
        rcases h with rfl | rfl | rfl | rfl <;>
          simp_all [Fin.one_eq_zero_iff]
      · rintro (rfl | rfl) <;> simp [hy]
    rw [hf]
    have hne : ((p.1 + 1, p.2), (1 : Fin 2)) ≠ (p, (1 : Fin 2)) := by
      intro h
      simp only [Prod.ext_iff, Prod.mk.injEq] at h
      exact hx1 h.1.1
    have hc : ({((p.1 + 1, p.2), (1 : Fin 2)), (p, (1 : Fin 2))} : Finset (Link Lx Ly)).card = 2 :=
      Finset.card_pair hne
    rw [hc]
    exact ⟨1, rfl⟩
  · have hf : plaqLinks p ∩ cutY = ∅ := by
      ext l
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        plaqLinks, Finset.mem_insert, Finset.mem_singleton, mem_cutY,
        Finset.notMem_empty, iff_false]
      rintro ⟨h, h1, h2⟩
      rcases h with rfl | rfl | rfl | rfl <;> simp_all [Fin.one_eq_zero_iff, hy]
    rw [hf]
    simp

/-! ### Parity of symmetric differences -/

lemma card_symmDiff_zmod2 {α : Type*} [DecidableEq α] (s t : Finset α) :
    ((s ∆ t).card : ZMod 2) = (s.card : ZMod 2) + (t.card : ZMod 2) := by
  have h := card_symmDiff_add_two s t
  have hcast := congrArg (fun n : ℕ => (n : ZMod 2)) h
  push_cast at hcast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, add_zero] at hcast
  exact hcast

lemma inter_symmDiff (s t S : Finset (Link Lx Ly)) :
    (s ∆ t) ∩ S = (s ∩ S) ∆ (t ∩ S) := by
  ext a
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  tauto

/-- The vertical cut character is invariant under plaquette toggles. -/
lemma parity_cutX_toggle [NeZero Lx] [NeZero Ly] (hLy : 2 ≤ Ly)
    (p : Plaquette Lx Ly) (m : Finset (Link Lx Ly)) :
    parity cutX (toggle p m) = parity cutX m := by
  unfold parity toggle
  rw [inter_symmDiff, card_symmDiff_zmod2]
  have hev : ((plaqLinks p ∩ cutX).card : ZMod 2) = 0 :=
    (even_plaqLinks_inter_cutX hLy p).natCast_zmod_two
  rw [hev, add_zero]

/-- The horizontal cut character is invariant under plaquette toggles. -/
lemma parity_cutY_toggle [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx)
    (p : Plaquette Lx Ly) (m : Finset (Link Lx Ly)) :
    parity cutY (toggle p m) = parity cutY m := by
  unfold parity toggle
  rw [inter_symmDiff, card_symmDiff_zmod2]
  have hev : ((plaqLinks p ∩ cutY).card : ZMod 2) = 0 :=
    (even_plaqLinks_inter_cutY hLx p).natCast_zmod_two
  rw [hev, add_zero]

end YangMills
