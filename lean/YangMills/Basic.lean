import Mathlib

/-!
# YangMills.Basic

The finite square torus, its links and plaquettes, the plaquette-boundary
map, masks (even link sets mod 2) and the plaquette toggle.
-/

namespace YangMills

open scoped symmDiff

variable {Lx Ly : ℕ}

/-- Vertices of the `Lx × Ly` torus. -/
abbrev Torus (Lx Ly : ℕ) := ZMod Lx × ZMod Ly

/-- A link: its base vertex and a direction (`0` = horizontal, `1` = vertical). -/
abbrev Link (Lx Ly : ℕ) := Torus Lx Ly × Fin 2

/-- A plaquette: its lower-left corner. -/
abbrev Plaquette (Lx Ly : ℕ) := Torus Lx Ly

/-- The far endpoint of a link. -/
def linkTarget (l : Link Lx Ly) : Torus Lx Ly :=
  if l.2 = 0 then (l.1.1 + 1, l.1.2) else (l.1.1, l.1.2 + 1)

/-- The two endpoints of a link. -/
def linkEnds (l : Link Lx Ly) : Finset (Torus Lx Ly) := {l.1, linkTarget l}

/-- The four links on the boundary of a plaquette. -/
def plaqLinks (p : Plaquette Lx Ly) : Finset (Link Lx Ly) :=
  {(p, 0), ((p.1 + 1, p.2), 1), ((p.1, p.2 + 1), 0), (p, 1)}

/-- `l` is incident to the vertex `v`. -/
def incident (v : Torus Lx Ly) (l : Link Lx Ly) : Prop := v ∈ linkEnds l

instance (v : Torus Lx Ly) (l : Link Lx Ly) : Decidable (incident v l) :=
  inferInstanceAs (Decidable (v ∈ linkEnds l))

/-- The number of links of `m` incident to `v`. -/
noncomputable def incidence (m : Finset (Link Lx Ly)) (v : Torus Lx Ly) : ℕ :=
  (m.filter (fun l => incident v l)).card

/-- A mask is a set of links incident to every vertex an even number of times. -/
def IsMask (m : Finset (Link Lx Ly)) : Prop :=
  ∀ v, Even (incidence m v)

/-- The toggle of the mask `m` by the plaquette `p`. -/
def toggle (p : Plaquette Lx Ly) (m : Finset (Link Lx Ly)) : Finset (Link Lx Ly) :=
  m ∆ plaqLinks p

/-! ### Parity of symmetric differences -/

section Parity

variable {α : Type*} [DecidableEq α]

lemma card_symmDiff_add_two (s t : Finset α) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_sdiff] at ha hb
    exact ha.2 hb.1
  have h1 : (s ∆ t).card = (s \ t).card + (t \ s).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  have h2 := Finset.card_sdiff_add_card_inter s t
  have h3 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at h3
  omega

lemma even_card_symmDiff {s t : Finset α} (hs : Even s.card) (ht : Even t.card) :
    Even (s ∆ t).card := by
  have h := card_symmDiff_add_two s t
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  refine ⟨a + b - (s ∩ t).card, ?_⟩
  omega

lemma filter_symmDiff (p : α → Prop) [DecidablePred p] (s t : Finset α) :
    (s ∆ t).filter p = s.filter p ∆ t.filter p := by
  ext a
  simp only [Finset.mem_symmDiff, Finset.mem_filter]
  tauto

end Parity

/-! ### Masks -/

lemma even_incidence_symmDiff {m n : Finset (Link Lx Ly)} (hm : IsMask m) (hn : IsMask n) :
    IsMask (m ∆ n) := by
  intro v
  unfold incidence at *
  rw [filter_symmDiff (fun l => incident v l) m n]
  exact even_card_symmDiff (hm v) (hn v)

lemma mem_linkEnds {l : Link Lx Ly} {v : Torus Lx Ly} :
    v ∈ linkEnds l ↔ v = l.1 ∨ v = linkTarget l := by
  simp [linkEnds]

lemma zmod_add_one_ne (n : ℕ) (hn : 2 ≤ n) (x : ZMod n) : x + 1 ≠ x := by
  intro h
  have h1 : (1 : ZMod n) = 0 := by
    have := congrArg (fun y => y - x) h
    simpa using this
  have h2 : n = 1 := ZMod.one_eq_zero_iff.mp h1
  omega

lemma zmod_one_ne_zero (n : ℕ) (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have := ZMod.one_eq_zero_iff.mp h
  omega

/--
The boundary of a plaquette is a mask: every vertex is incident to an even
number of the four boundary links.
-/
theorem plaqLinks_isMask [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (p : Plaquette Lx Ly) : IsMask (plaqLinks p) := by
  intro v
  unfold incidence
  have hx1 : p.1 + 1 ≠ p.1 := zmod_add_one_ne Lx hLx p.1
  have hy1 : p.2 + 1 ≠ p.2 := zmod_add_one_ne Ly hLy p.2
  have hx2 : p.1 ≠ p.1 + 1 := hx1.symm
  have hy2 : p.2 ≠ p.2 + 1 := hy1.symm
  have h1x : (1 : ZMod Lx) ≠ 0 := zmod_one_ne_zero Lx hLx
  have h1y : (1 : ZMod Ly) ≠ 0 := zmod_one_ne_zero Ly hLy
  by_cases hA : v = p
  · subst hA
    have hf : (plaqLinks v).filter (fun l => incident v l) = {(v, 0), (v, 1)} := by
      ext l
      simp only [Finset.mem_filter, plaqLinks, Finset.mem_insert, Finset.mem_singleton,
        incident, mem_linkEnds, linkTarget]
      constructor
      · rintro ⟨hl, hinc⟩
        rcases hl with rfl | rfl | rfl | rfl <;>
          simp_all [Prod.ext_iff, h1x, h1y, hx1, hx2, hy1, hy2]
      · rintro (rfl | rfl) <;>
          simp [Prod.ext_iff, h1x, h1y, hx1, hx2, hy1, hy2]
    rw [hf]; simp
  by_cases hB : v = (p.1 + 1, p.2)
  · subst hB
    have hf : (plaqLinks p).filter (fun l => incident (p.1 + 1, p.2) l)
        = {(p, 0), ((p.1 + 1, p.2), 1)} := by
      ext l
      simp only [Finset.mem_filter, plaqLinks, Finset.mem_insert, Finset.mem_singleton,
        incident, mem_linkEnds, linkTarget]
      constructor
      · rintro ⟨hl, hinc⟩
        rcases hl with rfl | rfl | rfl | rfl <;>
          simp_all [Prod.ext_iff, h1x, h1y, hx1, hx2, hy1, hy2]
      · rintro (rfl | rfl) <;>
          simp [Prod.ext_iff, h1x, h1y, hx1, hx2, hy1, hy2]
    rw [hf]; simp
  by_cases hC : v = (p.1 + 1, p.2 + 1)
  · subst hC
    have hf : (plaqLinks p).filter (fun l => incident (p.1 + 1, p.2 + 1) l)
        = {((p.1 + 1, p.2), 1), ((p.1, p.2 + 1), 0)} := by
      ext l
      simp only [Finset.mem_filter, plaqLinks, Finset.mem_insert, Finset.mem_singleton,
        incident, mem_linkEnds, linkTarget]
      constructor
      · rintro ⟨hl, hinc⟩
        rcases hl with rfl | rfl | rfl | rfl <;>
          simp_all [Prod.ext_iff, h1x, h1y, hx1, hx2, hy1, hy2]
      · rintro (rfl | rfl) <;>
          simp [Prod.ext_iff, h1x, h1y, hx1, hx2, hy1, hy2]
    rw [hf]; simp
  by_cases hD : v = (p.1, p.2 + 1)
  · subst hD
    have hf : (plaqLinks p).filter (fun l => incident (p.1, p.2 + 1) l)
        = {((p.1, p.2 + 1), 0), (p, 1)} := by
      ext l
      simp only [Finset.mem_filter, plaqLinks, Finset.mem_insert, Finset.mem_singleton,
        incident, mem_linkEnds, linkTarget]
      constructor
      · rintro ⟨hl, hinc⟩
        rcases hl with rfl | rfl | rfl | rfl <;>
          simp_all [Prod.ext_iff, h1x, h1y, hx1, hx2, hy1, hy2]
      · rintro (rfl | rfl) <;>
          simp [Prod.ext_iff, h1x, h1y, hx1, hx2, hy1, hy2]
    rw [hf]; simp
  · have hf : (plaqLinks p).filter (fun l => incident v l) = ∅ := by
      ext l
      simp only [Finset.mem_filter, plaqLinks, Finset.mem_insert, Finset.mem_singleton,
        incident, mem_linkEnds, linkTarget, Finset.notMem_empty, iff_false]
      rintro ⟨hl, hinc⟩
      rcases hl with rfl | rfl | rfl | rfl
      · simp [linkTarget] at hinc
        rcases hinc with h | h
        · exact hA h
        · exact hB h
      · simp [linkTarget] at hinc
        rcases hinc with h | h
        · exact hB h
        · exact hC h
      · simp [linkTarget] at hinc
        rcases hinc with h | h
        · exact hD h
        · exact hC h
      · simp [linkTarget] at hinc
        rcases hinc with h | h
        · exact hA h
        · exact hD h
    rw [hf]; simp


/-- A plaquette toggle preserves masks. -/
theorem isMask_toggle [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (p : Plaquette Lx Ly) {m : Finset (Link Lx Ly)} (hm : IsMask m) :
    IsMask (toggle p m) :=
  even_incidence_symmDiff hm (plaqLinks_isMask hLx hLy p)

end YangMills
