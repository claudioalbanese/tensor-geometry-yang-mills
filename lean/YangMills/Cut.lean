import Mathlib

/-!
# YangMills.Cut

The finite-dimensional layer of the level cut of a lattice gauge theory on a
block: the data `K(λ) = A + λ B'` of the cut (`Cut`), its spectrum
(`eigs`), its ground energy (`ground`) and its gap (`gap`).

This is the first layer of the formal statement of Theorem 11.1 of
`tensor-geometry-yang-mills.tex`; see `FORMALISATION.md` for the layers and
for what is still missing.
-/

namespace YangMills

open Matrix

/-- A *level cut*: the finite-dimensional data of the Kogut--Susskind
Hamiltonian of the cut, `K(λ) = A + λ B'`, with `A` (electric) and `B'`
(magnetic) self-adjoint on a finite-dimensional real Hilbert space of
dimension `dim ≥ 2`. -/
structure Cut where
  dim : ℕ
  hdim : 2 ≤ dim
  A : Matrix (Fin dim) (Fin dim) ℝ
  B : Matrix (Fin dim) (Fin dim) ℝ
  hA : A.IsHermitian
  hB : B.IsHermitian

namespace Cut

variable (c : Cut)

/-- The Hamiltonian of the cut, `K(λ) = A + λ B'`. -/
def K (lam : ℝ) : Matrix (Fin c.dim) (Fin c.dim) ℝ := c.A + lam • c.B

theorem K_isHermitian (lam : ℝ) : (c.K lam).IsHermitian :=
  c.hA.add (c.hB.smul (isSelfAdjoint_iff.mpr (star_trivial lam)))

/-- The spectrum of `K(λ)` as a function `Fin dim → ℝ` (Mathlib's
`IsHermitian.eigenvalues`). -/
noncomputable def eigs (lam : ℝ) : Fin c.dim → ℝ :=
  (c.K_isHermitian lam).eigenvalues

/-- The ground energy `E₀(λ)`: the least eigenvalue of `K(λ)`. -/
noncomputable def ground (lam : ℝ) : ℝ := sInf (Set.range (c.eigs lam))

/-- The gap `μ(λ)` above the ground state: the least excess of an eigenvalue
over the ground energy (and `0` when the ground state is degenerate). -/
noncomputable def gap (lam : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ j : Fin c.dim, c.ground lam < c.eigs lam j ∧
    d = c.eigs lam j - c.ground lam}

/-! ### The ground energy and the gap are spectral points -/

/-- `E₀(λ)` is at most every eigenvalue. -/
theorem ground_le (lam : ℝ) (j : Fin c.dim) : c.ground lam ≤ c.eigs lam j :=
  csInf_le (Set.finite_range _).bddBelow ⟨j, rfl⟩

/-- `E₀(λ)` is an eigenvalue: it is attained at some `j`. -/
theorem ground_mem (lam : ℝ) : ∃ j : Fin c.dim, c.eigs lam j = c.ground lam := by
  have : Nonempty (Fin c.dim) := ⟨⟨0, by have h := c.hdim; omega⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (c.eigs lam) Finset.univ_nonempty
  refine ⟨j, le_antisymm ?_ (c.ground_le lam j)⟩
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨j', rfl⟩; exact hj j' (Finset.mem_univ _))

/-- The set of positive excesses of the eigenvalues over the ground energy. -/
def excess (lam : ℝ) : Set ℝ :=
  {d : ℝ | ∃ j : Fin c.dim, c.ground lam < c.eigs lam j ∧ d = c.eigs lam j - c.ground lam}

theorem gap_eq_sInf_excess (lam : ℝ) : c.gap lam = sInf (c.excess lam) := rfl

theorem excess_finite (lam : ℝ) : (c.excess lam).Finite := by
  apply (Set.finite_range fun j => c.eigs lam j - c.ground lam).subset
  rintro d ⟨j, -, rfl⟩
  exact ⟨j, rfl⟩

/-- The gap is non-negative. -/
theorem gap_nonneg (lam : ℝ) : 0 ≤ c.gap lam := by
  rw [c.gap_eq_sInf_excess]
  rcases Set.eq_empty_or_nonempty (c.excess lam) with h | ⟨d, hd⟩
  · rw [h, Real.sInf_empty]
  · refine le_csInf ⟨d, hd⟩ ?_
    rintro d ⟨j, hj, rfl⟩
    linarith

/-- The gap is the excess of a genuinely excited eigenvalue. -/
theorem gap_eq_excess (lam : ℝ) (h : ∃ j : Fin c.dim, c.ground lam < c.eigs lam j) :
    ∃ j : Fin c.dim, c.ground lam < c.eigs lam j ∧ c.gap lam = c.eigs lam j - c.ground lam := by
  obtain ⟨j, hj⟩ := h
  have hne : (Finset.univ.filter (fun j : Fin c.dim => c.ground lam < c.eigs lam j)).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨j₀, hj₀, hmin⟩ :=
    Finset.exists_min_image _ (fun j : Fin c.dim => c.eigs lam j - c.ground lam) hne
  have hlt : c.ground lam < c.eigs lam j₀ := (Finset.mem_filter.mp hj₀).2
  have hmem : c.eigs lam j₀ - c.ground lam ∈ c.excess lam := ⟨j₀, hlt, rfl⟩
  refine ⟨j₀, hlt, le_antisymm ?_ ?_⟩
  · rw [c.gap_eq_sInf_excess]
    exact csInf_le (c.excess_finite lam).bddBelow hmem
  · rw [c.gap_eq_sInf_excess]
    refine le_csInf ⟨_, hmem⟩ ?_
    rintro d ⟨j', hj', rfl⟩
    exact hmin j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)

/-- `μ(λ) = 0` exactly when no eigenvalue rises above the ground energy, that
is when the ground state is degenerate. -/
theorem gap_eq_zero_iff (lam : ℝ) :
    c.gap lam = 0 ↔ ∀ j : Fin c.dim, c.eigs lam j = c.ground lam := by
  constructor
  · intro h j
    by_contra hj
    have hlt : c.ground lam < c.eigs lam j := lt_of_le_of_ne (c.ground_le lam j) (Ne.symm hj)
    obtain ⟨j₀, hlt₀, hj₀⟩ := c.gap_eq_excess lam ⟨j, hlt⟩
    rw [h] at hj₀
    linarith
  · intro h
    rw [c.gap_eq_sInf_excess]
    have hempty : c.excess lam = ∅ := by
      ext d
      constructor
      · rintro ⟨j, hj, -⟩
        exact absurd (h j) (ne_of_gt hj)
      · intro hd
        simp at hd
    rw [hempty, Real.sInf_empty]

/-- The gap is positive as soon as some eigenvalue lies strictly above the
ground energy, that is when the ground state is simple. -/
theorem gap_pos_of_exists_gt (lam : ℝ) (h : ∃ j : Fin c.dim, c.ground lam < c.eigs lam j) :
    0 < c.gap lam := by
  obtain ⟨j₀, hlt₀, hj₀⟩ := c.gap_eq_excess lam h
  rw [hj₀]
  linarith

end Cut

end YangMills
