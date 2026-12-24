import Mathlib
import YangMills.LevelCut

/-!
# YangMills.CutSub

The level cut `lev ≤ L` as an honest finite-dimensional Hilbert subspace of
`Fin n → ℝ`, the compression `P B P` of a symmetric operator to that subspace,
and the existence of an eigenvector of the compressed operator supported in the
cut (the Rayleigh infimum over the cut is attained).

## Main results

* `cutSub`: the coordinate subspace of the level cut `lev ≤ L`.
* `mem_cutSub`: membership in `cutSub`.
* `cutSub_invariant`: the compressed matrix `P B P` preserves the cut subspace.
* `cutSub_exists_eigenvector`: if the cut is nonempty, then the compressed
  symmetric matrix has an eigenvector supported in the cut.
-/

namespace YangMills

open Matrix
open Finset
open scoped Matrix RealInnerProductSpace

variable {n : ℕ}

/-- The coordinate subspace of the level cut `lev ≤ L`: vectors vanishing above
level `L`. -/
def cutSub (lev : Fin n → ℕ) (L : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ i, L < lev i → v i = 0}
  add_mem' {u v} hu hv i hi := by simp [hu i hi, hv i hi]
  zero_mem' i _ := rfl
  smul_mem' c {v} hv i hi := by simp [hv i hi]

theorem mem_cutSub {lev : Fin n → ℕ} {L : ℕ} {v : Fin n → ℝ} :
    v ∈ cutSub lev L ↔ ∀ i, L < lev i → v i = 0 := Iff.rfl

/-- Entrywise formula for `Matrix.mulVec` as a `Finset` sum. -/
private theorem mulVec_apply_sum {m k : Type*} [Fintype k]
    (N : Matrix m k ℝ) (u : k → ℝ) (i : m) :
    (N *ᵥ u) i = ∑ j : k, N i j * u j := by
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row_apply]

/-- The compressed matrix `P B P` preserves the cut subspace. -/
theorem cutSub_invariant (B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ) (L : ℕ)
    {v : Fin n → ℝ} (hv : v ∈ cutSub lev L) :
    (levProj lev L * B * levProj lev L) *ᵥ v ∈ cutSub lev L := by
  rw [mem_cutSub] at hv
  rw [mem_cutSub]
  intro i hi
  have hnot : ¬ lev i ≤ L := by omega
  rw [mulVec_apply_sum]
  refine Finset.sum_eq_zero ?_
  intro j _
  by_cases hj : lev j ≤ L
  · rw [cutEntry_of_not_le_left lev L B i j hnot, zero_mul]
  · rw [hv j (by omega), mul_zero]

/-- **The cut subspace has an eigenvector of the compressed operator**: if some
index lies in the cut (`L ≥ lev i` for some `i`), then the compressed symmetric
matrix has an eigenvector supported in the cut — the Rayleigh infimum over the
cut subspace is attained. -/
theorem cutSub_exists_eigenvector (B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ) (L : ℕ)
    (hsym : ∀ i j, B i j = B j i) (hne : ∃ i, lev i ≤ L) :
    ∃ (v : Fin n → ℝ) (mu : ℝ), v ≠ 0 ∧ v ∈ cutSub lev L ∧
      (levProj lev L * B * levProj lev L) *ᵥ v = mu • v := by
  classical
  -- the compressed matrix
  let M : Matrix (Fin n) (Fin n) ℝ := levProj lev L * B * levProj lev L
  have hMsym : ∀ i j, M i j = M j i := by
    intro i j
    have hcut : ∀ i j, M i j =
        (if lev i ≤ L then (1 : ℝ) else 0) * B i j * (if lev j ≤ L then (1 : ℝ) else 0) :=
      fun i j => cutEntry lev L B i j
    rw [hcut i j, hcut j i, hsym i j]
    ring
  -- the indices inside the cut: the compressed matrix becomes a symmetric
  -- matrix on the subtype `S`
  let S := {i : Fin n // lev i ≤ L}
  let A : Matrix S S ℝ := fun i j => M i.1 j.1
  have hAherm : A.IsHermitian := by
    refine Matrix.IsHermitian.ext ?_
    intro i j
    simp only [A, star_trivial]
    exact hMsym j.1 i.1
  obtain ⟨i₀, hi₀⟩ := hne
  let j₀ : S := ⟨i₀, hi₀⟩
  -- an eigenvector of `A` from the spectral theorem
  let w : S → ℝ := (hAherm.eigenvectorBasis j₀).ofLp
  have hAeig : A *ᵥ w = hAherm.eigenvalues j₀ • w := by
    simpa [w] using hAherm.mulVec_eigenvectorBasis j₀
  have hwne : w ≠ 0 := by
    intro h0
    have hof : (hAherm.eigenvectorBasis j₀).ofLp = 0 := by simpa [w] using h0
    have hzero : hAherm.eigenvectorBasis j₀ = 0 :=
      (WithLp.ofLp_eq_zero (2 : ENNReal)).mp hof
    have hnorm := OrthonormalBasis.norm_eq_one hAherm.eigenvectorBasis j₀
    rw [hzero, norm_zero] at hnorm
    simp at hnorm
  -- extend a vector on the cut by zero
  let v : Fin n → ℝ := fun i => if h : lev i ≤ L then w ⟨i, h⟩ else 0
  have hv_eq : ∀ i (h : lev i ≤ L), v i = w ⟨i, h⟩ := by
    intro i h
    simp [v, h]
  have hv_off : ∀ i, ¬ lev i ≤ L → v i = 0 := by
    intro i h
    simp [v, h]
  refine ⟨v, hAherm.eigenvalues j₀, ?_, ?_, ?_⟩
  · -- `v ≠ 0`
    intro hzero
    apply hwne
    funext s
    have h1 : v s.1 = 0 := by rw [hzero]; rfl
    rw [hv_eq s.1 s.2] at h1
    simpa using h1
  · -- `v` vanishes above the cut
    rw [mem_cutSub]
    intro i hi
    exact hv_off i (by omega)
  · -- the eigenvector equation, verified indexwise
    funext i
    change (M *ᵥ v) i = (hAherm.eigenvalues j₀ • v) i
    by_cases h : lev i ≤ L
    · -- inside the cut: reduce to the eigenvector equation for `A`
      have hmul : (M *ᵥ v) i = (A *ᵥ w) ⟨i, h⟩ := by
        rw [mulVec_apply_sum M v i, mulVec_apply_sum A w ⟨i, h⟩]
        have hfilt : (∑ j : Fin n, M i j * v j)
            = ∑ j ∈ Finset.univ.filter (fun j : Fin n => lev j ≤ L), M i j * v j := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro j _ hj
          have hnot : ¬ lev j ≤ L := by
            intro hle
            exact hj (by simp [hle])
          rw [hv_off j hnot, mul_zero]
        rw [hfilt]
        have hmem : ∀ j : Fin n,
            j ∈ Finset.univ.filter (fun j : Fin n => lev j ≤ L) ↔ lev j ≤ L := by
          intro j; simp
        rw [Finset.sum_subtype _ hmem (fun j => M i j * v j)]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        simp only [A]
        rw [hv_eq s.1 s.2]
      rw [hmul, hAeig]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hv_eq i h]
    · -- outside the cut: both sides vanish
      have hrow : ∀ j, M i j = 0 := fun j => cutEntry_of_not_le_left lev L B i j h
      rw [mulVec_apply_sum M v i]
      have hsum : (∑ j : Fin n, M i j * v j) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [hrow j, zero_mul]
      rw [hsum, Pi.smul_apply, smul_eq_mul, hv_off i h, mul_zero]

end YangMills
