import Mathlib
import YangMills.Growth
import YangMills.Branch

/-!
# The variational principle at the branch

`YangMills.Branch` shows that the series eigenpair `(E(λ), V(λ))` is the least
eigenpair of `A + λ B`.  Here that becomes a statement about *all* vectors: for
a symmetric `B` the matrix `M = A + λB` is Hermitian, and `N = M - E(λ)` has
nonnegative eigenvalues (every eigenpair of `M` has energy at least `E(λ)`),
hence `N` is positive semidefinite, hence

  `E(λ) ‖v‖² ≤ q(v) = ∑ i, a i (v i)² + λ ∑ i ∑ x, B i x v i v x`

for every vector `v`, with equality at the branch vector `V(λ)`: the branch
energy is the minimum of the Rayleigh quotient, as a ground-state energy
should be.

## Main results

* `branchMat` : the matrix `A + λ B` of the model.
* `mulVec_eq_zero_of_posSemidef` : a vector on which the quadratic form of a
  positive semidefinite matrix vanishes lies in its kernel.
* `branchMat_sub_posSemidef` : `A + λB - E(λ)` is positive semidefinite.
* `rayleigh_min` : `E(λ) ‖v‖² ≤ q(v)` for every `v`.
* `rayleigh_min_div` : `E(λ) ≤ q(v) / ‖v‖²` for every nonzero `v`.
* `rayleigh_attained` : the bound is attained at `V(λ)`.
* `rayleigh_eq_iff` : equality holds exactly at the multiples of `V(λ)`.
* `cut_rayleigh_min` : the cut energy is the minimum of the *full* quadratic
  form over the vectors supported on the levels `≤ L`.
* `branch_energy_le_vacuum` : testing against the vacuum, `E(λ) ≤ e₀ + λ B_{i₀i₀}`.
* `branch_energy_lipschitz` : `E` is Lipschitz in `λ` with constant `β`.
* `quadForm_eigenbasis` : the quadratic form of a Hermitian matrix in its
  eigenbasis, `v ⬝ᵥ N v = ∑ j, μ_j (⟪b_j, v⟫)²`.
* `rayleigh_gap_form` : the **quantitative variational gap** — on the
  orthocomplement of `V(λ)` the form of `A + λB - E(λ)` is at least
  `7δ/16 ‖w‖²`; `rayleigh_lt_of_not_mem` : strict inequality off the branch.
* `rayleigh_gap_div` : the gap in quotient form: every nonzero vector orthogonal
  to the branch vector has Rayleigh quotient at least `E(λ) + 7δ/16`.
* `rayleigh_gap_proj` : the gap off the branch line: decomposing
  `v = w + c V(λ)` with `w ⊥ V(λ)`, the quadratic form exceeds `E(λ) ‖v‖²`
  by at least `(7δ/16) ‖w‖²`.
-/

namespace YangMills

open Finset
open scoped Matrix RealInnerProductSpace

variable {n : ℕ}

/-- The real matrix `A + λ B` of the model, `A = diagonal a`. -/
noncomputable def branchMat (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal a + lam • B

/-- Entrywise form of the matrix-vector product of `branchMat`. -/
theorem branchMat_mulVec (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (v : Fin n → ℝ) (i : Fin n) :
    (branchMat a B lam *ᵥ v) i = a i * v i + lam * ∑ x, B i x * v x := by
  rw [Matrix.mulVec_apply_eq_sum]
  have h1 : ∀ j : Fin n,
      branchMat a B lam i j * v j
        = (if i = j then a i else 0) * v j + lam * (B i j * v j) := by
    intro j
    simp only [branchMat, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hji : i ≠ j := Ne.symm hj
    simp [hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The quadratic form of `branchMat` is `∑ a i (v i)² + λ ∑ i ∑ x, B i x v i v x`. -/
theorem branchMat_quad (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (v : Fin n → ℝ) :
    v ⬝ᵥ (branchMat a B lam *ᵥ v)
      = ∑ i, a i * v i ^ 2 + lam * ∑ i, ∑ x, B i x * v i * v x := by
  rw [dotProduct]
  simp only [branchMat_mulVec]
  have hterm : ∀ i : Fin n, v i * (a i * v i + lam * ∑ x, B i x * v x)
      = a i * v i ^ 2 + lam * (v i * ∑ x, B i x * v x) := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
  have h2 : ∑ i : Fin n, lam * (v i * ∑ x, B i x * v x)
      = lam * ∑ i : Fin n, ∑ x, B i x * v i * v x := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [h2]

/-- `branchMat` is Hermitian when `B` is symmetric. -/
theorem branchMat_isHermitian (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (hsym : ∀ i j, B i j = B j i) : (branchMat a B lam).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, branchMat, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
  rw [hsym j i]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- **The kernel of a positive semidefinite matrix.**  If the quadratic form of
a positive semidefinite matrix vanishes at `v`, then `v` lies in its kernel:
`t ↦ (v + t w) ⬝ᵥ N (v + t w)` is nonnegative, vanishes at `t = 0`, hence has
zero derivative there, i.e. `w ⬝ᵥ (N *ᵥ v) = 0` for every `w`. -/
theorem mulVec_eq_zero_of_posSemidef (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : N.PosSemidef) (v : Fin n → ℝ) (h0 : v ⬝ᵥ (N *ᵥ v) = 0) :
    N *ᵥ v = 0 := by
  classical
  have hstar : ∀ x : Fin n → ℝ, star x = x := fun x => by funext i; simp
  have hsymm : ∀ i j : Fin n, N i j = N j i := by
    intro i j
    have h := congrFun (congrFun hN.1 i) j
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hNt : Nᵀ = N := by
    ext i j
    simp only [Matrix.transpose_apply]
    exact (hsymm i j).symm
  have hsym : ∀ x y : Fin n → ℝ, x ⬝ᵥ (N *ᵥ y) = y ⬝ᵥ (N *ᵥ x) := by
    intro x y
    have h := Matrix.dotProduct_transpose_mulVec N x y
    rwa [hNt] at h
  have hquad : ∀ (w : Fin n → ℝ) (t : ℝ),
      (v + t • w) ⬝ᵥ (N *ᵥ (v + t • w))
        = v ⬝ᵥ (N *ᵥ v) + 2 * t * (w ⬝ᵥ (N *ᵥ v)) + t ^ 2 * (w ⬝ᵥ (N *ᵥ w)) := by
    intro w t
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hsym v w]
    ring
  have hnonneg : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ (N *ᵥ v) := by
    intro w
    by_contra hlt
    push Not at hlt
    set c : ℝ := w ⬝ᵥ (N *ᵥ v) with hc
    set d : ℝ := w ⬝ᵥ (N *ᵥ w) with hd
    have hd0 : 0 ≤ d := by
      have h := hN.dotProduct_mulVec_nonneg w
      rw [hstar w] at h
      exact h
    have hdm : 0 < d + 1 := by linarith
    set t : ℝ := -c / (d + 1) with ht
    have htpos : 0 < t := div_pos (by linarith) hdm
    have hq := hN.dotProduct_mulVec_nonneg (v + t • w)
    rw [hstar (v + t • w), hquad w t, h0, zero_add] at hq
    have hval : 2 * t * c + t ^ 2 * d = t * c * (d + 2) / (d + 1) := by
      rw [ht]
      field_simp
      ring
    have hneg : 2 * t * c + t ^ 2 * d < 0 := by
      rw [hval]
      have htc : t * c < 0 := mul_neg_of_pos_of_neg htpos hlt
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos htc (by linarith)) hdm
    linarith
  have hzero : ∀ w : Fin n → ℝ, w ⬝ᵥ (N *ᵥ v) = 0 := by
    intro w
    have h1 := hnonneg w
    have h2 := hnonneg (-w)
    rw [neg_dotProduct] at h2
    linarith
  have hvv : (N *ᵥ v) ⬝ᵥ (N *ᵥ v) = 0 := hzero (N *ᵥ v)
  have hsum : ∑ i, (N *ᵥ v) i ^ 2 = 0 := by
    simpa [dotProduct, sq] using hvv
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg ((N *ᵥ v) j))).mp hsum i (Finset.mem_univ i)
  simpa using hi

/-- **The shifted matrix is positive semidefinite.**  With `M = A + λB`, the
matrix `M - E(λ)` is Hermitian, and every one of its eigenvalues is
nonnegative: an eigenvector `w` of `M - E(λ)` at `e' - E(λ)` is an eigenvector of
`M` at `e'`, and `e' ≥ E(λ)` because the branch is the least eigenvalue. -/
theorem branchMat_sub_posSemidef (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i j, B i j = B j i) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) :
    (branchMat a B lam - (∑' k, pertE a B i0 e0 k * lam ^ k) •
      (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  classical
  set E : ℝ := ∑' k, pertE a B i0 e0 k * lam ^ k with hE
  set M : Matrix (Fin n) (Fin n) ℝ := branchMat a B lam with hMdef
  have hM : M.IsHermitian := branchMat_isHermitian a B lam hsym
  set N : Matrix (Fin n) (Fin n) ℝ := M - E • (1 : Matrix (Fin n) (Fin n) ℝ) with hNdef
  have hN : N.IsHermitian := by
    have h1 : (E • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
      (Matrix.isHermitian_one (n := Fin n) (α := ℝ)).smul (IsSelfAdjoint.all E)
    exact hM.sub h1
  have hev : ∀ j, 0 ≤ hN.eigenvalues j := by
    intro j
    set w : Fin n → ℝ := ⇑(hN.eigenvectorBasis j) with hw
    have hwne : w ≠ 0 := by
      intro h0
      have hb : hN.eigenvectorBasis j = 0 := by
        simpa [hw] using h0
      have h1 := hN.eigenvectorBasis.orthonormal.1 j
      rw [hb] at h1
      simp at h1
    have hmul := hN.mulVec_eigenvectorBasis j
    have hMeq : ∀ i, a i * w i + lam * ∑ x, B i x * w x
        = (E + hN.eigenvalues j) * w i := by
      intro i
      have h := congrFun hmul i
      have hsub : (N *ᵥ w) i = (M *ᵥ w) i - E * w i := by
        rw [hNdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsub] at h
      have h2 : (M *ᵥ w) i - E * w i = (hN.eigenvalues j) * w i := by
        simpa using h
      rw [hMdef, branchMat_mulVec] at h2
      linarith
    have hleast := eigen_branch_is_least a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam hlam
      (E + hN.eigenvalues j) w hwne hMeq
    linarith
  exact hN.posSemidef_iff_eigenvalues_nonneg.mpr hev

/-- **The variational bound at the branch.**  For a symmetric `B` with row `ℓ¹`
norms at most `β` and `16 β |λ| ≤ δ`, the branch energy `E(λ)` satisfies
`E(λ) ‖v‖² ≤ ⟨v, (A + λB) v⟩` for *every* vector `v`. -/
theorem rayleigh_min (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i j, B i j = B j i) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) (v : Fin n → ℝ) :
    (∑' k, pertE a B i0 e0 k * lam ^ k) * (∑ i, v i ^ 2)
      ≤ ∑ i, a i * v i ^ 2 + lam * ∑ i, ∑ x, B i x * v i * v x := by
  classical
  set E : ℝ := ∑' k, pertE a B i0 e0 k * lam ^ k with hE
  set M : Matrix (Fin n) (Fin n) ℝ := branchMat a B lam with hMdef
  set N : Matrix (Fin n) (Fin n) ℝ := M - E • (1 : Matrix (Fin n) (Fin n) ℝ) with hNdef
  have hpsd : N.PosSemidef :=
    branchMat_sub_posSemidef a B i0 e0 δ β ha0 hδ hgap hβ0 hβ hsym lam hlam
  have hnn := hpsd.dotProduct_mulVec_nonneg v
  have hstar : star v = v := by
    funext i
    simp
  rw [hstar] at hnn
  have hexp : v ⬝ᵥ (N *ᵥ v) = v ⬝ᵥ (M *ᵥ v) - E * ∑ i, v i ^ 2 := by
    rw [hNdef, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec]
    simp [smul_eq_mul, dotProduct, sq]
  rw [hexp] at hnn
  have hq : v ⬝ᵥ (M *ᵥ v) = ∑ i, a i * v i ^ 2 + lam * ∑ i, ∑ x, B i x * v i * v x := by
    rw [hMdef]
    exact branchMat_quad a B lam v
  rw [← hq]
  linarith


/-- **The variational bound, in quotient form.**  For every nonzero vector `v` the
branch energy is at most the Rayleigh quotient of `v`. -/
theorem rayleigh_min_div (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i j, B i j = B j i) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) (v : Fin n → ℝ) (hv : v ≠ 0) :
    (∑' k, pertE a B i0 e0 k * lam ^ k)
      ≤ (∑ i, a i * v i ^ 2 + lam * ∑ i, ∑ x, B i x * v i * v x) / (∑ i, v i ^ 2) := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < ∑ i, v i ^ 2 := by
    refine Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, Finset.mem_univ i, ?_⟩
    have := mul_self_pos.mpr hi
    simpa [sq] using this
  rw [le_div_iff₀ hpos]
  exact rayleigh_min a B i0 e0 δ β ha0 hδ hgap hβ0 hβ hsym lam hlam v

/-- **The bound is attained.**  The series vector `V(λ)` is nonzero and its
Rayleigh quotient equals `E(λ)`. -/
theorem rayleigh_attained (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ) (hlam : 16 * β * |lam| ≤ δ) :
    (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2) ≠ 0 ∧
      (∑' k, pertE a B i0 e0 k * lam ^ k)
        = (∑ i, a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2
            + lam * ∑ i, ∑ x, B i x * (∑' k, pertV a B i0 e0 k i * lam ^ k)
                * (∑' k, pertV a B i0 e0 k x * lam ^ k))
          / (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2) := by
  have hgap' : ∀ i, i ≠ i0 → δ ≤ |a i - e0| := by
    intro i hi
    have h := hgap i hi
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a i - e0)]
    linarith
  have h4 : 4 * β * |lam| < δ := by
    have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
    nlinarith
  have hN := pertV_norm_ne a B i0 e0 δ β hδ hgap' hβ0 hβ lam hlam
  exact ⟨hN, tsum_eigen_rayleigh_div a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam h4 hN⟩

/-- **The minimiser is the branch, up to scale.**  Equality in the variational
bound `E(λ) ‖v‖² ≤ q(v)` holds exactly at the multiples of the series vector
`V(λ)`: the difference matrix `N = A + λB - E(λ)` is positive semidefinite, so
a vanishing quadratic form puts `v` in the kernel of `N`, i.e. makes `v` an
eigenvector at `E(λ)`, and the branch is simple. -/
theorem rayleigh_eq_iff (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i j, B i j = B j i) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) (v : Fin n → ℝ) :
    ((∑' k, pertE a B i0 e0 k * lam ^ k) * (∑ i, v i ^ 2)
        = ∑ i, a i * v i ^ 2 + lam * ∑ i, ∑ x, B i x * v i * v x)
      ↔ ∃ c : ℝ, v = c • (fun i => ∑' k, pertV a B i0 e0 k i * lam ^ k) := by
  have hgap' : ∀ i, i ≠ i0 → δ ≤ |a i - e0| := by
    intro i hi
    have h := hgap i hi
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a i - e0)]
    linarith
  have h4 : 4 * β * |lam| < δ := by
    have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
    nlinarith
  constructor
  · intro heq
    set E : ℝ := ∑' k, pertE a B i0 e0 k * lam ^ k with hE
    set N : Matrix (Fin n) (Fin n) ℝ :=
      branchMat a B lam - E • (1 : Matrix (Fin n) (Fin n) ℝ) with hNdef
    have hpsd : N.PosSemidef :=
      branchMat_sub_posSemidef a B i0 e0 δ β ha0 hδ hgap hβ0 hβ hsym lam hlam
    have hexp : v ⬝ᵥ (N *ᵥ v)
        = (∑ i, a i * v i ^ 2 + lam * ∑ i, ∑ x, B i x * v i * v x)
          - E * (∑ i, v i ^ 2) := by
      rw [hNdef, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.one_mulVec, branchMat_quad]
      simp [smul_eq_mul, dotProduct, sq]
    have hzero : v ⬝ᵥ (N *ᵥ v) = 0 := by
      rw [hexp]
      linarith
    have hNv : N *ᵥ v = 0 := mulVec_eq_zero_of_posSemidef N hpsd v hzero
    have hMv : ∀ i, a i * v i + lam * ∑ x, B i x * v x = E * v i := by
      intro i
      have h := congrFun hNv i
      have hsub : (N *ᵥ v) i = (branchMat a B lam *ᵥ v) i - E * v i := by
        rw [hNdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsub, branchMat_mulVec] at h
      simp only [Pi.zero_apply] at h
      linarith
    by_cases hv : v = 0
    · exact ⟨0, by rw [hv]; simp⟩
    · set V : Fin n → ℝ := fun i => ∑' k, pertV a B i0 e0 k i * lam ^ k with hV
      have hVne : V ≠ 0 := by
        intro hV0
        apply pertV_norm_ne a B i0 e0 δ β hδ hgap' hβ0 hβ lam hlam
        have hsum0 : ∑ i, V i ^ 2 = 0 := by
          rw [hV0]
          simp
        simpa [hV] using hsum0
      have hVeq : ∀ i, a i * V i + lam * ∑ x, B i x * V x = E * V i := by
        intro i
        exact (tsum_eigen_equation a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam h4 i).symm
      obtain ⟨c, hc⟩ := eigen_branch_simple a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam hlam
        V v hVne hv hVeq hMv
      exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    set V : Fin n → ℝ := fun i => ∑' k, pertV a B i0 e0 k i * lam ^ k with hV
    have hray := tsum_eigen_rayleigh a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam h4
    have hsc1 : ∑ i, (c * V i) ^ 2 = c ^ 2 * ∑ i, V i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hsc2 : ∑ i, a i * (c * V i) ^ 2 = c ^ 2 * ∑ i, a i * V i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hsc3 : ∑ i, ∑ x, B i x * (c * V i) * (c * V x)
        = c ^ 2 * ∑ i, ∑ x, B i x * V i * V x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hsc1, hsc2, hsc3]
    calc (∑' k, pertE a B i0 e0 k * lam ^ k) * (c ^ 2 * ∑ i, V i ^ 2)
        = c ^ 2 * ((∑' k, pertE a B i0 e0 k * lam ^ k) * (∑ i, V i ^ 2)) := by ring
      _ = c ^ 2 * (∑ i, a i * V i ^ 2
            + lam * ∑ i, ∑ x, B i x * V i * V x) := by rw [hray]
      _ = c ^ 2 * ∑ i, a i * V i ^ 2
            + lam * (c ^ 2 * ∑ i, ∑ x, B i x * V i * V x) := by ring

/-- **The cut energy is the minimum of the full form on the cut subspace.**  If
`v` is supported on the levels `≤ L`, the full quadratic form of `B` at `v`
bounds the cut energy from below. -/
theorem cut_rayleigh_min (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (lev : Fin n → ℕ) (L : ℕ) (i0 : Fin n) (e0 δ β : ℝ) (ha0 : a i0 = e0)
    (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i j, B i j = B j i) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) (v : Fin n → ℝ) (hsupp : ∀ i, L < lev i → v i = 0) :
    (∑' k, pertE a (levProj lev L * B * levProj lev L) i0 e0 k * lam ^ k)
        * (∑ i, v i ^ 2)
      ≤ ∑ i, a i * v i ^ 2 + lam * ∑ i, ∑ x, B i x * v i * v x := by
  have hmin := rayleigh_min a (levProj lev L * B * levProj lev L) i0 e0 δ β ha0 hδ
    hgap hβ0 (fun i => le_trans (compress_row_le B lev L i) (hβ i))
    (fun i j => compress_symm B lev L hsym i j) lam hlam v
  have hcut : ∑ i, ∑ x, (levProj lev L * B * levProj lev L) i x * v i * v x
      = ∑ i, ∑ x, B i x * v i * v x := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => ?_))
    by_cases hi : lev i ≤ L
    · by_cases hx : lev x ≤ L
      · rw [cutEntry_of_le lev L B i x hi hx]
      · have hvx : v x = 0 := hsupp x (by omega)
        rw [cutEntry_of_not_le_right lev L B i x hx, hvx]
        ring
    · have hvi : v i = 0 := hsupp i (by omega)
      rw [cutEntry_of_not_le_left lev L B i x hi, hvi]
      ring
  rw [← hcut]
  exact hmin

/-- **Testing the variational bound against the vacuum**: taking `v` to be the
indicator of `i₀` gives `E(λ) ≤ e₀ + λ B_{i₀i₀}`. -/
theorem branch_energy_le_vacuum (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i j, B i j = B j i) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) :
    (∑' k, pertE a B i0 e0 k * lam ^ k) ≤ e0 + lam * B i0 i0 := by
  set u : Fin n → ℝ := fun i => if i = i0 then (1 : ℝ) else 0 with hu
  have hne : u ≠ 0 := by
    intro h
    have h0 := congrFun h i0
    simp [hu] at h0
  have hdiv := rayleigh_min_div a B i0 e0 δ β ha0 hδ hgap hβ0 hβ hsym lam hlam u hne
  have hn : ∑ i, u i ^ 2 = 1 := by
    rw [Finset.sum_eq_single i0]
    · simp [hu]
    · intro i _ hi
      simp [hu, hi]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  have ha : ∑ i, a i * u i ^ 2 = e0 := by
    rw [Finset.sum_eq_single i0]
    · simp [hu, ha0]
    · intro i _ hi
      simp [hu, hi]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  have hb : ∑ i, ∑ x, B i x * u i * u x = B i0 i0 := by
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single i0]
      · simp [hu]
      · intro x _ hx
        simp [hu, hx]
      · intro h
        exact absurd (Finset.mem_univ i0) h
    · intro i _ hi
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp [hu, hi]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  rw [hn, ha, hb, div_one] at hdiv
  exact hdiv

/-- **The branch energy is Lipschitz in `λ`** with constant `β`: the Rayleigh
principle applied at `λ' ` to the vector `V(λ)` gives
`E(λ') ≤ E(λ) + β |λ - λ'|`, and symmetrically. -/
theorem branch_energy_lipschitz (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i j, B i j = B j i)
    (lam lam' : ℝ) (hlam : 16 * β * |lam| ≤ δ) (hlam' : 16 * β * |lam'| ≤ δ) :
    |(∑' k, pertE a B i0 e0 k * lam ^ k) - (∑' k, pertE a B i0 e0 k * lam' ^ k)|
      ≤ β * |lam - lam'| := by
  have hgap' : ∀ i, i ≠ i0 → δ ≤ |a i - e0| := by
    intro i hi
    have h := hgap i hi
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a i - e0)]
    linarith
  have key : ∀ l1 l2 : ℝ, 16 * β * |l1| ≤ δ → 16 * β * |l2| ≤ δ →
      (∑' k, pertE a B i0 e0 k * l2 ^ k)
        ≤ (∑' k, pertE a B i0 e0 k * l1 ^ k) + β * |l1 - l2| := by
    intro l1 l2 hl1 hl2
    have h4 : 4 * β * |l1| < δ := by
      have h0 : 0 ≤ β * |l1| := mul_nonneg hβ0 (abs_nonneg l1)
      nlinarith
    let V : Fin n → ℝ := fun i => ∑' k, pertV a B i0 e0 k i * l1 ^ k
    have hVne : (∑ i, V i ^ 2) ≠ 0 :=
      pertV_norm_ne a B i0 e0 δ β hδ hgap' hβ0 hβ l1 hl1
    have hVpos : 0 < ∑ i, V i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg (V i))) (Ne.symm hVne)
    have hmin := rayleigh_min a B i0 e0 δ β ha0 hδ hgap hβ0 hβ hsym l2 hl2 V
    have hray := tsum_eigen_rayleigh a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ l1 h4
    have hquad := quad_form_bound B V β hsym hβ
    have hsplit : ∑ i, a i * V i ^ 2 + l2 * ∑ i, ∑ x, B i x * V i * V x
        = (∑ i, a i * V i ^ 2 + l1 * ∑ i, ∑ x, B i x * V i * V x)
          + (l2 - l1) * ∑ i, ∑ x, B i x * V i * V x := by ring
    rw [hsplit] at hmin
    have hlin : (l2 - l1) * ∑ i, ∑ x, B i x * V i * V x
        ≤ |l1 - l2| * (β * ∑ i, V i ^ 2) := by
      calc (l2 - l1) * ∑ i, ∑ x, B i x * V i * V x
          ≤ |(l2 - l1) * ∑ i, ∑ x, B i x * V i * V x| := le_abs_self _
        _ = |l1 - l2| * |∑ i, ∑ x, B i x * V i * V x| := by
            rw [abs_mul, abs_sub_comm l2 l1]
        _ ≤ |l1 - l2| * (β * ∑ i, V i ^ 2) :=
            mul_le_mul_of_nonneg_left hquad (abs_nonneg _)
    have hmain : (∑' k, pertE a B i0 e0 k * l2 ^ k) * (∑ i, V i ^ 2)
        ≤ ((∑' k, pertE a B i0 e0 k * l1 ^ k) + β * |l1 - l2|) * (∑ i, V i ^ 2) := by
      rw [add_mul]
      calc (∑' k, pertE a B i0 e0 k * l2 ^ k) * (∑ i, V i ^ 2)
          ≤ (∑ i, a i * V i ^ 2 + l1 * ∑ i, ∑ x, B i x * V i * V x)
            + (l2 - l1) * ∑ i, ∑ x, B i x * V i * V x := hmin
        _ = (∑' k, pertE a B i0 e0 k * l1 ^ k) * (∑ i, V i ^ 2)
            + (l2 - l1) * ∑ i, ∑ x, B i x * V i * V x := by rw [← hray]
        _ ≤ (∑' k, pertE a B i0 e0 k * l1 ^ k) * (∑ i, V i ^ 2)
            + β * |l1 - l2| * (∑ i, V i ^ 2) := by linarith [hlin]
        _ = (∑' k, pertE a B i0 e0 k * l1 ^ k) * (∑ i, V i ^ 2)
            + β * |l1 - l2| * (∑ i, V i ^ 2) := rfl
    exact le_of_mul_le_mul_right hmain hVpos
  have h1 := key lam lam' hlam hlam'
  have h2 := key lam' lam hlam' hlam
  rw [abs_sub_comm lam' lam] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The Euclidean inner product of two vectors is the sum of the coordinate
products. -/
theorem euc_inner_eq_sum (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = ∑ i, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [star_trivial]
  ring

/-- The squared Euclidean norm is the sum of the squares. -/
theorem euc_norm_sq (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]
  exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])


/-- The linear map of a real matrix on `EuclideanSpace ℝ n`. -/
noncomputable def eucLin (N : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (N *ᵥ (WithLp.ofLp x))
  map_add' x y := by
    simp [Matrix.mulVec_add]
  map_smul' r x := by
    simp [Matrix.mulVec_smul]

theorem eucLin_apply (N : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (eucLin N x) i = (N *ᵥ (WithLp.ofLp x)) i := rfl

/-- **The quadratic form in the eigenbasis.** -/
theorem quadForm_eigenbasis (N : Matrix (Fin n) (Fin n) ℝ) (hN : N.IsHermitian)
    (v : Fin n → ℝ) :
    v ⬝ᵥ (N *ᵥ v)
      = ∑ j, hN.eigenvalues j
          * (∑ i, (⇑(hN.eigenvectorBasis j) : Fin n → ℝ) i * v i) ^ 2 := by
  classical
  set b := hN.eigenvectorBasis with hb
  set vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v with hvE
  set c : Fin n → ℝ := fun j => ⟪b j, vE⟫ with hc
  have hrepr : vE = ∑ j, c j • b j := (b.sum_repr' vE).symm
  have hc_eq : ∀ j, c j = ∑ i, (⇑(b j) : Fin n → ℝ) i * v i := by
    intro j
    rw [hc]
    simp only
    rw [euc_inner_eq_sum]
  have h1 : v ⬝ᵥ (N *ᵥ v) = ⟪vE, eucLin N vE⟫ := by
    rw [euc_inner_eq_sum]
    simp only [hvE, eucLin_apply, WithLp.ofLp_toLp]
    simp [dotProduct]
  rw [h1]
  have hTb : ∀ j, eucLin N (b j) = hN.eigenvalues j • b j := by
    intro j
    have h := hN.mulVec_eigenvectorBasis j
    ext i
    have h1 : (eucLin N (b j)) i = (N *ᵥ (⇑(hN.eigenvectorBasis j) : Fin n → ℝ)) i := by
      simp only [eucLin_apply]
      rw [hb]
    have h2 : (hN.eigenvalues j • b j) i
        = hN.eigenvalues j * (⇑(hN.eigenvectorBasis j) : Fin n → ℝ) i := by
      rw [hb]
      simp
    rw [h1, h2, h]
    simp
  have hT : eucLin N vE = ∑ j, (hN.eigenvalues j * c j) • b j := by
    conv_lhs => rw [hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, hTb j, smul_smul, mul_comm (c j)]
  have hfin : ⟪vE, eucLin N vE⟫ = ∑ j, hN.eigenvalues j * c j ^ 2 := by
    rw [hT, hrepr]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, b.inner_eq_ite]
    simp only [mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  rw [hfin]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hc_eq j, hb]


/-- **The variational gap.**  On the orthogonal complement of the branch vector
`V(λ)` the quadratic form of `A + λB - E(λ)` is bounded below by `7δ/16`. -/
theorem rayleigh_gap_form (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i j, B i j = B j i) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) (w : Fin n → ℝ)
    (hwV : w ⬝ᵥ (fun i => ∑' k, pertV a B i0 e0 k i * lam ^ k) = 0) :
    (7 * δ / 16) * (∑ i, w i ^ 2)
      ≤ (∑ i, a i * w i ^ 2 + lam * ∑ i, ∑ x, B i x * w i * w x)
        - (∑' k, pertE a B i0 e0 k * lam ^ k) * (∑ i, w i ^ 2) := by
  classical
  set E : ℝ := ∑' k, pertE a B i0 e0 k * lam ^ k with hE
  set M : Matrix (Fin n) (Fin n) ℝ := branchMat a B lam with hMdef
  set N : Matrix (Fin n) (Fin n) ℝ := M - E • (1 : Matrix (Fin n) (Fin n) ℝ) with hNdef
  have hpsd : N.PosSemidef :=
    branchMat_sub_posSemidef a B i0 e0 δ β ha0 hδ hgap hβ0 hβ hsym lam hlam
  have hN : N.IsHermitian := hpsd.1
  have hgap' : ∀ i, i ≠ i0 → δ ≤ |a i - e0| := by
    intro i hi
    have h := hgap i hi
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a i - e0)]
    linarith
  have h4 : 4 * β * |lam| < δ := by
    have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
    nlinarith
  set V : Fin n → ℝ := fun i => ∑' k, pertV a B i0 e0 k i * lam ^ k with hV
  have hVeq : ∀ i, a i * V i + lam * ∑ x, B i x * V x = E * V i := by
    intro i
    exact (tsum_eigen_equation a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam h4 i).symm
  have hNV : N *ᵥ V = 0 := by
    ext i
    have h := hVeq i
    simp only [hNdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [hMdef, branchMat_mulVec]
    linarith
  have hNnorm : (∑ i, V i ^ 2) ≠ 0 :=
    pertV_norm_ne a B i0 e0 δ β hδ hgap' hβ0 hβ lam hlam
  have hVne : V ≠ 0 := by
    intro h0
    apply hNnorm
    rw [h0]
    simp
  -- the eigenvalue dichotomy
  have hdich : ∀ j, hN.eigenvalues j = 0 ∨ 7 * δ / 16 ≤ hN.eigenvalues j := by
    intro j
    set wj : Fin n → ℝ := ⇑(hN.eigenvectorBasis j) with hwjdef
    have hwj : wj ≠ 0 := by
      intro h0
      have hb : hN.eigenvectorBasis j = 0 := by
        simpa [hwjdef] using h0
      have h1 := hN.eigenvectorBasis.orthonormal.1 j
      rw [hb] at h1
      simp at h1
    have hmul := hN.mulVec_eigenvectorBasis j
    have hMj : ∀ i, a i * wj i + lam * ∑ x, B i x * wj x
        = (E + hN.eigenvalues j) * wj i := by
      intro i
      have h := congrFun hmul i
      have hsub : (N *ᵥ wj) i = (M *ᵥ wj) i - E * wj i := by
        rw [hNdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsub] at h
      have h2 : (M *ᵥ wj) i - E * wj i = (hN.eigenvalues j) * wj i := by
        simpa using h
      rw [hMdef, branchMat_mulVec] at h2
      linarith
    by_cases hnp : ∃ c : ℝ, wj = c • V
    · left
      obtain ⟨c, hc⟩ := hnp
      have hzero : N *ᵥ wj = 0 := by
        rw [hc, Matrix.mulVec_smul, hNV, smul_zero]
      have hmul' : hN.eigenvalues j • wj = N *ᵥ wj := by
        rw [hwjdef]
        exact hmul.symm
      have h1 : hN.eigenvalues j • wj = 0 := by rw [hmul', hzero]
      obtain ⟨i, hi⟩ : ∃ i, wj i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hwj (funext hcon)
      have h2 := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      exact (mul_eq_zero.mp h2).resolve_right hi
    · right
      push Not at hnp
      have hgen := eigen_branch_gap a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam hlam
        (E + hN.eigenvalues j) wj hwj hMj hnp
      linarith
  -- the coefficient of a zero eigenvector vanishes on the orthocomplement
  have hcoef : ∀ j, hN.eigenvalues j = 0 →
      ∑ i, (⇑(hN.eigenvectorBasis j) : Fin n → ℝ) i * w i = 0 := by
    intro j hj
    set wj : Fin n → ℝ := ⇑(hN.eigenvectorBasis j) with hwjdef
    have hwj : wj ≠ 0 := by
      intro h0
      have hb : hN.eigenvectorBasis j = 0 := by
        simpa [hwjdef] using h0
      have h1 := hN.eigenvectorBasis.orthonormal.1 j
      rw [hb] at h1
      simp at h1
    have hmul := hN.mulVec_eigenvectorBasis j
    have hMj : ∀ i, a i * wj i + lam * ∑ x, B i x * wj x = E * wj i := by
      intro i
      have h := congrFun hmul i
      have hsub : (N *ᵥ wj) i = (M *ᵥ wj) i - E * wj i := by
        rw [hNdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsub] at h
      rw [hj] at h
      simp only [zero_smul, Pi.zero_apply] at h
      have h2 : (M *ᵥ wj) i - E * wj i = 0 := h
      rw [hMdef, branchMat_mulVec] at h2
      linarith
    obtain ⟨c, hc⟩ := eigen_branch_simple a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam hlam
      V wj hVne hwj hVeq hMj
    rw [hc]
    have hstep : ∑ i, (c • V) i * w i = c * ∑ i, V i * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    rw [hstep]
    have h0 : ∑ i, V i * w i = 0 := by
      have h' : ∑ i, w i * V i = 0 := by simpa [dotProduct] using hwV
      rw [← h']
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h0, mul_zero]
  -- Parseval for the coefficient squares
  have hsq : ∑ j, (∑ i, (⇑(hN.eigenvectorBasis j) : Fin n → ℝ) i * w i) ^ 2
      = ∑ i, w i ^ 2 := by
    set wE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w with hwE
    have hcq : ∀ j, ‖⟪hN.eigenvectorBasis j, wE⟫‖ ^ 2
        = (∑ i, (⇑(hN.eigenvectorBasis j) : Fin n → ℝ) i * w i) ^ 2 := by
      intro j
      rw [euc_inner_eq_sum, Real.norm_eq_abs, sq_abs]
    calc ∑ j, (∑ i, (⇑(hN.eigenvectorBasis j) : Fin n → ℝ) i * w i) ^ 2
        = ∑ j, ‖⟪hN.eigenvectorBasis j, wE⟫‖ ^ 2 :=
            Finset.sum_congr rfl (fun j _ => (hcq j).symm)
      _ = ‖wE‖ ^ 2 := hN.eigenvectorBasis.sum_sq_norm_inner_right wE
      _ = ∑ i, w i ^ 2 := euc_norm_sq wE
  -- the quadratic form of `N`
  have hexp : w ⬝ᵥ (N *ᵥ w)
      = (∑ i, a i * w i ^ 2 + lam * ∑ i, ∑ x, B i x * w i * w x)
        - E * (∑ i, w i ^ 2) := by
    rw [hNdef, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, hMdef, branchMat_quad]
    simp [smul_eq_mul, dotProduct, sq]
  rw [← hexp, quadForm_eigenbasis N hN w]
  calc (7 * δ / 16) * (∑ i, w i ^ 2)
      = ∑ j, (7 * δ / 16)
          * (∑ i, (⇑(hN.eigenvectorBasis j) : Fin n → ℝ) i * w i) ^ 2 := by
          rw [← hsq, Finset.mul_sum]
    _ ≤ ∑ j, hN.eigenvalues j
          * (∑ i, (⇑(hN.eigenvectorBasis j) : Fin n → ℝ) i * w i) ^ 2 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rcases hdich j with hj | hj
          · rw [hj, zero_mul]
            rw [hcoef j hj, zero_pow two_ne_zero, mul_zero]
          · exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)

/-- **Strict inequality off the branch line.**  If `v` is not a multiple of the
series vector `V(λ)`, the variational inequality is strict. -/
theorem rayleigh_lt_of_not_mem (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i j, B i j = B j i) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) (v : Fin n → ℝ)
    (hnot : ∀ c : ℝ, v ≠ c • (fun i => ∑' k, pertV a B i0 e0 k i * lam ^ k)) :
    (∑' k, pertE a B i0 e0 k * lam ^ k) * (∑ i, v i ^ 2)
      < ∑ i, a i * v i ^ 2 + lam * ∑ i, ∑ x, B i x * v i * v x := by
  rcases lt_or_eq_of_le (rayleigh_min a B i0 e0 δ β ha0 hδ hgap hβ0 hβ hsym lam hlam v)
    with h | h
  · exact h
  · obtain ⟨c, hc⟩ :=
      (rayleigh_eq_iff a B i0 e0 δ β ha0 hδ hgap hβ0 hβ hsym lam hlam v).mp h
    exact absurd hc (hnot c)

/-- **The variational gap, quotient form.**  Every nonzero vector orthogonal to
the branch vector has Rayleigh quotient at least `E(λ) + 7δ/16`. -/
theorem rayleigh_gap_div (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i j, B i j = B j i) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) (w : Fin n → ℝ) (hw : w ≠ 0)
    (hwV : w ⬝ᵥ (fun i => ∑' k, pertV a B i0 e0 k i * lam ^ k) = 0) :
    (∑' k, pertE a B i0 e0 k * lam ^ k) + 7 * δ / 16
      ≤ (∑ i, a i * w i ^ 2 + lam * ∑ i, ∑ x, B i x * w i * w x) / (∑ i, w i ^ 2) := by
  have hg := rayleigh_gap_form a B i0 e0 δ β ha0 hδ hgap hβ0 hβ hsym lam hlam w hwV
  have hex : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < ∑ i, w i ^ 2 := by
    refine Finset.sum_pos' (fun j _ => sq_nonneg (w j)) ⟨i, Finset.mem_univ i, ?_⟩
    have := mul_self_pos.mpr hi
    simpa [sq] using this
  rw [le_div_iff₀ hpos]
  nlinarith [hg]

/-- **The variational gap off the branch line.**  Decomposing an arbitrary vector
as `v = w + c V(λ)` with `w ⊥ V(λ)`, the quadratic form exceeds `E(λ) ‖v‖²` by at
least `(7δ/16) ‖w‖²`. -/
theorem rayleigh_gap_proj (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i j, B i j = B j i) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) (v : Fin n → ℝ) :
    (7 * δ / 16) * (∑ i, (v i - ((∑ j, v j * (∑' k, pertV a B i0 e0 k j * lam ^ k))
        / (∑ j, (∑' k, pertV a B i0 e0 k j * lam ^ k) ^ 2))
          * (∑' k, pertV a B i0 e0 k i * lam ^ k)) ^ 2)
      ≤ (∑ i, a i * v i ^ 2 + lam * ∑ i, ∑ x, B i x * v i * v x)
        - (∑' k, pertE a B i0 e0 k * lam ^ k) * (∑ i, v i ^ 2) := by
  classical
  set V : Fin n → ℝ := fun i => ∑' k, pertV a B i0 e0 k i * lam ^ k with hV
  set E : ℝ := ∑' k, pertE a B i0 e0 k * lam ^ k with hE
  set M : Matrix (Fin n) (Fin n) ℝ := branchMat a B lam with hMdef
  have hgap' : ∀ i, i ≠ i0 → δ ≤ |a i - e0| := by
    intro i hi
    have h := hgap i hi
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a i - e0)]
    linarith
  have h4 : 4 * β * |lam| < δ := by
    have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
    nlinarith
  have hVeq : ∀ i, a i * V i + lam * ∑ x, B i x * V x = E * V i := by
    intro i
    exact (tsum_eigen_equation a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam h4 i).symm
  have hMV : M *ᵥ V = E • V := by
    ext i
    rw [hMdef, branchMat_mulVec]
    simpa [Pi.smul_apply, smul_eq_mul] using hVeq i
  have hray := tsum_eigen_rayleigh a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam h4
  have hVV : V ⬝ᵥ V = ∑ i, V i ^ 2 := by
    rw [dotProduct]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  -- symmetry of the matrix
  have hmt : Mᵀ = M := by
    rw [hMdef]
    ext i j
    simp only [Matrix.transpose_apply, branchMat, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hsym j i]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hMsym : ∀ u z : Fin n → ℝ, u ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ (M *ᵥ u) := by
    intro u z
    have h := Matrix.dotProduct_transpose_mulVec M z u
    rw [hmt] at h
    exact h.symm
  have hquad : ∀ u z : Fin n → ℝ,
      (u + z) ⬝ᵥ (M *ᵥ (u + z))
        = u ⬝ᵥ (M *ᵥ u) + 2 * (u ⬝ᵥ (M *ᵥ z)) + z ⬝ᵥ (M *ᵥ z) := by
    intro u z
    rw [Matrix.mulVec_add]
    simp only [dotProduct_add, add_dotProduct]
    rw [hMsym u z]
    ring
  have hquad2 : ∀ u z : Fin n → ℝ,
      (u + z) ⬝ᵥ (u + z) = u ⬝ᵥ u + 2 * (u ⬝ᵥ z) + z ⬝ᵥ z := by
    intro u z
    simp only [dotProduct_add, add_dotProduct]
    rw [dotProduct_comm z u]
    ring
  have hVnorm : (∑ i, V i ^ 2) ≠ 0 :=
    pertV_norm_ne a B i0 e0 δ β hδ hgap' hβ0 hβ lam hlam
  have hVVne : V ⬝ᵥ V ≠ 0 := by
    rw [hVV]; exact hVnorm
  set c : ℝ := (v ⬝ᵥ V) / (V ⬝ᵥ V) with hc
  set w : Fin n → ℝ := v - c • V with hw
  have hwV : w ⬝ᵥ V = 0 := by
    rw [hw]
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hc]
    field_simp
    ring
  have hvw : v = w + c • V := by
    funext i
    rw [hw]
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hqV : V ⬝ᵥ (M *ᵥ V) = E * (V ⬝ᵥ V) := by
    rw [hMV, dotProduct_smul, smul_eq_mul]
  have hwMV : w ⬝ᵥ (M *ᵥ V) = 0 := by
    rw [hMV, dotProduct_smul, smul_eq_mul, hwV, mul_zero]
  have hstep1 : w ⬝ᵥ (M *ᵥ (c • V)) = 0 := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hwMV, mul_zero]
  have hstep2 : (c • V) ⬝ᵥ (M *ᵥ (c • V)) = c ^ 2 * (E * (V ⬝ᵥ V)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hqV]
    ring
  have hstep3 : w ⬝ᵥ (c • V) = 0 := by
    rw [dotProduct_smul, smul_eq_mul, hwV, mul_zero]
  have hstep4 : (c • V) ⬝ᵥ (c • V) = c ^ 2 * (V ⬝ᵥ V) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hkey : v ⬝ᵥ (M *ᵥ v) - E * (v ⬝ᵥ v) = w ⬝ᵥ (M *ᵥ w) - E * (w ⬝ᵥ w) := by
    conv_lhs => rw [hvw]
    rw [hquad w (c • V), hquad2 w (c • V), hstep1, hstep2, hstep3, hstep4]
    ring
  have hqv : v ⬝ᵥ (M *ᵥ v) = ∑ i, a i * v i ^ 2 + lam * ∑ i, ∑ x, B i x * v i * v x := by
    rw [hMdef]
    exact branchMat_quad a B lam v
  have hqw : w ⬝ᵥ (M *ᵥ w) = ∑ i, a i * w i ^ 2 + lam * ∑ i, ∑ x, B i x * w i * w x := by
    rw [hMdef]
    exact branchMat_quad a B lam w
  have hvv : v ⬝ᵥ v = ∑ i, v i ^ 2 := by
    rw [dotProduct]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hww : w ⬝ᵥ w = ∑ i, w i ^ 2 := by
    rw [dotProduct]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hcval : c = (∑ j, v j * (∑' k, pertV a B i0 e0 k j * lam ^ k))
      / (∑ j, (∑' k, pertV a B i0 e0 k j * lam ^ k) ^ 2) := by
    rw [hc, hVV]
    rfl
  have hgw := rayleigh_gap_form a B i0 e0 δ β ha0 hδ hgap hβ0 hβ hsym lam hlam w hwV
  rw [← hcval, ← hqv, ← hvv, hkey, hqw, hww]
  exact hgw

end YangMills
