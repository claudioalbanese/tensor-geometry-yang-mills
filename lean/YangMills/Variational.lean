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
* `rayleigh_min` : `E(λ) ‖v‖² ≤ q(v)` for every `v`.
* `rayleigh_min_div` : `E(λ) ≤ q(v) / ‖v‖²` for every nonzero `v`.
* `rayleigh_attained` : the bound is attained at `V(λ)`.
* `cut_rayleigh_min` : the cut energy is the minimum of the *full* quadratic
  form over the vectors supported on the levels `≤ L`.
* `branch_energy_lipschitz` : `E` is Lipschitz in `λ` with constant `β`.
-/

namespace YangMills

open Finset
open scoped Matrix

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
  have hpsd : N.PosSemidef := hN.posSemidef_iff_eigenvalues_nonneg.mpr hev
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

end YangMills
