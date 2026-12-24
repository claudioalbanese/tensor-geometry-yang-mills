import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp

/-!
# YangMills.CGDet

The determinant vector `D = X 0 ⊗ X 1 - X 1 ⊗ X 0` (invariant under the
diagonal `sl₂` action), and the third highest-weight vector
`D ^ 2 · (X 0 ^ (j - 2) ⊗ X 0 ^ (k - 2))` of `V_j ⊗ V_k`, of weight
`j + k - 4` — the next summand after the two of `YangMills.CG` and
`YangMills.CGSecond`.

## Main results

* `YangMills.detVec`: the determinant vector `D = X 0 ⊗ X 1 - X 1 ⊗ X 0`.
* `YangMills.tensorE_detVec`, `YangMills.tensorH_detVec`, `YangMills.tensorF_detVec`:
  `D` is annihilated by the diagonal `sl₂` action.
* `YangMills.mulTensor_detVec`, `YangMills.detVec_ne_zero`: `D` is a nonzero primitive
  vector.
* `YangMills.detVec_mem_tensorPiece_one`: `D` lies in the piece `V_1 ⊗ V_1`.
* `YangMills.nextHigh₂`: the third highest-weight vector of `V_j ⊗ V_k`, of weight `j + k - 4`.
* `YangMills.tensorE_nextHigh₂`, `YangMills.tensorH_nextHigh₂`,
  `YangMills.mulTensor_nextHigh₂`, `YangMills.nextHigh₂_ne_zero`,
  `YangMills.nextHigh₂_mem_tensorPiece`, `YangMills.nextHigh₂_not_mem_range_cgMap`.
* `YangMills.tensorE_tensorF_pow_nextHigh₂_succ`, `YangMills.tensorF_pow_nextHigh₂_ne_zero`:
  the `tensorF`-string through `nextHigh₂` is nonzero up to its top index.
-/

namespace YangMills

open scoped TensorProduct

variable {K : Type*} [Field K]

/-! ### The `sl₂` operators on the linear variables -/

lemma spinE_X0 : spinE (MvPolynomial.X (R := K) 0) = 0 := by
  simpa using spinE_X0_pow (K := K) 1

lemma spinE_X1 : spinE (MvPolynomial.X (R := K) 1) = MvPolynomial.X 0 := by
  simpa using spinE_X0_pow_mul_X1 (K := K) 0

lemma spinF_X0 : spinF (MvPolynomial.X (R := K) 0) = MvPolynomial.X 1 := by
  simpa using spinF_X0_pow_mul_X1_pow (K := K) 1 0

lemma spinF_X1 : spinF (MvPolynomial.X (R := K) 1) = 0 := by
  simpa using spinF_X0_pow_mul_X1_pow (K := K) 0 1

lemma spinH_X0 : spinH (MvPolynomial.X (R := K) 0) = MvPolynomial.X 0 := by
  simpa using spinH_X0_pow (K := K) 1

lemma spinH_X1 : spinH (MvPolynomial.X (R := K) 1) = - MvPolynomial.X 1 := by
  simpa using spinH_X0_pow_mul_X1 (K := K) 0

/-! ### Basis elements of the tensor square -/

lemma basisMonomials_add_single (a b : ℕ) :
    MvPolynomial.basisMonomials (Fin 2) K (Finsupp.single 0 a + Finsupp.single 1 b)
      = (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) := by
  simp only [MvPolynomial.coe_basisMonomials]
  exact (X0_pow_mul_X1_pow_eq_monomial (K := K) a b).symm

lemma basisTensor_mul (a b c d : ℕ) :
    ((MvPolynomial.basisMonomials (Fin 2) K).tensorProduct
        (MvPolynomial.basisMonomials (Fin 2) K))
      (Finsupp.single 0 a + Finsupp.single 1 b, Finsupp.single 0 c + Finsupp.single 1 d)
      = (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ c * MvPolynomial.X 1 ^ d) := by
  rw [Module.Basis.tensorProduct_apply, basisMonomials_add_single, basisMonomials_add_single]

lemma tensorBasis_X0_X1 :
    ((MvPolynomial.basisMonomials (Fin 2) K).tensorProduct
        (MvPolynomial.basisMonomials (Fin 2) K))
      (Finsupp.single 0 1, Finsupp.single 1 1)
      = (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 1) := by
  have h := basisTensor_mul (K := K) 1 0 0 1
  simpa using h

lemma tensorBasis_X1_X0 :
    ((MvPolynomial.basisMonomials (Fin 2) K).tensorProduct
        (MvPolynomial.basisMonomials (Fin 2) K))
      (Finsupp.single 1 1, Finsupp.single 0 1)
      = (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 0) := by
  have h := basisTensor_mul (K := K) 0 1 1 0
  simpa using h

/-! ### The determinant vector -/

/-- the determinant (invariant) vector `D = X 0 ⊗ X 1 - X 1 ⊗ X 0`. -/
noncomputable def detVec (K : Type*) [Field K] :
    TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (MvPolynomial.X 0) ⊗ₜ[K] (MvPolynomial.X 1) - (MvPolynomial.X 1) ⊗ₜ[K] (MvPolynomial.X 0)

theorem tensorE_detVec : tensorE (K := K) (detVec K) = 0 := by
  simp only [detVec, map_sub, tensorE_tmul, spinE_X0, spinE_X1]
  simp

theorem tensorH_detVec : tensorH (K := K) (detVec K) = 0 := by
  simp only [detVec, map_sub, tensorH_tmul, spinH_X0, spinH_X1]
  rw [TensorProduct.tmul_neg, TensorProduct.neg_tmul]
  abel

theorem tensorF_detVec : tensorF (K := K) (detVec K) = 0 := by
  simp only [detVec, map_sub, tensorF_tmul, spinF_X0, spinF_X1]
  simp

theorem mulTensor_detVec : mulTensor (K := K) (detVec K) = 0 := by
  simp only [detVec, map_sub, mulTensor_tmul]
  rw [mul_comm (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) (MvPolynomial.X 0), sub_self]

theorem detVec_ne_zero [CharZero K] : detVec K ≠ 0 := by
  intro hzero
  let b := (MvPolynomial.basisMonomials (Fin 2) K).tensorProduct
    (MvPolynomial.basisMonomials (Fin 2) K)
  let idx1 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (Finsupp.single 0 1, Finsupp.single 1 1)
  let idx2 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (Finsupp.single 1 1, Finsupp.single 0 1)
  have hT1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 1)
      = b idx1 := by
    simp only [b, idx1]
    exact (tensorBasis_X0_X1 (K := K)).symm
  have hT2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 0)
      = b idx2 := by
    simp only [b, idx2]
    exact (tensorBasis_X1_X0 (K := K)).symm
  have hT : b idx1 = b idx2 := by
    rw [← hT1, ← hT2]
    rw [detVec, sub_eq_zero] at hzero
    exact hzero
  have hne : idx1 ≠ idx2 := by
    intro h
    have hfst := congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => p.1 0) h
    simp [idx1, idx2] at hfst
  have hrepr : b.repr (b idx1) = b.repr (b idx2) := by rw [hT]
  rw [Module.Basis.repr_self, Module.Basis.repr_self] at hrepr
  have hval := congrArg (fun f : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) →₀ K => f idx1) hrepr
  simp [hne] at hval

/-- The determinant vector lies in the bidegree-`(1, 1)` piece `V_1 ⊗ V_1`. -/
theorem detVec_mem_tensorPiece_one : detVec K ∈ tensorPiece K 1 1 := by
  simp only [detVec]
  apply Submodule.sub_mem
  · have h := monoTensor_mem_nat (K := K) 1 1 1 0 (by omega) (by omega)
    simpa using h
  · have h := monoTensor_mem_nat (K := K) 1 1 0 1 (by omega) (by omega)
    simpa using h

lemma monoIndex_eq_single_zero_one (j : ℕ) (a : Fin (j + 1))
    (h : monoIndex j a = Finsupp.single 0 1) : j = 1 := by
  have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
  simp only [monoIndex, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0
  simp only [monoIndex, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
  have hlt : (a : ℕ) < j + 1 := a.isLt
  omega

lemma monoIndex_eq_single_one_one (j : ℕ) (a : Fin (j + 1))
    (h : monoIndex j a = Finsupp.single 1 1) : j = 1 := by
  have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
  simp only [monoIndex, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0
  simp only [monoIndex, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
  rw [h0] at h1
  simpa using h1

/-- `D` has bidegree `(1, 1)`: it only belongs to `tensorPiece K j k` for `j = k = 1`. -/
theorem detVec_not_mem_tensorPiece {j k : ℕ} (hjk : ¬ (j = 1 ∧ k = 1)) :
    detVec K ∉ tensorPiece K j k := by
  intro hmem
  let b := (MvPolynomial.basisMonomials (Fin 2) K).tensorProduct
    (MvPolynomial.basisMonomials (Fin 2) K)
  let idx : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (Finsupp.single 0 1, Finsupp.single 1 1)
  have hcoord : ∀ q : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ),
      b.coord idx (b q) = if q = idx then 1 else 0 := by
    intro q
    rw [Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hq : q = idx
    · simp [hq]
    · simp [hq]
  have hgen : ∀ p : Fin (j + 1) × Fin (k + 1),
      b.coord idx (monoTensor K j k p.1 p.2) = 0 := by
    intro p
    have hbt : monoTensor K j k p.1 p.2 = b (monoIndex j p.1, monoIndex k p.2) :=
      (tensorBasis_apply_monoIndex (K := K) j k p.1 p.2).symm
    rw [hbt, hcoord]
    have hq : (monoIndex j p.1, monoIndex k p.2) ≠ idx := by
      intro hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      exact hjk ⟨monoIndex_eq_single_zero_one j p.1 h1,
        monoIndex_eq_single_one_one k p.2 h2⟩
    simp [hq]
  have hzero : b.coord idx (detVec K) = 0 := by
    have hmem' : detVec K ∈ Submodule.span K
        (Set.range fun p : Fin (j + 1) × Fin (k + 1) => monoTensor K j k p.1 p.2) := by
      simpa only [tensorPiece] using hmem
    refine Submodule.span_induction (p := fun z _ => b.coord idx z = 0)
      ?_ ?_ ?_ ?_ hmem'
    · intro y hy
      rcases hy with ⟨p, rfl⟩
      exact hgen p
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_zero]
  let idx2 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (Finsupp.single 1 1, Finsupp.single 0 1)
  have hT1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 1)
      = b idx := by
    simp only [b, idx]
    exact (tensorBasis_X0_X1 (K := K)).symm
  have hT2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 0)
      = b idx2 := by
    simp only [b, idx2]
    exact (tensorBasis_X1_X0 (K := K)).symm
  have hne' : idx2 ≠ idx := by
    intro hh
    have hfst := congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => p.1 0) hh
    simp [idx, idx2] at hfst
  have hone : b.coord idx (detVec K) = 1 := by
    have hdet : detVec K = b idx - b idx2 := by
      rw [detVec, ← hT1, ← hT2]
    rw [hdet, map_sub, hcoord idx, hcoord idx2]
    simp [hne']
  rw [hone] at hzero
  exact one_ne_zero hzero

/-- The exact membership criterion for the determinant vector in a graded piece. -/
theorem detVec_mem_tensorPiece_iff (j k : ℕ) :
    detVec K ∈ tensorPiece K j k ↔ j = 1 ∧ k = 1 := by
  constructor
  · intro hmem
    by_contra hne
    exact detVec_not_mem_tensorPiece hne hmem
  · rintro ⟨rfl, rfl⟩
    exact detVec_mem_tensorPiece_one

/-! ### The third highest-weight vector -/

noncomputable def nextHigh₂ (K : Type*) [Field K] (j k : ℕ) :
    TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ (k - 2) * MvPolynomial.X 1 ^ 2)
    - (2 : K) • ((MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1))
    + (MvPolynomial.X 0 ^ (j - 2) * MvPolynomial.X 1 ^ 2) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)

lemma spinE_X0_pow_mul_X1_sq (a : ℕ) :
    spinE (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K)
      = (2 : K) • (MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1) := by
  simpa using spinE_X0_pow_mul_X1_pow (K := K) a 2

lemma spinH_X0_pow_mul_X1_sq (a : ℕ) :
    spinH (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K)
      = ((a : K) - 2) • (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ 2) := by
  simpa using spinH_X0_pow_mul_X1_pow (K := K) a 2

lemma tensorH_X0_pow_mul_tmul (a b c d : ℕ) :
    tensorH (K := K)
      ((MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ c * MvPolynomial.X 1 ^ d))
      = ((a : K) + (c : K) - (b : K) - (d : K)) •
        ((MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ c * MvPolynomial.X 1 ^ d)) := by
  rw [tensorH_tmul, spinH_X0_pow_mul_X1_pow, spinH_X0_pow_mul_X1_pow,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    ← add_smul]
  congr 1
  ring

theorem tensorE_nextHigh₂ (hj : 2 ≤ j) (hk : 2 ≤ k) :
    tensorE (K := K) (nextHigh₂ K j k) = 0 := by
  have hj' : j - 1 + 1 = j := by omega
  have hk' : k - 1 + 1 = k := by omega
  have hj'' : j - 2 + 1 = j - 1 := by omega
  have hk'' : k - 2 + 1 = k - 1 := by omega
  have he1 : tensorE (K := K)
      ((MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 2) * MvPolynomial.X 1 ^ 2))
      = (2 : K) • ((MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1)) := by
    rw [tensorE_tmul, spinE_X0_pow, spinE_X0_pow_mul_X1_sq,
      TensorProduct.zero_tmul, zero_add, TensorProduct.tmul_smul, hk'']
  have he2 : tensorE (K := K)
      ((MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1))
      = ((MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1))
        + ((MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ k)) := by
    rw [tensorE_tmul, spinE_X0_pow_mul_X1, spinE_X0_pow_mul_X1, hj', hk']
  have he3 : tensorE (K := K)
      ((MvPolynomial.X 0 ^ (j - 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ k))
      = (2 : K) • ((MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
    rw [tensorE_tmul, spinE_X0_pow_mul_X1_sq, spinE_X0_pow,
      TensorProduct.tmul_zero, add_zero, TensorProduct.smul_tmul', hj'']
  simp only [nextHigh₂, map_add, map_sub, map_smul]
  rw [he1, he2, he3, smul_add]
  abel

theorem tensorH_nextHigh₂ (hj : 2 ≤ j) (hk : 2 ≤ k) :
    tensorH (K := K) (nextHigh₂ K j k) = ((j : K) + (k : K) - 4) • nextHigh₂ K j k := by
  have ht1 : tensorH (K := K)
      ((MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 2) * MvPolynomial.X 1 ^ 2))
      = ((j : K) + (k : K) - 4) •
        ((MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ (k - 2) * MvPolynomial.X 1 ^ 2)) := by
    have h := tensorH_X0_pow_mul_tmul (K := K) j 0 (k - 2) 2
    simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero] at h
    rw [show (((k - 2 : ℕ)) : K) = (k : K) - 2 by rw [Nat.cast_sub hk]; norm_num] at h
    rw [h]
    congr 1
    ring
  have ht2 : tensorH (K := K)
      ((MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1))
      = ((j : K) + (k : K) - 4) •
        ((MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1)) := by
    have h := tensorH_X0_pow_mul_tmul (K := K) (j - 1) 1 (k - 1) 1
    simp only [pow_one, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ j),
      Nat.cast_sub (by omega : 1 ≤ k)] at h
    rw [h]
    congr 1
    ring
  have ht3 : tensorH (K := K)
      ((MvPolynomial.X 0 ^ (j - 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ k))
      = ((j : K) + (k : K) - 4) •
        ((MvPolynomial.X 0 ^ (j - 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ k)) := by
    have h := tensorH_X0_pow_mul_tmul (K := K) (j - 2) 2 k 0
    simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero] at h
    rw [show (((j - 2 : ℕ)) : K) = (j : K) - 2 by rw [Nat.cast_sub hj]; norm_num] at h
    rw [h]
    congr 1
    ring
  simp only [nextHigh₂, map_add, map_sub, map_smul]
  rw [ht1, ht2, ht3]
  rw [smul_add, smul_sub, smul_smul, smul_smul, mul_comm (2 : K) ((j : K) + (k : K) - 4)]

theorem nextHigh₂_ne_zero [CharZero K] (hj : 2 ≤ j) (hk : 2 ≤ k) :
    nextHigh₂ K j k ≠ 0 := by
  have hj1 : 1 ≤ j := by omega
  have hk1 : 1 ≤ k := by omega
  intro hzero
  let b := (MvPolynomial.basisMonomials (Fin 2) K).tensorProduct
    (MvPolynomial.basisMonomials (Fin 2) K)
  let idx1 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (Finsupp.single 0 j, Finsupp.single 0 (k - 2) + Finsupp.single 1 2)
  let idx2 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (Finsupp.single 0 (j - 1) + Finsupp.single 1 1,
      Finsupp.single 0 (k - 1) + Finsupp.single 1 1)
  let idx3 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (Finsupp.single 0 (j - 2) + Finsupp.single 1 2, Finsupp.single 0 k)
  have hT1 : (MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) K) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ (k - 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K)
      = b idx1 := by
    simp only [b, idx1]
    simpa using (basisTensor_mul (K := K) j 0 (k - 2) 2).symm
  have hT2 : (MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) K) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K)
      = b idx2 := by
    simp only [b, idx2]
    simpa using (basisTensor_mul (K := K) (j - 1) 1 (k - 1) 1).symm
  have hT3 : (MvPolynomial.X 0 ^ (j - 2) * MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 2) K) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ k : MvPolynomial (Fin 2) K)
      = b idx3 := by
    simp only [b, idx3]
    simpa using (basisTensor_mul (K := K) (j - 2) 2 k 0).symm
  have hzero' : b idx1 - (2 : K) • b idx2 + b idx3 = 0 := by
    have h := hzero
    rw [nextHigh₂] at h
    rw [← hT1, ← hT2, ← hT3]
    simpa using h
  have hne12 : idx1 ≠ idx2 := by
    intro h
    have hfst := congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => p.1 1) h
    simp [idx1, idx2] at hfst
  have hne13 : idx1 ≠ idx3 := by
    intro h
    have hfst := congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => p.1 1) h
    simp [idx1, idx3] at hfst
  have hr := congrArg b.repr hzero'
  rw [map_zero, map_add, map_sub, map_smul, Module.Basis.repr_self,
    Module.Basis.repr_self, Module.Basis.repr_self] at hr
  have hval := congrArg (fun f : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) →₀ K => f idx1) hr
  simp [hne12, hne13] at hval

theorem mulTensor_nextHigh₂ (hj : 2 ≤ j) (hk : 2 ≤ k) :
    mulTensor (K := K) (nextHigh₂ K j k) = 0 := by
  have h1 : (MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) K) *
      (MvPolynomial.X 0 ^ (k - 2) * MvPolynomial.X 1 ^ 2)
      = (MvPolynomial.X 0 ^ (j + k - 2) * MvPolynomial.X 1 ^ 2 :
          MvPolynomial (Fin 2) K) := by
    rw [← mul_assoc, ← pow_add, show j + (k - 2) = j + k - 2 by omega]
  have h2 : (MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) *
      (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1)
      = (MvPolynomial.X 0 ^ (j + k - 2) * MvPolynomial.X 1 ^ 2 :
          MvPolynomial (Fin 2) K) := by
    rw [mul_mul_mul_comm, ← sq (MvPolynomial.X 1 : MvPolynomial (Fin 2) K), ← pow_add,
      show j - 1 + (k - 1) = j + k - 2 by omega]
  have h3 : (MvPolynomial.X 0 ^ (j - 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) *
      (MvPolynomial.X 0 ^ k)
      = (MvPolynomial.X 0 ^ (j + k - 2) * MvPolynomial.X 1 ^ 2 :
          MvPolynomial (Fin 2) K) := by
    rw [mul_comm, ← mul_assoc, ← pow_add, show k + (j - 2) = j + k - 2 by omega]
  simp only [nextHigh₂, map_add, map_sub, map_smul, mulTensor_tmul, h1, h2, h3]
  rw [MvPolynomial.smul_eq_C_mul]
  have hC2 : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 2) K) = 2 := by
    simpa using MvPolynomial.C_eq_coe_nat (σ := Fin 2) (R := K) 2
  rw [hC2]
  ring

theorem nextHigh₂_mem_tensorPiece (hj : 2 ≤ j) (hk : 2 ≤ k) :
    nextHigh₂ K j k ∈ tensorPiece K j k := by
  have hA : (MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) K) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ (k - 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K)
      ∈ tensorPiece K j k := by
    have h := monoTensor_mem_nat (K := K) j k j (k - 2) (le_refl j) (by omega)
    simpa [show k - (k - 2) = 2 by omega] using h
  have hB : (MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) K) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K)
      ∈ tensorPiece K j k := by
    have h := monoTensor_mem_nat (K := K) j k (j - 1) (k - 1) (by omega) (by omega)
    simpa [show j - (j - 1) = 1 by omega, show k - (k - 1) = 1 by omega] using h
  have hC : (MvPolynomial.X 0 ^ (j - 2) * MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 2) K) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ k : MvPolynomial (Fin 2) K) ∈ tensorPiece K j k := by
    have h := monoTensor_mem_nat (K := K) j k (j - 2) k (by omega) (le_refl k)
    simpa [show j - (j - 2) = 2 by omega] using h
  simp only [nextHigh₂]
  exact Submodule.add_mem _ (Submodule.sub_mem _ hA (Submodule.smul_mem _ _ hB)) hC

theorem nextHigh₂_not_mem_range_cgMap [CharZero K] (hj : 2 ≤ j) (hk : 2 ≤ k)
    (p : spinSpace K (j + k)) : cgMap K j k p ≠ nextHigh₂ K j k := by
  intro h
  have hmul := congrArg (fun z => mulTensor (K := K) z) h
  rw [mulTensor_cgMap, mulTensor_nextHigh₂ hj hk] at hmul
  have hp0 : p = 0 := Subtype.ext hmul
  have h0 : cgMap K j k p = 0 := by rw [hp0, map_zero]
  rw [h0] at h
  exact nextHigh₂_ne_zero hj hk h.symm

/-! ### The `tensorF`-string through `nextHigh₂` -/

theorem tensorH_tensorF_pow_nextHigh₂ (j k m : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    tensorH (K := K) (((tensorF (K := K)) ^ m) (nextHigh₂ K j k))
      = (((j : K) + (k : K) - 4) - 2 * (m : K)) •
          (((tensorF (K := K)) ^ m) (nextHigh₂ K j k)) := by
  induction m with
  | zero =>
    rw [pow_zero, Module.End.one_apply, tensorH_nextHigh₂ hj hk]
    congr 1
    push_cast
    ring
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    rw [sub_eq_iff_eq_add.mp
      (tensorH_comm_tensorF_apply (((tensorF (K := K)) ^ m) (nextHigh₂ K j k)))]
    rw [ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

theorem tensorE_tensorF_pow_nextHigh₂_succ (j k n : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    tensorE (K := K) (((tensorF (K := K)) ^ (n + 1)) (nextHigh₂ K j k))
      = (((n : K) + 1) * (((j : K) + (k : K) - 4) - (n : K))) •
          (((tensorF (K := K)) ^ n) (nextHigh₂ K j k)) := by
  induction n with
  | zero =>
    have h := tensorE_comm_tensorF_apply (K := K) (nextHigh₂ K j k)
    rw [pow_one, sub_eq_iff_eq_add.mp h, tensorE_nextHigh₂ hj hk, map_zero, add_zero,
      tensorH_nextHigh₂ hj hk, pow_zero]
    congr 1
    push_cast
    ring
  | succ n ih =>
    have hstep : ((tensorF (K := K)) ^ (n + 1 + 1)) (nextHigh₂ K j k)
        = tensorF (K := K) (((tensorF (K := K)) ^ (n + 1)) (nextHigh₂ K j k)) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hstep]
    have hcomm := tensorE_comm_tensorF_apply (K := K)
      (((tensorF (K := K)) ^ (n + 1)) (nextHigh₂ K j k))
    rw [sub_eq_iff_eq_add.mp hcomm, ih, map_smul,
      tensorH_tensorF_pow_nextHigh₂ j k (n + 1) hj hk]
    rw [show tensorF (K := K) (((tensorF (K := K)) ^ n) (nextHigh₂ K j k))
        = ((tensorF (K := K)) ^ (n + 1)) (nextHigh₂ K j k) by
      rw [pow_succ', Module.End.mul_apply]]
    rw [← add_smul]
    congr 1
    push_cast
    ring

theorem tensorF_pow_nextHigh₂_ne_zero [CharZero K] (j k m : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hm : m ≤ j + k - 4) :
    ((tensorF (K := K)) ^ m) (nextHigh₂ K j k) ≠ 0 := by
  induction m with
  | zero =>
    simpa using nextHigh₂_ne_zero (K := K) hj hk
  | succ m ih =>
    intro hzero
    have hle : m ≤ j + k - 4 := by omega
    have hE := tensorE_tensorF_pow_nextHigh₂_succ (K := K) j k m hj hk
    rw [hzero, map_zero] at hE
    have hcoef : ((m : K) + 1) * (((j : K) + (k : K) - 4) - (m : K)) ≠ 0 := by
      apply mul_ne_zero
      · have h1 : ((m : K) + 1) = ((m + 1 : ℕ) : K) := by push_cast; ring
        rw [h1]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      · have hEq : ((j : K) + (k : K) - 4) - (m : K) = ((j + k - 4 - m : ℕ) : K) := by
          have h1 : ((j + k - 4 : ℕ) : K) = (j : K) + (k : K) - 4 := by
            rw [Nat.cast_sub (by omega : 4 ≤ j + k), Nat.cast_add, Nat.cast_ofNat]
          rw [← h1, ← Nat.cast_sub hle]
        rw [hEq]
        exact Nat.cast_ne_zero.mpr (by omega : j + k - 4 - m ≠ 0)
    have hz : ((tensorF (K := K)) ^ m) (nextHigh₂ K j k) = 0 := by
      rcases smul_eq_zero.mp hE.symm with h | h
      · exact absurd h hcoef
      · exact h
    exact ih hle hz

end YangMills
