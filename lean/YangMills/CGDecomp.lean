import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG

/-!
# YangMills.CGDecomp

The graded piece `V_j ⊗ V_k` of the tensor square of binary forms, its monomial
basis and dimension, and the second highest-weight vector — the first evidence
that `range (cgMap j k)` is not the whole tensor square.

## Main results

* `YangMills.monoTensor`, `YangMills.tensorPiece`: the monomial tensors and the graded piece
  `V_j ⊗ V_k` they span.
* `YangMills.tensorH_monoTensor`: the weight of a monomial tensor.
* `YangMills.tensorPiece_tensorF`, `YangMills.tensorPiece_tensorE`: invariance of the piece
  under the diagonal `sl₂` operators.
* `YangMills.tensorMonomialBasis`, `YangMills.tensorPiece_finrank`: the monomial basis and the
  dimension `(j + 1) * (k + 1)`.
* `YangMills.cgMap_mem_tensorPiece`: `range (cgMap j k)` lies in the piece.
* `YangMills.nextHigh`: the second highest-weight vector, with weight `j + k - 2`.
* `YangMills.nextHigh_not_mem_range`: it is not in `range (cgMap j k)`.
* `YangMills.tensorPiece_finrank_sum`: the multiplicity-free dimension count.
-/

namespace YangMills

open scoped TensorProduct
open Finset

variable {K : Type*} [Field K]

/-! ### The graded piece `V_j ⊗ V_k` -/

noncomputable def monoTensor (K : Type*) [Field K] (j k : ℕ) (a : Fin (j + 1)) (b : Fin (k + 1)) :
    TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (MvPolynomial.X 0 ^ (a : ℕ) * MvPolynomial.X 1 ^ (j - (a : ℕ))) ⊗ₜ[K]
    (MvPolynomial.X 0 ^ (b : ℕ) * MvPolynomial.X 1 ^ (k - (b : ℕ)))

noncomputable def tensorPiece (K : Type*) [Field K] (j k : ℕ) :
    Submodule K (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :=
  Submodule.span K (Set.range fun p : Fin (j + 1) × Fin (k + 1) => monoTensor K j k p.1 p.2)

lemma monoTensor_mem (j k : ℕ) (a : Fin (j + 1)) (b : Fin (k + 1)) :
    monoTensor K j k a b ∈ tensorPiece K j k :=
  Submodule.subset_span ⟨(a, b), rfl⟩

lemma monoTensor_mem_nat (j k : ℕ) (a b : ℕ) (ha : a ≤ j) (hb : b ≤ k) :
    (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (j - a)) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ b * MvPolynomial.X 1 ^ (k - b)) ∈ tensorPiece K j k := by
  have h := monoTensor_mem (K := K) j k ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩
  simpa [monoTensor] using h

/-! ### The `sl₂` action on monomials -/

lemma pderiv_X1_pow (b : ℕ) :
    MvPolynomial.pderiv (R := K) (σ := Fin 2) 1 (MvPolynomial.X 1 ^ b)
      = (b : K) • MvPolynomial.X 1 ^ (b - 1) := by
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.C_eq_coe_nat]

lemma pderiv_1_X0_pow (a : ℕ) :
    MvPolynomial.pderiv (R := K) (σ := Fin 2) 1 (MvPolynomial.X 0 ^ a) = 0 := by
  rw [MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]

lemma spinE_X0_pow_mul_X1_pow (a b : ℕ) :
    spinE (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K)
      = (b : K) • (MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ (b - 1)) := by
  rw [spinE_apply, MvPolynomial.pderiv_mul, pderiv_1_X0_pow, pderiv_X1_pow, zero_mul,
    zero_add]
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, pow_succ]
  ring

lemma spinH_monomial (d : Fin 2 →₀ ℕ) (r : K) :
    spinH (MvPolynomial.monomial d r)
      = ((d 0 : K) - (d 1 : K)) • MvPolynomial.monomial d r := by
  rw [spinH_apply, MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.X_mul_pderiv_monomial]
  simp only [← Nat.cast_smul_eq_nsmul (R := K)]
  rw [sub_smul]

lemma spinH_X0_pow_mul_X1_pow (a b : ℕ) :
    spinH (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K)
      = ((a : K) - (b : K)) • (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) := by
  rw [X0_pow_mul_X1_pow_eq_monomial (K := K) a b, spinH_monomial]
  have h0 : (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) 0 = a := by
    simp [Finsupp.add_apply]
  have h1 : (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) 1 = b := by
    simp [Finsupp.add_apply]
  rw [h0, h1]

/-! ### The weight of a monomial tensor -/

theorem tensorH_monoTensor (j k : ℕ) (a : Fin (j + 1)) (b : Fin (k + 1)) :
    tensorH (monoTensor K j k a b)
      = ((2 * ((a : ℕ) + (b : ℕ)) : K) - ((j + k : ℕ) : K)) • monoTensor K j k a b := by
  have ha : (a : ℕ) ≤ j := Nat.le_of_lt_succ a.2
  have hb : (b : ℕ) ≤ k := Nat.le_of_lt_succ b.2
  simp only [monoTensor, tensorH_tmul, spinH_X0_pow_mul_X1_pow]
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    ← add_smul]
  congr 1
  rw [Nat.cast_sub ha, Nat.cast_sub hb]
  push_cast
  ring

/-! ### Invariance of the piece under the diagonal `sl₂` operators -/

lemma spinF_mono (j a : ℕ) (ha : a ≤ j) :
    spinF (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (j - a) : MvPolynomial (Fin 2) K)
      = (a : K) • (MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ (j - (a - 1))) := by
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · subst ha0
    rw [spinF_X0_pow_mul_X1_pow]
    simp
  · rw [spinF_X0_pow_mul_X1_pow]
    have hexp : j - a + 1 = j - (a - 1) := by omega
    rw [hexp]

lemma spinE_mono (j a : ℕ) (ha : a ≤ j) :
    spinE (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (j - a) : MvPolynomial (Fin 2) K)
      = ((j : K) - (a : K)) •
          (MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ (j - (a + 1))) := by
  rw [spinE_X0_pow_mul_X1_pow, ← Nat.cast_sub ha]
  have hexp : j - a - 1 = j - (a + 1) := by omega
  rw [hexp]

lemma tensorF_monoTensor_mem (j k : ℕ) (a : Fin (j + 1)) (b : Fin (k + 1)) :
    tensorF (monoTensor K j k a b) ∈ tensorPiece K j k := by
  have ha : (a : ℕ) ≤ j := Nat.le_of_lt_succ a.2
  have hb : (b : ℕ) ≤ k := Nat.le_of_lt_succ b.2
  simp only [monoTensor, tensorF_tmul, spinF_mono j (a : ℕ) ha, spinF_mono k (b : ℕ) hb]
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (monoTensor_mem_nat j k ((a : ℕ) - 1) (b : ℕ)
      (by omega) (by omega))
  · exact Submodule.smul_mem _ _ (monoTensor_mem_nat j k (a : ℕ) ((b : ℕ) - 1)
      (by omega) (by omega))

lemma tensorPiece_tensorF (j k : ℕ) {x} (hx : x ∈ tensorPiece K j k) :
    tensorF (K := K) x ∈ tensorPiece K j k := by
  unfold tensorPiece at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨p, rfl⟩
    exact tensorF_monoTensor_mem j k p.1 p.2
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

lemma tensorE_monoTensor_mem (j k : ℕ) (a : Fin (j + 1)) (b : Fin (k + 1)) :
    tensorE (monoTensor K j k a b) ∈ tensorPiece K j k := by
  have ha : (a : ℕ) ≤ j := Nat.le_of_lt_succ a.2
  have hb : (b : ℕ) ≤ k := Nat.le_of_lt_succ b.2
  simp only [monoTensor, tensorE_tmul, spinE_mono j (a : ℕ) ha, spinE_mono k (b : ℕ) hb]
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  apply Submodule.add_mem
  · by_cases hlt : (a : ℕ) + 1 ≤ j
    · exact Submodule.smul_mem _ _ (monoTensor_mem_nat j k ((a : ℕ) + 1) (b : ℕ)
        hlt (by omega))
    · have haeq : (a : ℕ) = j := by omega
      have hc : (j : K) - ((a : ℕ) : K) = 0 := by rw [haeq]; ring
      rw [hc, zero_smul]
      exact Submodule.zero_mem _
  · by_cases hlt : (b : ℕ) + 1 ≤ k
    · exact Submodule.smul_mem _ _ (monoTensor_mem_nat j k (a : ℕ) ((b : ℕ) + 1)
        (by omega) hlt)
    · have hbeq : (b : ℕ) = k := by omega
      have hc : (k : K) - ((b : ℕ) : K) = 0 := by rw [hbeq]; ring
      rw [hc, zero_smul]
      exact Submodule.zero_mem _

lemma tensorPiece_tensorE (j k : ℕ) {x} (hx : x ∈ tensorPiece K j k) :
    tensorE (K := K) x ∈ tensorPiece K j k := by
  unfold tensorPiece at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨p, rfl⟩
    exact tensorE_monoTensor_mem j k p.1 p.2
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

/-! ### The monomial basis and the dimension -/

noncomputable def monoIndex (j : ℕ) (a : Fin (j + 1)) : (Fin 2 →₀ ℕ) :=
  Finsupp.single 0 (a : ℕ) + Finsupp.single 1 (j - (a : ℕ))

lemma monoIndex_injective (j : ℕ) : Function.Injective (monoIndex j) := by
  intro a b h
  have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  simp [monoIndex] at h0
  exact Fin.ext h0

lemma basisMonomials_monoIndex (j : ℕ) (a : Fin (j + 1)) :
    MvPolynomial.basisMonomials (Fin 2) K (monoIndex j a)
      = MvPolynomial.X 0 ^ (a : ℕ) * MvPolynomial.X 1 ^ (j - (a : ℕ)) := by
  have h := X0_pow_mul_X1_pow_eq_monomial (K := K) (a : ℕ) (j - (a : ℕ))
  simp only [MvPolynomial.coe_basisMonomials, monoIndex]
  exact h.symm

lemma tensorBasis_apply_monoIndex (j k : ℕ) (a : Fin (j + 1)) (c : Fin (k + 1)) :
    ((MvPolynomial.basisMonomials (Fin 2) K).tensorProduct
        (MvPolynomial.basisMonomials (Fin 2) K)) (monoIndex j a, monoIndex k c)
      = monoTensor K j k a c := by
  rw [Module.Basis.tensorProduct_apply, basisMonomials_monoIndex, basisMonomials_monoIndex]
  rfl

lemma monoTensor_linearIndependent (j k : ℕ) :
    LinearIndependent K (fun p : Fin (j + 1) × Fin (k + 1) =>
      monoTensor K j k p.1 p.2) := by
  let b := (MvPolynomial.basisMonomials (Fin 2) K).tensorProduct
    (MvPolynomial.basisMonomials (Fin 2) K)
  let idx : Fin (j + 1) × Fin (k + 1) → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    fun p => (monoIndex j p.1, monoIndex k p.2)
  have hidx : Function.Injective idx := by
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (monoIndex_injective j h1) (monoIndex_injective k h2)
  have hli : LinearIndependent K (b ∘ idx) := b.linearIndependent.comp idx hidx
  have hfun : (fun p : Fin (j + 1) × Fin (k + 1) => monoTensor K j k p.1 p.2) = b ∘ idx := by
    funext p
    simp only [Function.comp_apply, b, idx]
    rw [tensorBasis_apply_monoIndex]
  rwa [hfun]

noncomputable def tensorMonomialBasis (K : Type*) [Field K] (j k : ℕ) :
    Module.Basis (Fin (j + 1) × Fin (k + 1)) K (tensorPiece K j k) :=
  Module.Basis.span (monoTensor_linearIndependent (K := K) j k)

lemma tensorMonomialBasis_apply (j k : ℕ) (p : Fin (j + 1) × Fin (k + 1)) :
    ((tensorMonomialBasis K j k p : tensorPiece K j k) : TensorProduct K _ _)
      = monoTensor K j k p.1 p.2 := by
  unfold tensorMonomialBasis tensorPiece
  exact Module.Basis.coe_span_apply (monoTensor_linearIndependent (K := K) j k) p

theorem tensorPiece_finrank (j k : ℕ) :
    Module.finrank K (tensorPiece K j k) = (j + 1) * (k + 1) := by
  rw [Module.finrank_eq_card_basis (tensorMonomialBasis (K := K) j k)]
  simp [Fintype.card_prod]

/-! ### The Clebsch–Gordan map lands in the piece -/

lemma tensorF_pow_mem_tensorPiece (j k : ℕ) {x} (hx : x ∈ tensorPiece K j k) :
    ∀ m : ℕ, ((tensorF (K := K)) ^ m) x ∈ tensorPiece K j k := by
  intro m
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact tensorPiece_tensorF j k ih

lemma high_mem_tensorPiece (j k : ℕ) :
    ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) ∈ tensorPiece K j k := by
  have h := monoTensor_mem (K := K) j k ⟨j, Nat.lt_succ_self j⟩ ⟨k, Nat.lt_succ_self k⟩
  simpa [monoTensor] using h

lemma cgMap_spinWeightBasis [CharZero K] (j k : ℕ) (i : Fin (j + k + 1)) :
    cgMap K j k (spinWeightBasis (K := K) (j + k) i)
      = (tensorF (K := K) ^ (i : ℕ))
          ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
  rw [spinWeightBasis_apply, cgMap_spinWeight]

theorem cgMap_mem_tensorPiece [CharZero K] (j k : ℕ) (p : spinSpace K (j + k)) :
    cgMap K j k p ∈ tensorPiece K j k := by
  have hp : p = ∑ i : Fin (j + k + 1),
      (spinWeightBasis (K := K) (j + k)).repr p i • spinWeightBasis (K := K) (j + k) i :=
    ((spinWeightBasis (K := K) (j + k)).sum_repr p).symm
  rw [hp, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  rw [cgMap_spinWeightBasis]
  exact tensorF_pow_mem_tensorPiece j k (high_mem_tensorPiece j k) (i : ℕ)

/-! ### The second highest-weight vector -/

noncomputable def nextHigh (K : Type*) [Field K] (j k : ℕ) :
    TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1)
    - (MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)

lemma spinE_X0_pow_mul_X1 (a : ℕ) :
    spinE (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 : MvPolynomial (Fin 2) K)
      = MvPolynomial.X 0 ^ (a + 1) := by
  have h := spinE_X0_pow_mul_X1_pow (K := K) a 1
  simpa using h

lemma spinH_X0_pow_mul_X1 (a : ℕ) :
    spinH (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 : MvPolynomial (Fin 2) K)
      = ((a : K) - 1) • (MvPolynomial.X 0 ^ a * MvPolynomial.X 1) := by
  have h := spinH_X0_pow_mul_X1_pow (K := K) a 1
  simpa using h

theorem tensorE_nextHigh (hj : 1 ≤ j) (hk : 1 ≤ k) :
    tensorE (K := K) (nextHigh K j k) = 0 := by
  have hk' : k - 1 + 1 = k := by omega
  have hj' : j - 1 + 1 = j := by omega
  simp only [nextHigh, map_sub, tensorE_tmul, spinE_X0_pow, spinE_X0_pow_mul_X1]
  simp [hk', hj']

theorem tensorH_nextHigh (hj : 1 ≤ j) (hk : 1 ≤ k) :
    tensorH (K := K) (nextHigh K j k) = ((j : K) + (k : K) - 2) • nextHigh K j k := by
  have hk' : ((k - 1 : ℕ) : K) = (k : K) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hj' : ((j - 1 : ℕ) : K) = (j : K) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  simp only [nextHigh, map_sub, tensorH_tmul, spinH_X0_pow, spinH_X0_pow_mul_X1]
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  simp only [← add_smul]
  rw [hk', hj']
  rw [smul_sub]
  have h1 : (j : K) + ((k : K) - 1 - 1) = (j : K) + (k : K) - 2 := by ring
  have h2 : ((j : K) - 1 - 1) + (k : K) = (j : K) + (k : K) - 2 := by ring
  rw [h1, h2]

theorem nextHigh_mem_tensorPiece (hj : 1 ≤ j) (hk : 1 ≤ k) :
    nextHigh K j k ∈ tensorPiece K j k := by
  simp only [nextHigh]
  apply Submodule.sub_mem
  · have hk1 : k - (k - 1) = 1 := by omega
    simpa [hk1] using monoTensor_mem_nat (K := K) j k j (k - 1) (le_refl j) (by omega)
  · have hj1 : j - (j - 1) = 1 := by omega
    simpa [hj1] using monoTensor_mem_nat (K := K) j k (j - 1) k (by omega) (le_refl k)

theorem nextHigh_ne_zero [CharZero K] (hj : 1 ≤ j) (hk : 1 ≤ k) :
    nextHigh K j k ≠ 0 := by
  intro hzero
  let b := (MvPolynomial.basisMonomials (Fin 2) K).tensorProduct
    (MvPolynomial.basisMonomials (Fin 2) K)
  let idx1 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (monoIndex j ⟨j, Nat.lt_succ_self j⟩, monoIndex k ⟨k - 1, by omega⟩)
  let idx2 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (monoIndex j ⟨j - 1, by omega⟩, monoIndex k ⟨k, Nat.lt_succ_self k⟩)
  have hT1 : (MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1)
      = b idx1 := by
    have hb : b idx1
        = monoTensor K j k ⟨j, Nat.lt_succ_self j⟩ ⟨k - 1, by omega⟩ := by
      simp only [b, idx1]
      exact tensorBasis_apply_monoIndex (K := K) j k _ _
    rw [hb]
    have hk1 : k - (k - 1) = 1 := by omega
    simp [monoTensor, hk1]
  have hT2 : (MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)
      = b idx2 := by
    have hb : b idx2
        = monoTensor K j k ⟨j - 1, by omega⟩ ⟨k, Nat.lt_succ_self k⟩ := by
      simp only [b, idx2]
      exact tensorBasis_apply_monoIndex (K := K) j k _ _
    rw [hb]
    have hj1 : j - (j - 1) = 1 := by omega
    simp [monoTensor, hj1]
  simp only [nextHigh, sub_eq_zero] at hzero
  have hT : b idx1 = b idx2 := by rw [← hT1, ← hT2, hzero]
  have hne : idx1 ≠ idx2 := by
    intro h
    have hfst := congrArg Prod.fst h
    simp [idx1, idx2] at hfst
    have heq := monoIndex_injective j hfst
    have hv := congrArg Fin.val heq
    simp at hv
    omega
  have hrepr : b.repr (b idx1) = b.repr (b idx2) := by rw [hT]
  rw [Module.Basis.repr_self, Module.Basis.repr_self] at hrepr
  have hval := congrArg (fun f : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) →₀ K => f idx1) hrepr
  simp [hne] at hval

theorem mulTensor_nextHigh (hj : 1 ≤ j) (hk : 1 ≤ k) :
    mulTensor (K := K) (nextHigh K j k) = 0 := by
  have h : (MvPolynomial.X 0 ^ j * (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1) :
        MvPolynomial (Fin 2) K)
      = ((MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1) * MvPolynomial.X 0 ^ k :
        MvPolynomial (Fin 2) K) := by
    rw [← mul_assoc, ← pow_add, show j + (k - 1) = (j - 1) + k by omega, pow_add,
      mul_assoc, mul_comm (MvPolynomial.X 0 ^ k) (MvPolynomial.X 1), ← mul_assoc]
  simp only [nextHigh, map_sub, mulTensor_tmul]
  rw [h, sub_self]

theorem nextHigh_not_mem_range [CharZero K] (hj : 1 ≤ j) (hk : 1 ≤ k)
    (p : spinSpace K (j + k)) : cgMap K j k p ≠ nextHigh K j k := by
  intro h
  have hmul := congrArg (fun z => mulTensor (K := K) z) h
  rw [mulTensor_cgMap, mulTensor_nextHigh hj hk] at hmul
  have hp0 : p = 0 := Subtype.ext hmul
  have h0 : cgMap K j k p = 0 := by rw [hp0, map_zero]
  rw [h0] at h
  exact nextHigh_ne_zero hj hk h.symm

/-! ### The multiplicity-free dimension count -/

lemma finrank_sum_aux (j k : ℕ) (h : j ≤ k) :
    (j + 1) * (k + 1) = ∑ r ∈ Finset.range (j + 1), (j + k - 2 * r + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hle : j ≤ k := by omega
    have ih' := ih hle
    rw [Finset.sum_range_succ]
    have hshift : ∑ r ∈ Finset.range (j + 1), (j + 1 + k - 2 * r + 1)
        = (∑ r ∈ Finset.range (j + 1), (j + k - 2 * r + 1)) + (j + 1) := by
      have hterm : ∀ r ∈ Finset.range (j + 1),
          (j + 1 + k - 2 * r + 1) = (j + k - 2 * r + 1) + 1 := by
        intro r hr
        rw [Finset.mem_range] at hr
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      simp
    rw [hshift, ← ih']
    have hlast : j + 1 + k - 2 * (j + 1) + 1 = k - j := by omega
    rw [hlast]
    have h1 : (j + 1 + 1) * (k + 1) = (j + 1) * (k + 1) + (k + 1) := by ring
    rw [h1]
    omega

theorem tensorPiece_finrank_sum (j k : ℕ) :
    (j + 1) * (k + 1) = ∑ r ∈ Finset.range (min j k + 1), (j + k - 2 * r + 1) := by
  rcases le_total j k with hjk | hkj
  · rw [min_eq_left hjk]
    exact finrank_sum_aux j k hjk
  · rw [min_eq_right hkj, mul_comm]
    have h := finrank_sum_aux k j hkj
    rw [Nat.add_comm k j] at h
    exact h

theorem tensorPiece_finrank_eq_sum (j k : ℕ) :
    Module.finrank K (tensorPiece K j k)
      = ∑ r ∈ Finset.range (min j k + 1), (j + k - 2 * r + 1) := by
  rw [tensorPiece_finrank, tensorPiece_finrank_sum]

end YangMills
