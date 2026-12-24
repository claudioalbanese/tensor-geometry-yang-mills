import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp
import YangMills.PieceWeight
import YangMills.WeightSpace
import YangMills.CGGen

/-!
# YangMills.WeightProj

The weight projections of the graded piece `V_j ⊗ V_k`: on the monomial basis
they keep the vectors of a given `tensorH`-weight, they are polynomials in
`tensorH`, they add up to the identity, and they cut the `tensorF`-strings
(the top-weight projection of the `r`-th string is the highest-weight line).
-/

namespace YangMills

open scoped TensorProduct
open Finset

variable {K : Type*} [Field K]

/-! ### The weight projection -/

/-- the weight projection of the graded piece at the weight `2m - (j + k)`:
on the monomial basis it keeps the index pairs `(a, b)` with `a + b = m`. -/
noncomputable def weightProj (K : Type*) [Field K] (j k m : ℕ) :
    tensorPiece K j k →ₗ[K] tensorPiece K j k :=
  (tensorMonomialBasis K j k).constr K
    (fun p : Fin (j + 1) × Fin (k + 1) =>
      if (p.1 : ℕ) + (p.2 : ℕ) = m then tensorMonomialBasis K j k p else 0)

theorem weightProj_apply_basis (j k m : ℕ) (p : Fin (j + 1) × Fin (k + 1)) :
    weightProj K j k m (tensorMonomialBasis K j k p)
      = if (p.1 : ℕ) + (p.2 : ℕ) = m then tensorMonomialBasis K j k p else 0 := by
  rw [weightProj]
  exact (tensorMonomialBasis K j k).constr_basis K
    (fun p : Fin (j + 1) × Fin (k + 1) =>
      if (p.1 : ℕ) + (p.2 : ℕ) = m then tensorMonomialBasis K j k p else 0) p

/-! ### Local helpers -/

/-- The tensor square of the two-variable polynomial ring, abbreviated. -/
private abbrev VSq (K : Type*) [Field K] : Type _ :=
  TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)

/-- the `tensorH`-weight of a monomial basis element. -/
private lemma tensorH_tensorMonomialBasis (j k : ℕ) (p : Fin (j + 1) × Fin (k + 1)) :
    tensorH (K := K) ((tensorMonomialBasis K j k p : tensorPiece K j k) : VSq K)
      = ((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K)) •
        ((tensorMonomialBasis K j k p : tensorPiece K j k) : VSq K) := by
  simp only [tensorMonomialBasis_apply, tensorH_monoTensor]

/-- the difference of the weight of a monomial basis element and the scalar
`2 m - (j + k)` factors as twice the difference of the `ℕ`-weights. -/
private lemma weight_sub_scalar (j k m : ℕ) (p : Fin (j + 1) × Fin (k + 1)) :
    ((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K))
        - (((2 * m : ℕ) : K) - ((j + k : ℕ) : K))
      = (2 : K) * (((((p.1 : ℕ) + (p.2 : ℕ)) : ℕ) : K) - (m : K)) := by
  push_cast
  ring

/-- if `z` is an eigenvector of `tensorH` with eigenvalue `mu`, then each
monomial coefficient `c p` satisfies `c p * (w p - mu) = 0`. -/
private lemma coefficients_eigen (j k : ℕ) (z : tensorPiece K j k) (mu : K)
    (hz : tensorH (K := K) ((z : tensorPiece K j k) : VSq K)
      = mu • ((z : tensorPiece K j k) : VSq K)) :
    ∀ p : Fin (j + 1) × Fin (k + 1),
      (tensorMonomialBasis K j k).repr z p *
        (((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K)) - mu) = 0 := by
  intro p
  let B := tensorMonomialBasis K j k
  let c : Fin (j + 1) × Fin (k + 1) → K := fun q => B.repr z q
  let w : Fin (j + 1) × Fin (k + 1) → K :=
    fun q => ((2 * ((q.1 : ℕ) + (q.2 : ℕ)) : K) - ((j + k : ℕ) : K))
  have hsum : (z : VSq K) = ∑ q, c q • ((B q : tensorPiece K j k) : VSq K) := by
    have h := congrArg (Submodule.subtype (tensorPiece K j k)) (B.sum_repr z)
    simp only [map_sum, map_smul, Submodule.coe_subtype] at h
    exact h.symm
  have hH : ∑ q, (c q * w q) • ((B q : tensorPiece K j k) : VSq K) = mu • (z : VSq K) := by
    have h := congrArg (tensorH (K := K)) hsum
    rw [hz] at h
    rw [h, map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_smul, tensorH_tensorMonomialBasis, ← smul_smul]
  have hmu : ∑ q, (mu * c q) • ((B q : tensorPiece K j k) : VSq K) = mu • (z : VSq K) := by
    rw [hsum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [smul_smul]
  have hzero : ∑ q, (c q * (w q - mu)) • ((B q : tensorPiece K j k) : VSq K) = 0 := by
    have h1 : ∑ q, (c q * w q) • ((B q : tensorPiece K j k) : VSq K)
        - ∑ q, (mu * c q) • ((B q : tensorPiece K j k) : VSq K) = 0 :=
      sub_eq_zero.mpr (hH.trans hmu.symm)
    rw [← Finset.sum_sub_distrib] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro q _
    have hsub : c q * (w q - mu) = c q * w q - mu * c q := by ring
    rw [hsub]
    exact sub_smul (c q * w q) (mu * c q) ((B q : tensorPiece K j k) : VSq K)
  have hzero' : ∑ q, (c q * (w q - mu)) • monoTensor K j k q.1 q.2 = 0 := by
    rw [← hzero]
    apply Finset.sum_congr rfl
    intro q _
    simp only [B, tensorMonomialBasis_apply]
  have hcoeff := (Fintype.linearIndependent_iff.mp
      (monoTensor_linearIndependent (K := K) j k))
      (fun q => c q * (w q - mu)) hzero' p
  simpa only [B, c, w] using hcoeff

/-- the weight projection in terms of the monomial coefficients. -/
private lemma weightProj_eq_sum_repr (j k m : ℕ) (z : tensorPiece K j k) :
    weightProj K j k m z =
      ∑ p : Fin (j + 1) × Fin (k + 1),
        (if (p.1 : ℕ) + (p.2 : ℕ) = m then
            (tensorMonomialBasis K j k).repr z p else 0) •
          tensorMonomialBasis K j k p := by
  conv_lhs => rw [← (tensorMonomialBasis K j k).sum_repr z]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul, weightProj_apply_basis]
  by_cases hc : (p.1 : ℕ) + (p.2 : ℕ) = m
  · simp [hc]
  · simp [hc]

/-- a nonzero eigenvector of `tensorH` with an eigenvalue different from
`2 m - (j + k)` is killed by the weight projection. -/
private lemma weightProj_eq_zero_of_eigen [CharZero K] (j k m : ℕ) (z : tensorPiece K j k)
    {mu : K}
    (hz : tensorH (K := K) ((z : tensorPiece K j k) : VSq K)
      = mu • ((z : tensorPiece K j k) : VSq K))
    (hne : mu ≠ (((2 * m : ℕ) : K) - ((j + k : ℕ) : K))) :
    weightProj K j k m z = 0 := by
  rw [weightProj_eq_sum_repr]
  have hcoeff := coefficients_eigen (K := K) j k z mu hz
  apply Finset.sum_eq_zero
  intro p _
  by_cases hc : (p.1 : ℕ) + (p.2 : ℕ) = m
  · have hw : ((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K))
        = (((2 * m : ℕ) : K) - ((j + k : ℕ) : K)) := by
      have hcK : ((p.1 : ℕ) : K) + ((p.2 : ℕ) : K) = (m : K) := by
        rw [← Nat.cast_add, hc]
      push_cast
      rw [hcK]
    have hwne : ((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K)) - mu ≠ 0 := by
      rw [hw]
      exact sub_ne_zero.mpr (Ne.symm hne)
    have hcp : (tensorMonomialBasis K j k).repr z p = 0 := by
      rcases mul_eq_zero.mp (hcoeff p) with h | h
      · exact h
      · exact absurd h hwne
    simp [hc, hcp]
  · simp [hc]

/-- the projection lands in the weight space. -/
theorem tensorH_weightProj (j k m : ℕ) (z : tensorPiece K j k) :
    tensorH (K := K) ((weightProj K j k m z : tensorPiece K j k) :
        TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      = (((2 * m : ℕ) : K) - ((j + k : ℕ) : K)) •
          ((weightProj K j k m z : tensorPiece K j k) :
            TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) := by
  let L : tensorPiece K j k →ₗ[K] VSq K :=
    (tensorH (K := K)).comp (tensorPiece K j k).subtype
  let sc : K := ((2 * m : ℕ) : K) - ((j + k : ℕ) : K)
  have hmap : L.comp (weightProj K j k m)
      = sc • ((tensorPiece K j k).subtype.comp (weightProj K j k m)) := by
    apply (tensorMonomialBasis K j k).ext
    intro p
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, weightProj_apply_basis]
    by_cases hc : (p.1 : ℕ) + (p.2 : ℕ) = m
    · rw [ite_eq_left hc]
      dsimp only [L]
      rw [LinearMap.comp_apply, Submodule.subtype_apply, tensorH_tensorMonomialBasis]
      congr 1
      dsimp only [sc]
      have hcK : ((p.1 : ℕ) : K) + ((p.2 : ℕ) : K) = (m : K) := by
        rw [← Nat.cast_add, hc]
      push_cast
      rw [hcK]
    · simp [hc]
  have hz := congrArg (fun f : tensorPiece K j k →ₗ[K] VSq K => f z) hmap
  simpa only [L, sc, LinearMap.comp_apply, LinearMap.smul_apply,
    Submodule.subtype_apply] using hz

theorem weightProj_idem (j k m : ℕ) (z : tensorPiece K j k) :
    weightProj K j k m (weightProj K j k m z) = weightProj K j k m z := by
  have hmap : (weightProj K j k m).comp (weightProj K j k m) = weightProj K j k m := by
    apply (tensorMonomialBasis K j k).ext
    intro p
    rw [LinearMap.comp_apply, weightProj_apply_basis]
    by_cases hc : (p.1 : ℕ) + (p.2 : ℕ) = m
    · simp [hc, weightProj_apply_basis]
    · simp [hc]
  have hz := congrArg (fun f : tensorPiece K j k →ₗ[K] tensorPiece K j k => f z) hmap
  simpa only [LinearMap.comp_apply] using hz

/-- the projections are an orthogonal (weight) decomposition of the identity. -/
theorem sum_weightProj (j k : ℕ) (z : tensorPiece K j k) :
    ∑ m ∈ Finset.range (j + k + 1), weightProj K j k m z = z := by
  have hmap : (∑ m ∈ Finset.range (j + k + 1), weightProj K j k m) = LinearMap.id := by
    apply (tensorMonomialBasis K j k).ext
    intro p
    simp only [LinearMap.sum_apply, LinearMap.id_apply, weightProj_apply_basis]
    have hmem : (p.1 : ℕ) + (p.2 : ℕ) ∈ Finset.range (j + k + 1) := by
      rw [Finset.mem_range]
      have h1 : (p.1 : ℕ) ≤ j := Nat.le_of_lt_succ p.1.2
      have h2 : (p.2 : ℕ) ≤ k := Nat.le_of_lt_succ p.2.2
      omega
    rw [Finset.sum_eq_single ((p.1 : ℕ) + (p.2 : ℕ))]
    · simp
    · intro b _ hb
      rw [ite_eq_right (by
        intro hEq
        exact hb hEq.symm)]
    · intro hnot
      exact absurd hmem hnot
  have hz := congrArg (fun f : tensorPiece K j k →ₗ[K] tensorPiece K j k => f z) hmap
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using hz

/-- a weight vector of weight `2m - (j+k)` is fixed by the projection. -/
theorem weightProj_eq_self_of_eigen [CharZero K] (j k m : ℕ) (z : tensorPiece K j k)
    (hz : tensorH (K := K) (z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      = (((2 * m : ℕ) : K) - ((j + k : ℕ) : K)) •
          (z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))) :
    weightProj K j k m z = z := by
  rw [weightProj_eq_sum_repr]
  have hcoeff := coefficients_eigen (K := K) j k z
    (((2 * m : ℕ) : K) - ((j + k : ℕ) : K)) hz
  conv_rhs => rw [← (tensorMonomialBasis K j k).sum_repr z]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hc : (p.1 : ℕ) + (p.2 : ℕ) = m
  · simp [hc]
  · have hwne : ((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K))
        - (((2 * m : ℕ) : K) - ((j + k : ℕ) : K)) ≠ 0 := by
      rw [weight_sub_scalar]
      apply mul_ne_zero
      · exact_mod_cast (show (2 : ℕ) ≠ 0 by norm_num)
      · rw [sub_ne_zero]
        intro h
        exact hc (Nat.cast_injective h)
    have hcp : (tensorMonomialBasis K j k).repr z p = 0 := by
      rcases mul_eq_zero.mp (hcoeff p) with h | h
      · exact h
      · exact absurd h hwne
    simp [hc, hcp]

/-- conversely: a vector fixed by the projection is an eigenvector of that weight. -/
theorem eigen_of_weightProj_eq_self (j k m : ℕ) (z : tensorPiece K j k)
    (hz : weightProj K j k m z = z) :
    tensorH (K := K) (z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      = (((2 * m : ℕ) : K) - ((j + k : ℕ) : K)) •
          (z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) := by
  have h := tensorH_weightProj (K := K) j k m z
  rw [hz] at h
  exact h

/-- the top-weight projection of the `r`-th highest-weight vector is itself. -/
theorem weightProj_topVec [CharZero K] (j k r : ℕ) (hr : r ≤ min j k) :
    weightProj K j k (j + k - r)
        ⟨topVec K j k r, topVec_mem_tensorPiece j k r hr⟩
      = ⟨topVec K j k r, topVec_mem_tensorPiece j k r hr⟩ := by
  apply weightProj_eq_self_of_eigen
  rw [tensorH_topVec (K := K) j k r hr]
  congr 1
  have hrjk : r ≤ j + k := by
    have h1 : r ≤ j := le_trans hr (min_le_left j k)
    omega
  have hcast : ((2 * (j + k - r) : ℕ) : K)
      = (2 : K) * ((j : K) + (k : K) - (r : K)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hrjk, Nat.cast_add]
  rw [hcast, Nat.cast_add]
  ring

/-! ### Stretch: the rank of the projection and the `tensorF`-strings -/

/-- the weight multiplicity formula again, now as the rank of the projection. -/
theorem finrank_range_weightProj [CharZero K] (j k m : ℕ) :
    Module.finrank K ↥(LinearMap.range (weightProj K j k m))
      = (Finset.univ.filter (fun p : Fin (j + 1) × Fin (k + 1) =>
          (p.1 : ℕ) + (p.2 : ℕ) = m)).card := by
  classical
  set S : Finset (Fin (j + 1) × Fin (k + 1)) :=
    Finset.univ.filter (fun p : Fin (j + 1) × Fin (k + 1) =>
      (p.1 : ℕ) + (p.2 : ℕ) = m) with hS
  let f : ↥S → tensorPiece K j k :=
    fun q => tensorMonomialBasis K j k q.val
  have hspan : LinearMap.range (weightProj K j k m) = Submodule.span K (Set.range f) := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      rw [weightProj_eq_sum_repr]
      apply Submodule.sum_mem
      intro p _
      by_cases hc : (p.1 : ℕ) + (p.2 : ℕ) = m
      · rw [ite_eq_left hc]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨⟨p, by simp [hS, hc]⟩, rfl⟩
      · rw [ite_eq_right hc, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      refine ⟨tensorMonomialBasis K j k q.val, ?_⟩
      rw [weightProj_apply_basis]
      have hq : (q.val.1 : ℕ) + (q.val.2 : ℕ) = m := by
        have hmem : q.val ∈ Finset.univ.filter (fun p : Fin (j + 1) × Fin (k + 1) =>
            (p.1 : ℕ) + (p.2 : ℕ) = m) := by
          rw [← hS]
          exact q.property
        exact (Finset.mem_filter.mp hmem).2
      rw [ite_eq_left hq]
  rw [hspan]
  have hli : LinearIndependent K f := by
    have h := (tensorMonomialBasis K j k).linearIndependent.comp
      (fun q : ↥S => q.val) Subtype.val_injective
    simpa only [Function.comp_def, f] using h
  rw [finrank_span_eq_card hli, Fintype.card_coe]

/-- the projections sum to the identity on each string: the top part of `f^i topVec r`
is fixed for `i = 0` and killed by `weightProj (j + k - r)` for `i > 0`. -/
theorem weightProj_tensorF_pow_topVec [CharZero K] (j k r i : ℕ) (hr : r ≤ min j k)
    (hi : i ≤ j + k - 2 * r) :
    (i = 0 → weightProj K j k (j + k - r)
        ⟨((tensorF (K := K)) ^ i) (topVec K j k r),
          tensorF_pow_mem_tensorPiece j k (topVec_mem_tensorPiece j k r hr) i⟩
      = ⟨((tensorF (K := K)) ^ i) (topVec K j k r),
          tensorF_pow_mem_tensorPiece j k (topVec_mem_tensorPiece j k r hr) i⟩) ∧
    (0 < i → weightProj K j k (j + k - r)
        ⟨((tensorF (K := K)) ^ i) (topVec K j k r),
          tensorF_pow_mem_tensorPiece j k (topVec_mem_tensorPiece j k r hr) i⟩ = 0) := by
  have _ := hi
  constructor
  · intro h0
    subst i
    simpa using weightProj_topVec (K := K) j k r hr
  · intro hi0
    refine weightProj_eq_zero_of_eigen (K := K) j k (j + k - r)
      (mu := ((j : K) + (k : K) - 2 * (r : K)) - 2 * (i : K))
      ⟨((tensorF (K := K)) ^ i) (topVec K j k r),
        tensorF_pow_mem_tensorPiece j k (topVec_mem_tensorPiece j k r hr) i⟩ ?_ ?_
    · simpa using tensorH_tensorF_pow_topVec (K := K) j k r i hr
    · intro hEq
      have hrjk : r ≤ j + k := by
        have h1 : r ≤ j := le_trans hr (min_le_left j k)
        omega
      have hsc : (((2 * (j + k - r) : ℕ) : K) - ((j + k : ℕ) : K))
          = (j : K) + (k : K) - 2 * (r : K) := by
        have hcast : ((2 * (j + k - r) : ℕ) : K)
            = (2 : K) * ((j : K) + (k : K) - (r : K)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hrjk, Nat.cast_add]
        rw [hcast, Nat.cast_add]
        ring
      rw [hsc] at hEq
      have hzero : (2 : K) * (i : K) = 0 := by
        have h' := congrArg
          (fun x : K => ((j : K) + (k : K) - 2 * (r : K)) - x) hEq
        simp only [sub_self] at h'
        rw [show ((j : K) + (k : K) - 2 * (r : K))
            - (((j : K) + (k : K) - 2 * (r : K)) - 2 * (i : K))
            = 2 * (i : K) by ring] at h'
        exact h'
      have hiK : (i : K) ≠ 0 := by
        exact_mod_cast (show i ≠ 0 by omega)
      exact (mul_ne_zero (by exact_mod_cast (show (2 : ℕ) ≠ 0 by norm_num)) hiK) hzero

end YangMills
