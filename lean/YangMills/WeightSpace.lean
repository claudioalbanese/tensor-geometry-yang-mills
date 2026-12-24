import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp
import YangMills.PieceWeight

/-!
# YangMills.WeightSpace

The `tensorH`-weight spaces of the graded piece `V_j ⊗ V_k`: their dimensions
are the multiplicities of the weights `j+k-2r` of the tensor square, the
algebraic content of `V_j ⊗ V_k = ⊕_r V_{j+k-2r}`.

## Main results

* `YangMills.weightSpace`: the `tensorH`-weight space of the tensor square at the
  weight `2m - (j+k)`.
* `YangMills.mem_weightSpace`: membership criterion for `weightSpace`.
* `YangMills.finrank_weightSpace`: the dimension of the weight space inside the
  graded piece is the number of monomial pairs `(a,b)` with `a + b = m`.
* `YangMills.card_weightPairs`: the trapezoid count `min j m + 1 - (m - k)`.
* `YangMills.sum_finrank_weightSpace`: summing the multiplicities over the weights
  recovers the dimension `(j+1)(k+1)`.
* `YangMills.finrank_weightSpace_top`: the top weight `j+k` has multiplicity `1`.
* `YangMills.finrank_weightSpace_eq`: the weight `j+k-2r` has multiplicity `r + 1`
  for `r ≤ min j k`.
-/

namespace YangMills

open scoped TensorProduct
open Finset

/-! ### The weight space -/

/-- the `tensorH`-weight space of the tensor square at the weight `2m - (j+k)`. -/
noncomputable def weightSpace (K : Type*) [Field K] (j k m : ℕ) :
    Submodule K (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) where
  carrier := {z | tensorH (K := K) z = (((2 * m : ℕ) : K) - ((j + k : ℕ) : K)) • z}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, smul_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_smul, ha, smul_smul, smul_smul, mul_comm]

variable {K : Type*} [Field K]

theorem mem_weightSpace (j k m : ℕ)
    (z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    z ∈ weightSpace K j k m ↔
      tensorH (K := K) z = (((2 * m : ℕ) : K) - ((j + k : ℕ) : K)) • z :=
  Iff.rfl

/-! ### The monomial weights of a fixed weight -/

private lemma monoTensor_mem_weightSpace (j k m : ℕ) (a : Fin (j + 1)) (b : Fin (k + 1))
    (hab : (a : ℕ) + (b : ℕ) = m) :
    monoTensor K j k a b ∈ weightSpace K j k m := by
  rw [mem_weightSpace, tensorH_monoTensor]
  have hcast : (((a : ℕ) : K) + ((b : ℕ) : K)) = (m : K) := by
    rw [← Nat.cast_add, hab]
  have hsc : ((2 * (((a : ℕ) : K) + ((b : ℕ) : K)) : K) - ((j + k : ℕ) : K))
      = ((2 * m : ℕ) : K) - ((j + k : ℕ) : K) := by
    rw [hcast]
    push_cast
    ring
  rw [hsc]

/-- **the multiplicity of the weight `2m - (j+k)`**: the dimension of the weight
space inside the graded piece is the number of monomial pairs `(a,b)` with
`a + b = m`. -/
theorem finrank_weightSpace [CharZero K] (j k m : ℕ) :
    Module.finrank K ↥(weightSpace K j k m ⊓ tensorPiece K j k)
      = (Finset.univ.filter (fun p : Fin (j + 1) × Fin (k + 1) =>
          (p.1 : ℕ) + (p.2 : ℕ) = m)).card := by
  classical
  set S : Finset (Fin (j + 1) × Fin (k + 1)) :=
    Finset.univ.filter (fun p : Fin (j + 1) × Fin (k + 1) => (p.1 : ℕ) + (p.2 : ℕ) = m) with hS
  let g : ↥S → TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    fun p => monoTensor K j k p.val.1 p.val.2
  have hli : LinearIndependent K g := by
    have h := (monoTensor_linearIndependent (K := K) j k).comp
      (Subtype.val : ↥S → Fin (j + 1) × Fin (k + 1)) Subtype.val_injective
    simpa [g, Function.comp_def] using h
  have hspan : weightSpace K j k m ⊓ tensorPiece K j k
      = Submodule.span K (Set.range g) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨hzW, hzP⟩ := Submodule.mem_inf.mp hz
      let B := tensorMonomialBasis K j k
      let x : tensorPiece K j k := ⟨z, hzP⟩
      let c : Fin (j + 1) × Fin (k + 1) → K := fun p => B.repr x p
      let w : Fin (j + 1) × Fin (k + 1) → K :=
        fun p => ((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K))
      let mu : K := ((2 * m : ℕ) : K) - ((j + k : ℕ) : K)
      have hmu : tensorH (K := K) z = mu • z :=
        (mem_weightSpace (K := K) j k m z).mp hzW
      have hsum : ∑ p, c p • monoTensor K j k p.1 p.2 = z := by
        have h := congrArg (Submodule.subtype (tensorPiece K j k)) (B.sum_repr x)
        simp only [map_sum, map_smul, Submodule.coe_subtype] at h
        have hx : (x : TensorProduct K (MvPolynomial (Fin 2) K)
            (MvPolynomial (Fin 2) K)) = z := rfl
        rw [hx] at h
        rw [← h]
        apply Finset.sum_congr rfl
        intro p _
        rw [tensorMonomialBasis_apply]
      have hH : ∑ p, (c p * w p) • monoTensor K j k p.1 p.2 = mu • z := by
        have h := congrArg (tensorH (K := K)) hsum
        rw [map_sum, hmu] at h
        rw [← h]
        apply Finset.sum_congr rfl
        intro p _
        rw [map_smul, tensorH_monoTensor, smul_smul]
      have hmu2 : ∑ p, (mu * c p) • monoTensor K j k p.1 p.2 = mu • z := by
        rw [← hsum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [smul_smul]
      have hzero : ∑ p, (c p * (w p - mu)) • monoTensor K j k p.1 p.2 = 0 := by
        have h1 : ∑ p, (c p * w p) • monoTensor K j k p.1 p.2
            - ∑ p, (mu * c p) • monoTensor K j k p.1 p.2 = 0 :=
          sub_eq_zero.mpr (hH.trans hmu2.symm)
        rw [← Finset.sum_sub_distrib] at h1
        rw [← h1]
        apply Finset.sum_congr rfl
        intro p _
        have hsub : c p * (w p - mu) = c p * w p - mu * c p := by ring
        rw [hsub]
        exact sub_smul (c p * w p) (mu * c p) (monoTensor K j k p.1 p.2)
      have hcoeff : ∀ p, c p * (w p - mu) = 0 :=
        (Fintype.linearIndependent_iff.mp (monoTensor_linearIndependent (K := K) j k))
          (fun p => c p * (w p - mu)) hzero
      have houtside : ∀ p, p ∉ S → c p = 0 := by
        intro p hpnot
        have hne_nat : (p.1 : ℕ) + (p.2 : ℕ) ≠ m := by
          intro hEq
          exact hpnot (by simp [hS, hEq])
        have hval : w p - mu
            = (2 : K) * ((((p.1 : ℕ) + (p.2 : ℕ) : ℕ) : K) - (m : K)) := by
          simp only [w, mu]
          push_cast
          ring
        have hne : w p - mu ≠ 0 := by
          rw [hval]
          have h1 : ((((p.1 : ℕ) + (p.2 : ℕ) : ℕ) : K)) ≠ (m : K) := by
            intro hh
            exact hne_nat (Nat.cast_injective hh)
          exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1)
        rcases mul_eq_zero.mp (hcoeff p) with hc | hw
        · exact hc
        · exact absurd hw hne
      have hsumS : ∑ p ∈ S, c p • monoTensor K j k p.1 p.2 = z := by
        rw [← hsum]
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro p _ hpnot
        rw [houtside p hpnot, zero_smul]
      rw [← hsumS]
      refine Submodule.sum_mem _ ?_
      intro p hp
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      refine Submodule.mem_inf.mpr ⟨?_, monoTensor_mem j k p.val.1 p.val.2⟩
      have hp : (p.val.1 : ℕ) + (p.val.2 : ℕ) = m := by
        have h2 : (p.val : Fin (j + 1) × Fin (k + 1)) ∈
            Finset.univ.filter (fun q : Fin (j + 1) × Fin (k + 1) =>
              (q.1 : ℕ) + (q.2 : ℕ) = m) := p.property
        exact (Finset.mem_filter.mp h2).2
      exact monoTensor_mem_weightSpace j k m p.val.1 p.val.2 hp
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-! ### Counting the monomial pairs of a fixed weight -/

/-- the trapezoid form: the number of pairs `(a, b)` with `a ≤ j`, `b ≤ k`,
`a + b = m`, namely `min j m + 1 - (m - k)` (with truncation). -/
theorem card_weightPairs (j k m : ℕ) :
    (Finset.univ.filter (fun p : Fin (j + 1) × Fin (k + 1) =>
        (p.1 : ℕ) + (p.2 : ℕ) = m)).card
      = min j m + 1 - (m - k) := by
  classical
  have hcard := Finset.card_bij
    (s := Finset.univ.filter (fun p : Fin (j + 1) × Fin (k + 1) =>
      (p.1 : ℕ) + (p.2 : ℕ) = m))
    (t := Finset.Icc (m - k) (min j m))
    (i := fun p _ => (p.1 : ℕ))
    (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have h1 : (p.1 : ℕ) ≤ j := Nat.le_of_lt_succ p.1.2
      have h2 : (p.2 : ℕ) ≤ k := Nat.le_of_lt_succ p.2.2
      simp only [Finset.mem_Icc]
      constructor <;> omega)
    (by
      intro p₁ hp₁ p₂ hp₂ h
      have h1 : (p₁.1 : ℕ) = (p₂.1 : ℕ) := h
      have hm₁ : (p₁.1 : ℕ) + (p₁.2 : ℕ) = m := by simpa using hp₁
      have hm₂ : (p₂.1 : ℕ) + (p₂.2 : ℕ) = m := by simpa using hp₂
      have h2 : (p₁.2 : ℕ) = (p₂.2 : ℕ) := by omega
      exact Prod.ext (Fin.ext h1) (Fin.ext h2))
    (by
      rintro a ha
      simp only [Finset.mem_Icc] at ha
      obtain ⟨hlo, hhi⟩ := ha
      have haj : a ≤ j := le_trans hhi (min_le_left _ _)
      have ham : a ≤ m := le_trans hhi (min_le_right _ _)
      have hak : m - a ≤ k := by omega
      refine ⟨(⟨a, by omega⟩, ⟨m - a, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show a + (m - a) = m
      omega)
  rw [hcard]
  simp

/-! ### The total dimension -/

/-- the total dimension: summing the multiplicities over the weights gives `(j+1)(k+1)`. -/
theorem sum_finrank_weightSpace [CharZero K] (j k : ℕ) :
    ∑ m ∈ Finset.range (j + k + 1),
        Module.finrank K ↥(weightSpace K j k m ⊓ tensorPiece K j k)
      = (j + 1) * (k + 1) := by
  classical
  rw [Finset.sum_congr rfl (fun m _ => finrank_weightSpace (K := K) j k m)]
  have hmaps : ((Finset.univ : Finset (Fin (j + 1) × Fin (k + 1))) : Set _).MapsTo
      (fun p : Fin (j + 1) × Fin (k + 1) => (p.1 : ℕ) + (p.2 : ℕ))
      (Finset.range (j + k + 1)) := by
    intro p _
    simp only [Finset.mem_coe, Finset.mem_range]
    have h1 : (p.1 : ℕ) ≤ j := Nat.le_of_lt_succ p.1.2
    have h2 : (p.2 : ℕ) ≤ k := Nat.le_of_lt_succ p.2.2
    omega
  have h := Finset.card_eq_sum_card_fiberwise hmaps
  have hcarduniv : (Finset.univ : Finset (Fin (j + 1) × Fin (k + 1))).card
      = (j + 1) * (k + 1) := by
    rw [Finset.card_univ]
    simp [Fintype.card_prod]
  rw [← hcarduniv, ← h]

/-! ### Stretch: top weight and the trapezoid multiplicities -/

/-- the weight space of top weight `j+k` in the piece is the line of the highest-weight vector. -/
theorem finrank_weightSpace_top [CharZero K] (j k : ℕ) :
    Module.finrank K ↥(weightSpace K j k (j + k) ⊓ tensorPiece K j k) = 1 := by
  rw [finrank_weightSpace, card_weightPairs]
  have hmin : min j (j + k) = j := by
    rw [min_eq_left]
    omega
  rw [hmin]
  omega

/-- the weight `j+k-2r` (i.e. `m = j+k-r`) has multiplicity `r + 1` for
`r ≤ min j k`. -/
theorem finrank_weightSpace_eq [CharZero K] (j k r : ℕ) (hr : r ≤ min j k) :
    Module.finrank K ↥(weightSpace K j k (j + k - r) ⊓ tensorPiece K j k) = r + 1 := by
  rw [finrank_weightSpace, card_weightPairs]
  have hrj : r ≤ j := le_trans hr (min_le_left _ _)
  have hrk : r ≤ k := le_trans hr (min_le_right _ _)
  have hmin : min j (j + k - r) = j := by
    rw [min_eq_left]
    omega
  rw [hmin]
  omega

end YangMills
