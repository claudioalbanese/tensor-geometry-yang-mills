import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp
import YangMills.CGDet

/-!
# YangMills.CGGen

The general highest-weight vectors of the tensor square: the powers
`detPow r` of the determinant vector `D = X 0 ⊗ X 1 - X 1 ⊗ X 0` and the
vectors `topVec j k r = D ^ r (X 0 ^ (j - r) ⊗ X 0 ^ (k - r))` of weight
`j + k - 2 r`, for the whole range `r ≤ min j k` — the highest-weight vectors
of all the summands of the Clebsch–Gordan decomposition.

## Main results

* `YangMills.detPow`: the `r`-th power of the determinant vector.
* `YangMills.tensorE_detPow`, `YangMills.tensorH_detPow`, `YangMills.mulTensor_detPow`:
  `D ^ r` is annihilated by the diagonal `sl₂` action and is primitive.
* `YangMills.detPow_ne_zero`, `YangMills.detPow_mem_tensorPiece`.
* `YangMills.topVec`: the highest-weight vector of weight `j + k - 2 r`.
* `YangMills.tensorE_topVec`, `YangMills.tensorH_topVec`, `YangMills.mulTensor_topVec`,
  `YangMills.topVec_ne_zero`, `YangMills.topVec_mem_tensorPiece`,
  `YangMills.topVec_not_mem_range_cgMap`.
-/

namespace YangMills

open scoped TensorProduct
open Finset

variable {K : Type*} [Field K]

/-! ### Local helpers -/

/-- The diagonal `e` on a monomial pure tensor. -/
private lemma tensorE_X0X1_tmul (a b c d : ℕ) :
    tensorE (K := K)
      ((MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ c * MvPolynomial.X 1 ^ d))
      = (b : K) • ((MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ (b - 1)) ⊗ₜ[K]
            (MvPolynomial.X 0 ^ c * MvPolynomial.X 1 ^ d))
        + (d : K) • ((MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) ⊗ₜ[K]
            (MvPolynomial.X 0 ^ (c + 1) * MvPolynomial.X 1 ^ (d - 1))) := by
  rw [tensorE_tmul, spinE_X0_pow_mul_X1_pow, spinE_X0_pow_mul_X1_pow,
    TensorProduct.tmul_smul]
  rfl

/-- The basic binomial cancellation `(b+1) C(r, b+1) = (r - b) C(r, b)`. -/
private lemma coeff_cancel (r b : ℕ) :
    ((Nat.choose r (b + 1) : K) * ((-1 : K) ^ (b + 1))) * (((b + 1 : ℕ)) : K)
      + ((Nat.choose r b : K) * ((-1 : K) ^ b)) * (((r - b : ℕ)) : K) = 0 := by
  have hnat : Nat.choose r (b + 1) * (b + 1) = Nat.choose r b * (r - b) :=
    Nat.choose_succ_right_eq r b
  have hcast : (Nat.choose r (b + 1) : K) * (((b + 1 : ℕ)) : K)
      = (Nat.choose r b : K) * (((r - b : ℕ)) : K) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
  have hsign : ((-1 : K) ^ (b + 1)) = - ((-1 : K) ^ b) := by rw [pow_succ]; ring
  rw [hsign]
  calc ((Nat.choose r (b + 1) : K) * -((-1 : K) ^ b)) * (((b + 1 : ℕ)) : K)
        + ((Nat.choose r b : K) * ((-1 : K) ^ b)) * (((r - b : ℕ)) : K)
      = -(((Nat.choose r (b + 1) : K) * (((b + 1 : ℕ)) : K)) * ((-1 : K) ^ b))
        + ((Nat.choose r b : K) * (((r - b : ℕ)) : K)) * ((-1 : K) ^ b) := by ring
    _ = 0 := by rw [hcast]; ring

/-- The general cancellation of the two families of first-order terms: if the shifted first
family matches the second family, the full sum vanishes. -/
private lemma cancel_sum (r : ℕ)
    (f S : ℕ → TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hS : ∀ b, b < r → S (b + 1) = f b) :
    (∑ a ∈ Finset.range (r + 1),
      ((Nat.choose r a : K) * ((-1 : K) ^ a)) •
        (((a : K) • S a) + (((r - a : ℕ) : K) • f a))) = 0 := by
  let P : ℕ → K := fun a => (Nat.choose r a : K) * ((-1 : K) ^ a)
  change (∑ a ∈ Finset.range (r + 1),
      P a • (((a : K) • S a) + (((r - a : ℕ) : K) • f a))) = 0
  have hsplit : ∀ a : ℕ,
      P a • (((a : K) • S a) + (((r - a : ℕ) : K) • f a))
        = (P a * (a : K)) • S a + (P a * (((r - a : ℕ) : K))) • f a := by
    intro a
    rw [smul_add, smul_smul, smul_smul]
  simp only [hsplit]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ a ∈ Finset.range (r + 1), (P a * (a : K)) • S a)
      = ∑ b ∈ Finset.range r, (P (b + 1) * (((b + 1 : ℕ)) : K)) • f b := by
    rw [Finset.sum_range_succ']
    have h0 : (P 0 * ((0 : ℕ) : K)) • S 0 = 0 := by simp
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_range] at hb
    rw [hS b hb]
  have h2 : (∑ a ∈ Finset.range (r + 1), (P a * (((r - a : ℕ) : K))) • f a)
      = ∑ b ∈ Finset.range r, (P b * (((r - b : ℕ) : K))) • f b := by
    rw [Finset.sum_range_succ]
    have hr : (P r * (((r - r : ℕ) : K))) • f r = 0 := by simp
    rw [hr, add_zero]
  rw [h1, h2, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro b _
  rw [← add_smul]
  have hco' : P (b + 1) * (((b + 1 : ℕ)) : K) + P b * (((r - b : ℕ)) : K) = 0 :=
    coeff_cancel (K := K) r b
  rw [hco', zero_smul]

/-- The alternating binomial sum vanishes for `r ≥ 1`. -/
private lemma alt_choose_sum (r : ℕ) (hr : 1 ≤ r) :
    (∑ a ∈ Finset.range (r + 1), (Nat.choose r a : K) * ((-1 : K) ^ a)) = 0 := by
  have hadd := add_pow (1 : K) (-1) r
  rw [show (1 : K) + (-1) = 0 by ring, zero_pow (Nat.pos_iff_ne_zero.mp hr)] at hadd
  rw [hadd]
  rw [← Finset.sum_range_reflect
    (fun m => (1 : K) ^ m * (-1 : K) ^ (r - m) * (Nat.choose r m : K)) (r + 1)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  have h1 : r + 1 - 1 - a = r - a := by omega
  rw [h1]
  have h2 : r - (r - a) = a := by omega
  rw [h2, one_pow]
  have har : a ≤ r := by omega
  rw [Nat.choose_symm har]
  ring

/-! ### The powers of the determinant vector -/

/-- the `r`-th power of the determinant vector: `D^r = ∑_a C(r,a)(-1)^a (X0^{r-a} X1^a) ⊗ (X0^a X1^{r-a})`. -/
noncomputable def detPow (K : Type*) [Field K] (r : ℕ) :
    TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  ∑ a ∈ Finset.range (r + 1), ((Nat.choose r a : K) * ((-1 : K) ^ a)) •
    ((MvPolynomial.X 0 ^ (r - a) * MvPolynomial.X 1 ^ a) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (r - a)))

theorem detPow_zero : detPow K 0 = (1 : MvPolynomial (Fin 2) K) ⊗ₜ[K] 1 := by
  simp [detPow]

theorem detPow_one : detPow K 1 = detVec K := by
  rw [detPow, Finset.sum_range_succ, Finset.sum_range_one]
  simp [detVec]
  rw [TensorProduct.smul_tmul', neg_one_smul K, TensorProduct.neg_tmul, sub_eq_add_neg]

theorem tensorE_detPow (r : ℕ) : tensorE (K := K) (detPow K r) = 0 := by
  have hE : tensorE (K := K) (detPow K r)
      = ∑ a ∈ Finset.range (r + 1),
          ((Nat.choose r a : K) * ((-1 : K) ^ a)) •
            (((a : K) • ((MvPolynomial.X 0 ^ (r - a + 1) * MvPolynomial.X 1 ^ (a - 1)) ⊗ₜ[K]
                (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (r - a))))
              + (((r - a : ℕ) : K) • ((MvPolynomial.X 0 ^ (r - a) * MvPolynomial.X 1 ^ a) ⊗ₜ[K]
                (MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ (r - a - 1))))) := by
    unfold detPow
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul, tensorE_X0X1_tmul]
  rw [hE]
  refine cancel_sum (K := K) r
    (fun a => (MvPolynomial.X 0 ^ (r - a) * MvPolynomial.X 1 ^ a) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ (r - a - 1)))
    (fun a => (MvPolynomial.X 0 ^ (r - a + 1) * MvPolynomial.X 1 ^ (a - 1)) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (r - a))) ?_
  intro b _
  have h1 : r - (b + 1) + 1 = r - b := by omega
  have h2 : b + 1 - 1 = b := by omega
  have h3 : r - (b + 1) = r - b - 1 := by omega
  rw [h1, h2, h3]

theorem tensorH_detPow (r : ℕ) : tensorH (K := K) (detPow K r) = 0 := by
  unfold detPow
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul, tensorH_X0_pow_mul_tmul]
  have hcoef : ((r - a : ℕ) : K) + (a : K) - (a : K) - ((r - a : ℕ) : K) = 0 := by ring
  rw [hcoef, zero_smul, smul_zero]

theorem mulTensor_detPow (r : ℕ) (h0 : 0 < r) :
    mulTensor (K := K) (detPow K r) = 0 := by
  unfold detPow
  rw [map_sum]
  have hterm : ∀ a ∈ Finset.range (r + 1),
      mulTensor (K := K) (((Nat.choose r a : K) * ((-1 : K) ^ a)) •
        ((MvPolynomial.X 0 ^ (r - a) * MvPolynomial.X 1 ^ a) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (r - a))))
      = ((Nat.choose r a : K) * ((-1 : K) ^ a)) •
          (MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ r) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [map_smul, mulTensor_tmul]
    congr 1
    have h1 : r - a + a = r := by omega
    have h2 : a + (r - a) = r := by omega
    calc (MvPolynomial.X 0 ^ (r - a) * MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) K) *
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (r - a))
        = (MvPolynomial.X 0 ^ (r - a) * MvPolynomial.X 0 ^ a) *
            (MvPolynomial.X 1 ^ a * MvPolynomial.X 1 ^ (r - a)) := by ring
      _ = MvPolynomial.X 0 ^ (r - a + a) * MvPolynomial.X 1 ^ (a + (r - a)) := by
            rw [← pow_add, ← pow_add]
      _ = MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ r := by rw [h1, h2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, alt_choose_sum r h0, zero_smul]

theorem detPow_ne_zero [CharZero K] (r : ℕ) : detPow K r ≠ 0 := by
  intro hzero
  let b := (MvPolynomial.basisMonomials (Fin 2) K).tensorProduct
    (MvPolynomial.basisMonomials (Fin 2) K)
  let c : ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := fun a =>
    (Finsupp.single 0 (r - a) + Finsupp.single 1 a,
      Finsupp.single 0 a + Finsupp.single 1 (r - a))
  have hbasis : ∀ a, (MvPolynomial.X 0 ^ (r - a) * MvPolynomial.X 1 ^ a :
        MvPolynomial (Fin 2) K) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (r - a)) = b (c a) := by
    intro a
    simp only [b, c]
    exact (basisTensor_mul (K := K) (r - a) a a (r - a)).symm
  have hcoord : ∀ q : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ),
      b.coord (c 0) (b q) = if q = c 0 then 1 else 0 := by
    intro q
    rw [Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hq : q = c 0
    · simp [hq]
    · simp [hq]
  have hc_inj : ∀ a, c a = c 0 → a = 0 := by
    intro a h
    have h1 := congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => p.1 1) h
    simpa [c] using h1
  have hval : b.coord (c 0) (detPow K r) = 1 := by
    unfold detPow
    rw [map_sum]
    have hstep : ∀ a ∈ Finset.range (r + 1),
        b.coord (c 0) (((Nat.choose r a : K) * ((-1 : K) ^ a)) •
          ((MvPolynomial.X 0 ^ (r - a) * MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) K) ⊗ₜ[K]
            (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (r - a))))
        = if a = 0 then 1 else 0 := by
      intro a _
      rw [map_smul, hbasis a, hcoord]
      by_cases ha : a = 0
      · subst ha
        simp
      · have hne : c a ≠ c 0 := fun h => ha (hc_inj a h)
        simp [ha, hne]
    rw [Finset.sum_congr rfl hstep]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro q _ hq
      simp [hq]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h0
  have h0 : b.coord (c 0) (detPow K r) = 0 := by rw [hzero, map_zero]
  rw [h0] at hval
  exact one_ne_zero hval.symm

theorem detPow_mem_tensorPiece (r : ℕ) : detPow K r ∈ tensorPiece K r r := by
  unfold detPow
  apply Submodule.sum_mem
  intro a ha
  rw [Finset.mem_range] at ha
  apply Submodule.smul_mem
  have h := monoTensor_mem_nat (K := K) r r (r - a) a (by omega) (by omega)
  rwa [show r - (r - a) = a by omega] at h

/-! ### The general highest-weight vectors -/

/-- the general highest-weight vector of weight `j + k - 2 r`:
`topVec j k r = D^r (X 0 ^ (j - r) ⊗ X 0 ^ (k - r))`. -/
noncomputable def topVec (K : Type*) [Field K] (j k r : ℕ) :
    TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  ∑ a ∈ Finset.range (r + 1), ((Nat.choose r a : K) * ((-1 : K) ^ a)) •
    ((MvPolynomial.X 0 ^ (j - a) * MvPolynomial.X 1 ^ a) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ (k - r + a) * MvPolynomial.X 1 ^ (r - a)))

theorem topVec_zero (j k : ℕ) :
    topVec K j k 0 = (MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k) := by
  simp [topVec]

theorem topVec_one (j k : ℕ) (hk : 1 ≤ k) : topVec K j k 1 = nextHigh K j k := by
  rw [topVec, Finset.sum_range_succ, Finset.sum_range_one]
  have hk' : k - 1 + 1 = k := by omega
  simp [nextHigh, hk']
  rw [TensorProduct.smul_tmul', neg_one_smul K, TensorProduct.neg_tmul, sub_eq_add_neg]

theorem topVec_two (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    topVec K j k 2 = nextHigh₂ K j k := by
  rw [topVec, nextHigh₂, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hk1 : k - 2 + 1 = k - 1 := by omega
  have hk2 : k - 2 + 2 = k := by omega
  have h0 : ((Nat.choose 2 0 : K) * ((-1 : K) ^ 0)) •
      ((MvPolynomial.X 0 ^ (j - 0) * MvPolynomial.X 1 ^ 0 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 2 + 0) * MvPolynomial.X 1 ^ (2 - 0) :
          MvPolynomial (Fin 2) K))
      = (MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) := by
    have ha : j - 0 = j := by omega
    have hb : k - 2 + 0 = k - 2 := by omega
    have hc : 2 - 0 = 2 := by omega
    have hch : Nat.choose 2 0 = 1 := by decide
    rw [ha, hb, hc, hch, Nat.cast_one]
    simp
  have h1 : ((Nat.choose 2 1 : K) * ((-1 : K) ^ 1)) •
      ((MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 ^ 1 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 2 + 1) * MvPolynomial.X 1 ^ (2 - 1) :
          MvPolynomial (Fin 2) K))
      = (-2 : K) • ((MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) := by
    have hc : 2 - 1 = 1 := by omega
    have hch : Nat.choose 2 1 = 2 := by decide
    rw [hk1, hc, hch, Nat.cast_ofNat, pow_one]
    have hsc : (2 : K) * (-1 : K) = (-2 : K) := by norm_num
    rw [hsc]
    congr 1
    simp
  have h2 : ((Nat.choose 2 2 : K) * ((-1 : K) ^ 2)) •
      ((MvPolynomial.X 0 ^ (j - 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 2 + 2) * MvPolynomial.X 1 ^ (2 - 2) :
          MvPolynomial (Fin 2) K))
      = (MvPolynomial.X 0 ^ (j - 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ k : MvPolynomial (Fin 2) K) := by
    have hc : 2 - 2 = 0 := by omega
    have hch : Nat.choose 2 2 = 1 := by decide
    rw [hk2, hc, hch, Nat.cast_one]
    simp
  rw [h0, h1, h2]
  rw [show (-2 : K) = -(2 : K) by norm_num, TensorProduct.smul_tmul', neg_smul,
    TensorProduct.neg_tmul, sub_eq_add_neg, ← TensorProduct.smul_tmul']

theorem tensorE_topVec (j k r : ℕ) (hr : r ≤ min j k) :
    tensorE (K := K) (topVec K j k r) = 0 := by
  have hrj : r ≤ j := le_trans hr (min_le_left j k)
  have hrk : r ≤ k := le_trans hr (min_le_right j k)
  have hE : tensorE (K := K) (topVec K j k r)
      = ∑ a ∈ Finset.range (r + 1),
          ((Nat.choose r a : K) * ((-1 : K) ^ a)) •
            (((a : K) • ((MvPolynomial.X 0 ^ (j - a + 1) * MvPolynomial.X 1 ^ (a - 1)) ⊗ₜ[K]
                (MvPolynomial.X 0 ^ (k - r + a) * MvPolynomial.X 1 ^ (r - a))))
              + (((r - a : ℕ) : K) • ((MvPolynomial.X 0 ^ (j - a) * MvPolynomial.X 1 ^ a) ⊗ₜ[K]
                (MvPolynomial.X 0 ^ (k - r + a + 1) * MvPolynomial.X 1 ^ (r - a - 1))))) := by
    unfold topVec
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul, tensorE_X0X1_tmul]
  rw [hE]
  refine cancel_sum (K := K) r
    (fun a => (MvPolynomial.X 0 ^ (j - a) * MvPolynomial.X 1 ^ a) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ (k - r + a + 1) * MvPolynomial.X 1 ^ (r - a - 1)))
    (fun a => (MvPolynomial.X 0 ^ (j - a + 1) * MvPolynomial.X 1 ^ (a - 1)) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ (k - r + a) * MvPolynomial.X 1 ^ (r - a))) ?_
  intro b hb
  have h1 : j - (b + 1) + 1 = j - b := by omega
  have h2 : b + 1 - 1 = b := by omega
  have h3 : k - r + (b + 1) = k - r + b + 1 := by omega
  have h4 : r - (b + 1) = r - b - 1 := by omega
  rw [h1, h2, h3, h4]

theorem tensorH_topVec (j k r : ℕ) (hr : r ≤ min j k) :
    tensorH (K := K) (topVec K j k r) = ((j : K) + (k : K) - 2 * (r : K)) • topVec K j k r := by
  have hrj : r ≤ j := le_trans hr (min_le_left j k)
  have hrk : r ≤ k := le_trans hr (min_le_right j k)
  rw [topVec]
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  rw [map_smul, tensorH_X0_pow_mul_tmul]
  rw [smul_smul, smul_smul]
  congr 1
  have h1 : ((j - a : ℕ) : K) = (j : K) - (a : K) := Nat.cast_sub (by omega)
  have h2 : ((k - r + a : ℕ) : K) = (k : K) - (r : K) + (a : K) := by
    rw [Nat.cast_add, Nat.cast_sub hrk]
  have h3 : ((r - a : ℕ) : K) = (r : K) - (a : K) := Nat.cast_sub (by omega)
  rw [h1, h2, h3]
  ring

theorem topVec_ne_zero [CharZero K] (j k r : ℕ) (hr : r ≤ min j k) :
    topVec K j k r ≠ 0 := by
  have hrk : r ≤ k := le_trans hr (min_le_right j k)
  intro hzero
  let b := (MvPolynomial.basisMonomials (Fin 2) K).tensorProduct
    (MvPolynomial.basisMonomials (Fin 2) K)
  let c : ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := fun a =>
    (Finsupp.single 0 (j - a) + Finsupp.single 1 a,
      Finsupp.single 0 (k - r + a) + Finsupp.single 1 (r - a))
  have hbasis : ∀ a, (MvPolynomial.X 0 ^ (j - a) * MvPolynomial.X 1 ^ a :
        MvPolynomial (Fin 2) K) ⊗ₜ[K]
      (MvPolynomial.X 0 ^ (k - r + a) * MvPolynomial.X 1 ^ (r - a)) = b (c a) := by
    intro a
    simp only [b, c]
    exact (basisTensor_mul (K := K) (j - a) a (k - r + a) (r - a)).symm
  have hcoord : ∀ q : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ),
      b.coord (c 0) (b q) = if q = c 0 then 1 else 0 := by
    intro q
    rw [Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hq : q = c 0
    · simp [hq]
    · simp [hq]
  have hc_inj : ∀ a, c a = c 0 → a = 0 := by
    intro a h
    have h1 := congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => p.1 1) h
    simpa [c] using h1
  have hval : b.coord (c 0) (topVec K j k r) = 1 := by
    unfold topVec
    rw [map_sum]
    have hstep : ∀ a ∈ Finset.range (r + 1),
        b.coord (c 0) (((Nat.choose r a : K) * ((-1 : K) ^ a)) •
          ((MvPolynomial.X 0 ^ (j - a) * MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) K) ⊗ₜ[K]
            (MvPolynomial.X 0 ^ (k - r + a) * MvPolynomial.X 1 ^ (r - a))))
        = if a = 0 then 1 else 0 := by
      intro a _
      rw [map_smul, hbasis a, hcoord]
      by_cases ha : a = 0
      · subst ha
        simp
      · have hne : c a ≠ c 0 := fun h => ha (hc_inj a h)
        simp [ha, hne]
    rw [Finset.sum_congr rfl hstep]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro q _ hq
      simp [hq]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h0
  have h0 : b.coord (c 0) (topVec K j k r) = 0 := by rw [hzero, map_zero]
  rw [h0] at hval
  exact one_ne_zero hval.symm

theorem mulTensor_topVec (j k r : ℕ) (hr : r ≤ min j k) (h0 : 0 < r) :
    mulTensor (K := K) (topVec K j k r) = 0 := by
  have hrj : r ≤ j := le_trans hr (min_le_left j k)
  have hrk : r ≤ k := le_trans hr (min_le_right j k)
  rw [topVec]
  rw [map_sum]
  have hterm : ∀ a ∈ Finset.range (r + 1),
      mulTensor (K := K) (((Nat.choose r a : K) * ((-1 : K) ^ a)) •
        ((MvPolynomial.X 0 ^ (j - a) * MvPolynomial.X 1 ^ a) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ (k - r + a) * MvPolynomial.X 1 ^ (r - a))))
      = ((Nat.choose r a : K) * ((-1 : K) ^ a)) •
          (MvPolynomial.X 0 ^ (j + k - r) * MvPolynomial.X 1 ^ r) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [map_smul, mulTensor_tmul]
    congr 1
    have h1 : j - a + (k - r + a) = j + k - r := by omega
    have h2 : a + (r - a) = r := by omega
    calc (MvPolynomial.X 0 ^ (j - a) * MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) K) *
          (MvPolynomial.X 0 ^ (k - r + a) * MvPolynomial.X 1 ^ (r - a))
        = (MvPolynomial.X 0 ^ (j - a) * MvPolynomial.X 0 ^ (k - r + a)) *
            (MvPolynomial.X 1 ^ a * MvPolynomial.X 1 ^ (r - a)) := by ring
      _ = MvPolynomial.X 0 ^ (j - a + (k - r + a)) * MvPolynomial.X 1 ^ (a + (r - a)) := by
            rw [← pow_add, ← pow_add]
      _ = MvPolynomial.X 0 ^ (j + k - r) * MvPolynomial.X 1 ^ r := by rw [h1, h2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, alt_choose_sum r h0, zero_smul]

theorem topVec_mem_tensorPiece (j k r : ℕ) (hr : r ≤ min j k) :
    topVec K j k r ∈ tensorPiece K j k := by
  have hrj : r ≤ j := le_trans hr (min_le_left j k)
  have hrk : r ≤ k := le_trans hr (min_le_right j k)
  rw [topVec]
  apply Submodule.sum_mem
  intro a ha
  rw [Finset.mem_range] at ha
  apply Submodule.smul_mem
  have h := monoTensor_mem_nat (K := K) j k (j - a) (k - r + a) (by omega) (by omega)
  rwa [show j - (j - a) = a by omega,
    show k - (k - r + a) = r - a by omega] at h

theorem topVec_not_mem_range_cgMap [CharZero K] (j k r : ℕ) (hr : r ≤ min j k) (h0 : 0 < r)
    (p : spinSpace K (j + k)) : cgMap K j k p ≠ topVec K j k r := by
  intro h
  have hmul := congrArg (fun z => mulTensor (K := K) z) h
  rw [mulTensor_cgMap, mulTensor_topVec j k r hr h0] at hmul
  have hp0 : p = 0 := Subtype.ext hmul
  have h0' : cgMap K j k p = 0 := by rw [hp0, map_zero]
  rw [h0'] at h
  exact topVec_ne_zero j k r hr h.symm

/-! ### The `tensorF`-strings and linear independence -/

theorem tensorH_tensorF_pow_topVec (j k r m : ℕ) (hr : r ≤ min j k) :
    tensorH (K := K) (((tensorF (K := K)) ^ m) (topVec K j k r))
      = (((j : K) + (k : K) - 2 * (r : K)) - 2 * (m : K)) •
          (((tensorF (K := K)) ^ m) (topVec K j k r)) := by
  induction m with
  | zero =>
    rw [pow_zero, Module.End.one_apply, tensorH_topVec j k r hr]
    congr 1
    push_cast
    ring
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    rw [sub_eq_iff_eq_add.mp
      (tensorH_comm_tensorF_apply (((tensorF (K := K)) ^ m) (topVec K j k r)))]
    rw [ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

set_option linter.unusedVariables false in
theorem linearIndependent_topVec [CharZero K] (j k : ℕ) (s : ℕ) :
    LinearIndependent K (fun r : Fin (min j k + 1) =>
      topVec K j k (if h : (r : ℕ) ≤ min j k then (r : ℕ) else 0)) := by
  let μ : Fin (min j k + 1) → K := fun r => (j : K) + (k : K) - 2 * ((r : ℕ) : K)
  let v : Fin (min j k + 1) → TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    fun r => topVec K j k (if h : (r : ℕ) ≤ min j k then (r : ℕ) else 0)
  have hμ : Function.Injective μ := by
    intro a b hab
    have h2 : ((a : ℕ) : K) * 2 = ((b : ℕ) : K) * 2 := by
      have h' : (j : K) + (k : K) - 2 * ((a : ℕ) : K)
          = (j : K) + (k : K) - 2 * ((b : ℕ) : K) := hab
      linear_combination -h'
    have h3 : ((a : ℕ) : K) = ((b : ℕ) : K) := by
      exact mul_right_cancel₀ (by norm_num : (2 : K) ≠ 0) h2
    exact Fin.ext (Nat.cast_injective h3)
  have h_eigen : ∀ r : Fin (min j k + 1), (tensorH (K := K)).HasEigenvector (μ r) (v r) := by
    intro r
    have hr : (r : ℕ) ≤ min j k := Nat.lt_succ_iff.mp r.isLt
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    constructor
    · simp only [v, dite_eq_left hr, μ]
      exact tensorH_topVec j k (r : ℕ) hr
    · simp only [v, dite_eq_left hr]
      exact topVec_ne_zero j k (r : ℕ) hr
  exact Module.End.eigenvectors_linearIndependent' (tensorH (K := K)) μ hμ v h_eigen

end YangMills
