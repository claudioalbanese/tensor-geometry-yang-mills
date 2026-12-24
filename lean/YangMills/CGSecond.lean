import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp

/-!
# YangMills.CGSecond

The second Clebsch–Gordan summand: the `tensorF`-string through the vector
`nextHigh` of `YangMills.CGDecomp` is an `sl₂`-submodule of `V_j ⊗ V_k`
isomorphic to `V_{j+k-2}`, and it meets the image of `cgMap` trivially.

## Main results

* `YangMills.tensorH_tensorF_pow_nextHigh`, `YangMills.tensorE_tensorF_pow_nextHigh_succ`:
  the `h`- and `e`-action on the `tensorF`-string through `nextHigh`.
* `YangMills.tensorF_pow_nextHigh_ne_zero`: the string is nonzero up to its top index.
* `YangMills.cgMap₂`: the second Clebsch–Gordan map `V_{j+k-2} → V_j ⊗ V_k`.
* `YangMills.cgMap₂_spinWeight`, `YangMills.cgMap₂_high`: its values on the weight-string
  basis and on the highest-weight vector.
* `YangMills.cgMap₂_spinF`, `YangMills.cgMap₂_spinH`, `YangMills.cgMap₂_spinE`:
  equivariance of the second map.
* `YangMills.linearIndependent_tensorF_nextHigh`, `YangMills.cgMap₂_injective`:
  the string is linearly independent and the second map is injective.
* `YangMills.mulTensor_cgMap₂`, `YangMills.disjoint_range_cgMap_cgMap₂`: the two summands are
  disjoint.
* `YangMills.finrank_range_sup`: the dimension count of the sum of the two summands.
-/

namespace YangMills

open scoped TensorProduct
open Finset

variable {K : Type*} [Field K]

/-! ### The `h`- and `e`-action on the `tensorF`-string through `nextHigh` -/

/-- `tensorF` shifts the `tensorH`-weight of `nextHigh` down by `2`. -/
theorem tensorH_tensorF_pow_nextHigh (j k m : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    tensorH (K := K) (((tensorF (K := K)) ^ m) (nextHigh K j k))
      = (((j : K) + (k : K) - 2) - 2 * (m : K)) •
          (((tensorF (K := K)) ^ m) (nextHigh K j k)) := by
  induction m with
  | zero =>
    rw [pow_zero, Module.End.one_apply, tensorH_nextHigh hj hk]
    congr 1
    push_cast
    ring
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    rw [sub_eq_iff_eq_add.mp
      (tensorH_comm_tensorF_apply (((tensorF (K := K)) ^ m) (nextHigh K j k)))]
    rw [ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- the `e`-string through `nextHigh`: `e f^{n+1} v = (n+1)(l - n) f^n v`, `l = j + k - 2`. -/
theorem tensorE_tensorF_pow_nextHigh_succ (j k n : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    tensorE (K := K) (((tensorF (K := K)) ^ (n + 1)) (nextHigh K j k))
      = (((n : K) + 1) * (((j : K) + (k : K) - 2) - (n : K))) •
          (((tensorF (K := K)) ^ n) (nextHigh K j k)) := by
  induction n with
  | zero =>
    have h := tensorE_comm_tensorF_apply (K := K) (nextHigh K j k)
    rw [pow_one, sub_eq_iff_eq_add.mp h, tensorE_nextHigh hj hk, map_zero, add_zero,
      tensorH_nextHigh hj hk, pow_zero]
    congr 1
    push_cast
    ring
  | succ n ih =>
    have hstep : ((tensorF (K := K)) ^ (n + 1 + 1)) (nextHigh K j k)
        = tensorF (K := K) (((tensorF (K := K)) ^ (n + 1)) (nextHigh K j k)) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hstep]
    have hcomm := tensorE_comm_tensorF_apply (K := K)
      (((tensorF (K := K)) ^ (n + 1)) (nextHigh K j k))
    rw [sub_eq_iff_eq_add.mp hcomm, ih, map_smul,
      tensorH_tensorF_pow_nextHigh j k (n + 1) hj hk]
    rw [show tensorF (K := K) (((tensorF (K := K)) ^ n) (nextHigh K j k))
        = ((tensorF (K := K)) ^ (n + 1)) (nextHigh K j k) by
      rw [pow_succ', Module.End.mul_apply]]
    rw [← add_smul]
    congr 1
    push_cast
    ring

/-- every vector of the string is nonzero (char 0, `m ≤ j + k - 2`). -/
theorem tensorF_pow_nextHigh_ne_zero [CharZero K] (j k m : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hm : m ≤ j + k - 2) :
    ((tensorF (K := K)) ^ m) (nextHigh K j k) ≠ 0 := by
  induction m with
  | zero =>
    simpa using nextHigh_ne_zero (K := K) hj hk
  | succ m ih =>
    intro hzero
    have hle : m ≤ j + k - 2 := by omega
    have hE := tensorE_tensorF_pow_nextHigh_succ (K := K) j k m hj hk
    rw [hzero, map_zero] at hE
    have hcoef : ((m : K) + 1) * (((j : K) + (k : K) - 2) - (m : K)) ≠ 0 := by
      apply mul_ne_zero
      · have h1 : ((m : K) + 1) = ((m + 1 : ℕ) : K) := by push_cast; ring
        rw [h1]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      · have hEq : ((j : K) + (k : K) - 2) - (m : K) = ((j + k - 2 - m : ℕ) : K) := by
          have h1 : ((j + k - 2 : ℕ) : K) = (j : K) + (k : K) - 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ j + k), Nat.cast_add, Nat.cast_ofNat]
          rw [← h1, ← Nat.cast_sub hle]
        rw [hEq]
        exact Nat.cast_ne_zero.mpr (by omega : j + k - 2 - m ≠ 0)
    have hz : ((tensorF (K := K)) ^ m) (nextHigh K j k) = 0 := by
      rcases smul_eq_zero.mp hE.symm with h | h
      · exact absurd h hcoef
      · exact h
    exact ih hle hz

/-! ### Vanishing of the string past its top index -/

lemma spinF_pow_X0_pow_mul_X1_pow (a b t : ℕ) (ht : t ≤ a) :
    ((spinF (K := K)) ^ t)
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K)
      = (Nat.descFactorial a t : K) •
          (MvPolynomial.X 0 ^ (a - t) * MvPolynomial.X 1 ^ (b + t)) := by
  induction t generalizing a b with
  | zero => simp
  | succ t ih =>
    have hstep : ((spinF (K := K)) ^ (t + 1))
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K)
        = spinF (K := K) (((spinF (K := K)) ^ t)
            (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hstep, ih a b (by omega), map_smul, spinF_X0_pow_mul_X1_pow, smul_smul]
    rw [show a - t - 1 = a - (t + 1) by omega, show b + t + 1 = b + (t + 1) by omega]
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    congr 1
    ring

lemma spinF_pow_X0_pow_mul_X1_pow_eq_zero (a b t : ℕ) (ht : a < t) :
    ((spinF (K := K)) ^ t)
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) = 0 := by
  induction t generalizing a b with
  | zero => omega
  | succ t ih =>
    have hstep : ((spinF (K := K)) ^ (t + 1))
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K)
        = spinF (K := K) (((spinF (K := K)) ^ t)
            (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hstep]
    rcases Nat.lt_or_ge a t with hlt | hge
    · rw [ih a b hlt, map_zero]
    · have ha : a = t := by omega
      subst ha
      rw [spinF_pow_X0_pow_mul_X1_pow a b a (le_refl a), map_smul,
        spinF_X0_pow_mul_X1_pow (a - a) (b + a)]
      simp

lemma spinF_pow_X0_pow_mul_X1 (a t : ℕ) (ht : t ≤ a) :
    ((spinF (K := K)) ^ t) (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 : MvPolynomial (Fin 2) K)
      = (Nat.descFactorial a t : K) •
          (MvPolynomial.X 0 ^ (a - t) * MvPolynomial.X 1 ^ (t + 1)) := by
  have h := spinF_pow_X0_pow_mul_X1_pow (K := K) a 1 t ht
  rw [Nat.add_comm 1 t] at h
  simpa using h

lemma spinF_pow_X0_pow_mul_X1_eq_zero (a t : ℕ) (ht : a < t) :
    ((spinF (K := K)) ^ t)
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = 0 := by
  have h := spinF_pow_X0_pow_mul_X1_pow_eq_zero (K := K) a 1 t ht
  simpa using h

/-- The binomial expansion of `tensorF ^ m` on an arbitrary pure tensor. -/
lemma tensorF_pow_tmul (m : ℕ) (x y : MvPolynomial (Fin 2) K) :
    ((tensorF (K := K)) ^ m) (x ⊗ₜ[K] y)
      = ∑ a ∈ range (m + 1), ((m.choose a : ℕ) : K) •
          (((spinF (K := K)) ^ a) x ⊗ₜ[K] ((spinF (K := K)) ^ (m - a)) y) := by
  have hcomm := commute_tFL_tFR (K := K)
  calc ((tensorF (K := K)) ^ m) (x ⊗ₜ[K] y)
      = (∑ a ∈ range (m + 1), ((m.choose a : ℕ) : K) •
          ((tFL (K := K) ^ a) * (tFR (K := K) ^ (m - a))))
          (x ⊗ₜ[K] y) := by
        rw [tensorF_eq_tFL_add_tFR, hcomm.add_pow' m,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
            (fun p : ℕ × ℕ =>
              (m.choose p.1) • ((tFL (K := K) ^ p.1) * (tFR (K := K) ^ p.2)))]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        rw [← Nat.cast_smul_eq_nsmul K]
    _ = ∑ a ∈ range (m + 1), ((m.choose a : ℕ) : K) •
          (((spinF (K := K)) ^ a) x ⊗ₜ[K] ((spinF (K := K)) ^ (m - a)) y) := by
        rw [LinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro a _
        rw [LinearMap.smul_apply]
        congr 1
        rw [Module.End.mul_apply, tFR_pow_apply, tFL_pow_apply]

/-- The string through `nextHigh` vanishes at its top index `j + k - 1`. -/
theorem tensorF_pow_nextHigh_eq_zero (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ((tensorF (K := K)) ^ (j + k - 1)) (nextHigh K j k) = 0 := by
  set n := j + k - 1 with hn
  have hval1 : ((spinF (K := K)) ^ j) (MvPolynomial.X 0 ^ j)
      = (Nat.factorial j : K) • (MvPolynomial.X 1 ^ j) := by
    have h := spinF_pow_X0_pow_mul_X1_pow (K := K) j 0 j (le_refl j)
    rw [Nat.descFactorial_self] at h
    simpa using h
  have hval2 : ((spinF (K := K)) ^ (n - j))
      (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1)
      = (Nat.factorial (k - 1) : K) • (MvPolynomial.X 1 ^ k) := by
    have hnj : n - j = k - 1 := by omega
    have h := spinF_pow_X0_pow_mul_X1 (K := K) (k - 1) (n - j) (by omega)
    rw [hnj] at h
    rw [Nat.descFactorial_self] at h
    rw [hnj, h, Nat.sub_self, pow_zero, one_mul, Nat.sub_add_cancel hk]
  have hsum1 : ((tensorF (K := K)) ^ n)
      ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1))
      = (((n.choose j : ℕ) : K) *
          ((Nat.factorial j : K) * (Nat.factorial (k - 1) : K))) •
          ((MvPolynomial.X 1 ^ j) ⊗ₜ[K] (MvPolynomial.X 1 ^ k)) := by
    rw [tensorF_pow_tmul]
    rw [Finset.sum_eq_single j]
    · rw [hval1, hval2]
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
      congr 1
      ring
    · intro a ha hne
      rw [Finset.mem_range] at ha
      by_cases hlt : a < j
      · have hzero : ((spinF (K := K)) ^ (n - a))
            (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1) = 0 := by
          refine spinF_pow_X0_pow_mul_X1_eq_zero (K := K) (k - 1) (n - a) ?_
          omega
        rw [hzero, TensorProduct.tmul_zero, smul_zero]
      · have hzero : ((spinF (K := K)) ^ a) (MvPolynomial.X 0 ^ j) = 0 := by
          have h := spinF_pow_X0_pow_mul_X1_pow_eq_zero (K := K) j 0 a (by omega)
          simpa using h
        rw [hzero, TensorProduct.zero_tmul, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hval1' : ((spinF (K := K)) ^ (j - 1))
      (MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1)
      = (Nat.factorial (j - 1) : K) • (MvPolynomial.X 1 ^ j) := by
    have h := spinF_pow_X0_pow_mul_X1 (K := K) (j - 1) (j - 1) (le_refl _)
    rw [Nat.descFactorial_self] at h
    rw [h, Nat.sub_self, pow_zero, one_mul, Nat.sub_add_cancel hj]
  have hval2' : ((spinF (K := K)) ^ (n - (j - 1))) (MvPolynomial.X 0 ^ k)
      = (Nat.factorial k : K) • (MvPolynomial.X 1 ^ k) := by
    have hnk : n - (j - 1) = k := by omega
    have h := spinF_pow_X0_pow_mul_X1_pow (K := K) k 0 (n - (j - 1)) (by omega)
    rw [hnk, Nat.descFactorial_self] at h
    rw [hnk]
    simpa using h
  have hsum2 : ((tensorF (K := K)) ^ n)
      ((MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))
      = (((n.choose (j - 1) : ℕ) : K) *
          ((Nat.factorial (j - 1) : K) * (Nat.factorial k : K))) •
          ((MvPolynomial.X 1 ^ j) ⊗ₜ[K] (MvPolynomial.X 1 ^ k)) := by
    rw [tensorF_pow_tmul]
    rw [Finset.sum_eq_single (j - 1)]
    · rw [hval1', hval2']
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
      congr 1
      ring
    · intro a ha hne
      rw [Finset.mem_range] at ha
      by_cases hlt : a < j - 1
      · have hzero : ((spinF (K := K)) ^ (n - a)) (MvPolynomial.X 0 ^ k) = 0 := by
          have h := spinF_pow_X0_pow_mul_X1_pow_eq_zero (K := K) k 0 (n - a) (by omega)
          simpa using h
        rw [hzero, TensorProduct.tmul_zero, smul_zero]
      · have hzero : ((spinF (K := K)) ^ a)
            (MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1) = 0 := by
          refine spinF_pow_X0_pow_mul_X1_eq_zero (K := K) (j - 1) a ?_
          omega
        rw [hzero, TensorProduct.zero_tmul, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hnat1 : n.choose j * Nat.factorial j * Nat.factorial (k - 1) = n.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := n) (k := j) (by omega)
    have hsub : n - j = k - 1 := by omega
    rwa [hsub] at h
  have hnat2 : n.choose (j - 1) * Nat.factorial (j - 1) * Nat.factorial k = n.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := n) (k := j - 1) (by omega)
    have hsub : n - (j - 1) = k := by omega
    rwa [hsub] at h
  have hc1 : ((n.choose j : ℕ) : K) *
      ((Nat.factorial j : K) * (Nat.factorial (k - 1) : K)) = (Nat.factorial n : K) := by
    calc ((n.choose j : ℕ) : K) *
        ((Nat.factorial j : K) * (Nat.factorial (k - 1) : K))
        = (((n.choose j * Nat.factorial j * Nat.factorial (k - 1)) : ℕ) : K) := by
          push_cast; ring
      _ = (Nat.factorial n : K) := by rw [hnat1]
  have hc2 : ((n.choose (j - 1) : ℕ) : K) *
      ((Nat.factorial (j - 1) : K) * (Nat.factorial k : K)) = (Nat.factorial n : K) := by
    calc ((n.choose (j - 1) : ℕ) : K) *
        ((Nat.factorial (j - 1) : K) * (Nat.factorial k : K))
        = (((n.choose (j - 1) * Nat.factorial (j - 1) * Nat.factorial k : ℕ) : K)) := by
          push_cast; ring
      _ = (Nat.factorial n : K) := by rw [hnat2]
  rw [nextHigh, map_sub, hsum1, hsum2, hc1, hc2, sub_self]

/-! ### The second Clebsch–Gordan map -/

set_option linter.unusedVariables false in
/-- The second Clebsch–Gordan map `V_{j+k-2} → V_j ⊗ V_k`: on the weight-string basis it
sends `f^i (X 0 ^ (j + k - 2))` to `f^i (nextHigh K j k)` (diagonal `f = tensorF`). -/
noncomputable def cgMap₂ (K : Type*) [Field K] [CharZero K] (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    spinSpace K (j + k - 2) →ₗ[K]
      TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (spinWeightBasis (K := K) (j + k - 2)).constr K
    (fun i : Fin (j + k - 2 + 1) => (tensorF (K := K) ^ (i : ℕ)) (nextHigh K j k))

section SecondCG

variable {K : Type*} [Field K] [CharZero K]

theorem cgMap₂_spinWeight (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (i : Fin (j + k - 2 + 1)) :
    cgMap₂ K j k hj hk ⟨spinWeight K (j + k - 2) i, spinWeight_mem (j + k - 2) i⟩
      = (tensorF (K := K) ^ (i : ℕ)) (nextHigh K j k) := by
  rw [cgMap₂]
  have hb : (⟨spinWeight K (j + k - 2) i, spinWeight_mem (j + k - 2) i⟩ :
        spinSpace K (j + k - 2))
      = spinWeightBasis (K := K) (j + k - 2) i := by
    rw [spinWeightBasis_apply]
  rw [hb]
  exact (spinWeightBasis (K := K) (j + k - 2)).constr_basis K _ i

theorem cgMap₂_high (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    cgMap₂ K j k hj hk ⟨spinWeight K (j + k - 2) 0, spinWeight_mem (j + k - 2) 0⟩
      = nextHigh K j k := by
  have h := cgMap₂_spinWeight (K := K) (j := j) (k := k) hj hk (0 : Fin (j + k - 2 + 1))
  simpa using h

theorem cgMap₂_spinF (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (p : spinSpace K (j + k - 2)) :
    cgMap₂ K j k hj hk ⟨spinF (p : MvPolynomial (Fin 2) K), spinF_mem (j + k - 2) p.2⟩
      = tensorF (K := K) (cgMap₂ K j k hj hk p) := by
  have hcomp : (cgMap₂ K j k hj hk).comp (spinFSub (K := K) (j + k - 2))
      = (tensorF (K := K)).comp (cgMap₂ K j k hj hk) := by
    apply (spinWeightBasis (K := K) (j + k - 2)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rcases Nat.lt_or_ge (i : ℕ) (j + k - 2) with hlt | hge
    · let i' : Fin (j + k - 2 + 1) := ⟨(i : ℕ) + 1, by omega⟩
      have hbi : spinFSub (K := K) (j + k - 2) (spinWeightBasis (K := K) (j + k - 2) i)
          = spinWeightBasis (K := K) (j + k - 2) i' := by
        apply Subtype.ext
        rw [spinFSub_apply_coe, spinWeightBasis_apply, spinWeightBasis_apply,
          spinF_spinWeight]
      have h1 : cgMap₂ K j k hj hk (spinWeightBasis (K := K) (j + k - 2) i')
          = (tensorF (K := K) ^ ((i : ℕ) + 1)) (nextHigh K j k) := by
        rw [show (spinWeightBasis (K := K) (j + k - 2) i' : spinSpace K (j + k - 2))
            = ⟨spinWeight K (j + k - 2) i', spinWeight_mem (j + k - 2) i'⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2) i']
        rw [cgMap₂_spinWeight]
      have h2 : cgMap₂ K j k hj hk (spinWeightBasis (K := K) (j + k - 2) i)
          = (tensorF (K := K) ^ (i : ℕ)) (nextHigh K j k) := by
        rw [show (spinWeightBasis (K := K) (j + k - 2) i : spinSpace K (j + k - 2))
            = ⟨spinWeight K (j + k - 2) i, spinWeight_mem (j + k - 2) i⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2) i]
        rw [cgMap₂_spinWeight]
      rw [hbi, h1, h2, pow_succ', Module.End.mul_apply]
    · have hi : (i : ℕ) = j + k - 2 := by
        have := i.isLt
        omega
      have hbi : spinFSub (K := K) (j + k - 2)
          (spinWeightBasis (K := K) (j + k - 2) i) = 0 := by
        apply Subtype.ext
        rw [spinFSub_apply_coe, spinWeightBasis_apply, spinF_spinWeight, hi]
        exact spinWeight_eq_zero_of_lt (K := K) (by omega)
      have hcg : cgMap₂ K j k hj hk (spinWeightBasis (K := K) (j + k - 2) i)
          = (tensorF (K := K) ^ (j + k - 2)) (nextHigh K j k) := by
        rw [show (spinWeightBasis (K := K) (j + k - 2) i : spinSpace K (j + k - 2))
            = ⟨spinWeight K (j + k - 2) i, spinWeight_mem (j + k - 2) i⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2) i]
        rw [cgMap₂_spinWeight, hi]
      rw [hbi, map_zero, hcg]
      rw [← Module.End.mul_apply, ← pow_succ']
      have hz : ((tensorF (K := K)) ^ (j + k - 2 + 1)) (nextHigh K j k) = 0 := by
        have h := tensorF_pow_nextHigh_eq_zero (K := K) j k hj hk
        rwa [show j + k - 2 + 1 = j + k - 1 by omega]
      exact hz.symm
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinFSub_eq (j + k - 2) p]
  exact h

theorem cgMap₂_spinH (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (p : spinSpace K (j + k - 2)) :
    cgMap₂ K j k hj hk ⟨spinH (p : MvPolynomial (Fin 2) K), spinH_mem (j + k - 2) p.2⟩
      = tensorH (K := K) (cgMap₂ K j k hj hk p) := by
  have hcoe : ((j + k - 2 : ℕ) : K) = (j : K) + (k : K) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ j + k), Nat.cast_add, Nat.cast_ofNat]
  have hcomp : (cgMap₂ K j k hj hk).comp (spinHSub (K := K) (j + k - 2))
      = (tensorH (K := K)).comp (cgMap₂ K j k hj hk) := by
    apply (spinWeightBasis (K := K) (j + k - 2)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    have hbi : spinHSub (K := K) (j + k - 2) (spinWeightBasis (K := K) (j + k - 2) i)
        = (((j + k - 2 : ℕ) : K) - 2 * (i : K)) •
            spinWeightBasis (K := K) (j + k - 2) i := by
      apply Subtype.ext
      rw [spinHSub_apply_coe, spinWeightBasis_apply, spinH_spinWeight]
      simp
    have hcg : cgMap₂ K j k hj hk (spinWeightBasis (K := K) (j + k - 2) i)
        = (tensorF (K := K) ^ (i : ℕ)) (nextHigh K j k) := by
      rw [show (spinWeightBasis (K := K) (j + k - 2) i : spinSpace K (j + k - 2))
          = ⟨spinWeight K (j + k - 2) i, spinWeight_mem (j + k - 2) i⟩ from
        spinWeightBasis_apply (K := K) (j + k - 2) i]
      rw [cgMap₂_spinWeight]
    rw [hbi, map_smul, hcg, tensorH_tensorF_pow_nextHigh j k (i : ℕ) hj hk, hcoe]
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinHSub_eq (j + k - 2) p]
  exact h

theorem cgMap₂_spinE (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (p : spinSpace K (j + k - 2)) :
    cgMap₂ K j k hj hk ⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem (j + k - 2) p.2⟩
      = tensorE (K := K) (cgMap₂ K j k hj hk p) := by
  have hcoe : ((j + k - 2 : ℕ) : K) = (j : K) + (k : K) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ j + k), Nat.cast_add, Nat.cast_ofNat]
  have hcomp : (cgMap₂ K j k hj hk).comp (spinESub (K := K) (j + k - 2))
      = (tensorE (K := K)).comp (cgMap₂ K j k hj hk) := by
    apply (spinWeightBasis (K := K) (j + k - 2)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rcases i with ⟨m, hm⟩
    rcases m with _ | n
    · have hbi : spinESub (K := K) (j + k - 2)
          (spinWeightBasis (K := K) (j + k - 2) ⟨0, hm⟩) = 0 := by
        apply Subtype.ext
        rw [spinESub_apply_coe, spinWeightBasis_apply]
        simp [spinWeight, spinE_X0_pow]
      have hcg : cgMap₂ K j k hj hk (spinWeightBasis (K := K) (j + k - 2) ⟨0, hm⟩)
          = nextHigh K j k := by
        rw [show (spinWeightBasis (K := K) (j + k - 2) ⟨0, hm⟩ : spinSpace K (j + k - 2))
            = ⟨spinWeight K (j + k - 2) (⟨0, hm⟩ : Fin (j + k - 2 + 1)),
                spinWeight_mem (j + k - 2) (⟨0, hm⟩ : Fin (j + k - 2 + 1))⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2) ⟨0, hm⟩]
        rw [cgMap₂_spinWeight]
        simp
      rw [hbi, map_zero, hcg, tensorE_nextHigh hj hk]
    · let i' : Fin (j + k - 2 + 1) := ⟨n, by omega⟩
      have hbi : spinESub (K := K) (j + k - 2)
          (spinWeightBasis (K := K) (j + k - 2) ⟨n + 1, hm⟩)
          = (((n : K) + 1) * (((j + k - 2 : ℕ) : K) - (n : K))) •
              spinWeightBasis (K := K) (j + k - 2) i' := by
        apply Subtype.ext
        rw [spinESub_apply_coe, spinWeightBasis_apply, spinWeightBasis_apply,
          spinE_spinWeight_succ]
        simp [i']
      have hcg' : cgMap₂ K j k hj hk (spinWeightBasis (K := K) (j + k - 2) i')
          = (tensorF (K := K) ^ n) (nextHigh K j k) := by
        rw [show (spinWeightBasis (K := K) (j + k - 2) i' : spinSpace K (j + k - 2))
            = ⟨spinWeight K (j + k - 2) i', spinWeight_mem (j + k - 2) i'⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2) i']
        rw [cgMap₂_spinWeight]
      have hcg : cgMap₂ K j k hj hk (spinWeightBasis (K := K) (j + k - 2) ⟨n + 1, hm⟩)
          = (tensorF (K := K) ^ (n + 1)) (nextHigh K j k) := by
        rw [show (spinWeightBasis (K := K) (j + k - 2) ⟨n + 1, hm⟩ :
              spinSpace K (j + k - 2))
            = ⟨spinWeight K (j + k - 2) (⟨n + 1, hm⟩ : Fin (j + k - 2 + 1)),
                spinWeight_mem (j + k - 2) (⟨n + 1, hm⟩ : Fin (j + k - 2 + 1))⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2) ⟨n + 1, hm⟩]
        rw [cgMap₂_spinWeight]
      rw [hbi, map_smul, hcg', hcg, tensorE_tensorF_pow_nextHigh_succ j k n hj hk, hcoe]
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinESub_eq (j + k - 2) p]
  exact h

end SecondCG

/-- the string `f^i nextHigh`, `i < j + k - 1`, is linearly independent. -/
theorem linearIndependent_tensorF_nextHigh [CharZero K] (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    LinearIndependent K (fun i : Fin (j + k - 2 + 1) =>
      ((tensorF (K := K)) ^ (i : ℕ)) (nextHigh K j k)) := by
  let μ : Fin (j + k - 2 + 1) → K :=
    fun i => ((j : K) + (k : K) - 2) - 2 * ((i : ℕ) : K)
  have hμ : Function.Injective μ := by
    intro i i' h
    simp only [μ] at h
    have h2 : (2 : K) * ((i : ℕ) : K) = 2 * ((i' : ℕ) : K) := by
      calc (2 : K) * ((i : ℕ) : K)
          = ((j : K) + (k : K) - 2) - (((j : K) + (k : K) - 2) - 2 * ((i : ℕ) : K)) := by
              ring
        _ = ((j : K) + (k : K) - 2) - (((j : K) + (k : K) - 2) - 2 * ((i' : ℕ) : K)) := by
              rw [h]
        _ = 2 * ((i' : ℕ) : K) := by ring
    have hii : ((i : ℕ) : K) = ((i' : ℕ) : K) :=
      mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) h2
    exact Fin.ext (Nat.cast_injective hii)
  have h_eigen : ∀ i : Fin (j + k - 2 + 1),
      (tensorH (K := K)).HasEigenvector (μ i)
        (((tensorF (K := K)) ^ (i : ℕ)) (nextHigh K j k)) := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      exact tensorH_tensorF_pow_nextHigh j k (i : ℕ) hj hk
    · exact tensorF_pow_nextHigh_ne_zero j k (i : ℕ) hj hk (by have := i.isLt; omega)
  exact Module.End.eigenvectors_linearIndependent' (tensorH (K := K)) μ hμ _ h_eigen

/-- the second summand is an irreducible `V_{j+k-2}` inside `V_j ⊗ V_k`. -/
theorem cgMap₂_injective [CharZero K] (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Function.Injective (cgMap₂ K j k hj hk) :=
  (spinWeightBasis (K := K) (j + k - 2)).injective_constr_of_linearIndependent
    (linearIndependent_tensorF_nextHigh j k hj hk)

lemma mulTensor_tensorF_pow (m : ℕ)
    (z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    mulTensor (K := K) (((tensorF (K := K)) ^ m) z)
      = ((spinF (K := K)) ^ m) (mulTensor (K := K) z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ((tensorF (K := K)) ^ (m + 1)) z
        = tensorF (K := K) (((tensorF (K := K)) ^ m) z) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [h1, mulTensor_tensorF_apply, ih]
    rw [pow_succ', Module.End.mul_apply]

/-- `mulTensor` vanishes on the second summand. -/
theorem mulTensor_cgMap₂ [CharZero K] (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (p : spinSpace K (j + k - 2)) : mulTensor (K := K) (cgMap₂ K j k hj hk p) = 0 := by
  have hp : p = ∑ i : Fin (j + k - 2 + 1),
      (spinWeightBasis (K := K) (j + k - 2)).repr p i •
        spinWeightBasis (K := K) (j + k - 2) i :=
    ((spinWeightBasis (K := K) (j + k - 2)).sum_repr p).symm
  rw [hp, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, map_smul]
  have hcg : cgMap₂ K j k hj hk (spinWeightBasis (K := K) (j + k - 2) i)
      = ((tensorF (K := K)) ^ (i : ℕ)) (nextHigh K j k) := by
    rw [show (spinWeightBasis (K := K) (j + k - 2) i : spinSpace K (j + k - 2))
        = ⟨spinWeight K (j + k - 2) i, spinWeight_mem (j + k - 2) i⟩ from
      spinWeightBasis_apply (K := K) (j + k - 2) i]
    rw [cgMap₂_spinWeight]
  rw [hcg, mulTensor_tensorF_pow, mulTensor_nextHigh hj hk, map_zero, smul_zero]

/-- the two ranges are disjoint. -/
theorem disjoint_range_cgMap_cgMap₂ [CharZero K] (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    LinearMap.range (cgMap K j k) ⊓ LinearMap.range (cgMap₂ K j k hj hk) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_inf] at hz
  obtain ⟨p, rfl⟩ := hz.1
  obtain ⟨q, hq⟩ := hz.2
  have hmul := congrArg (fun w => mulTensor (K := K) w) hq
  rw [mulTensor_cgMap₂, mulTensor_cgMap] at hmul
  have hp0 : p = 0 := Subtype.ext hmul.symm
  rw [hp0, map_zero]
  exact Submodule.zero_mem _

/-- the dimension count of the sum of the two summands. -/
theorem finrank_range_sup [CharZero K] (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Module.finrank K ↥(LinearMap.range (cgMap K j k) ⊔
        LinearMap.range (cgMap₂ K j k hj hk))
      = (j + k + 1) + (j + k - 1) := by
  have h1 : FiniteDimensional K (spinSpace K (j + k)) :=
    FiniteDimensional.of_finrank_eq_succ (spinSpace_finrank (j + k))
  have h2 : FiniteDimensional K (spinSpace K (j + k - 2)) :=
    FiniteDimensional.of_finrank_eq_succ (spinSpace_finrank (j + k - 2))
  have hr1 : FiniteDimensional K (LinearMap.range (cgMap K j k)) :=
    FiniteDimensional.of_surjective (LinearMap.rangeRestrict (cgMap K j k))
      (LinearMap.surjective_rangeRestrict _)
  have hr2 : FiniteDimensional K (LinearMap.range (cgMap₂ K j k hj hk)) :=
    FiniteDimensional.of_surjective (LinearMap.rangeRestrict (cgMap₂ K j k hj hk))
      (LinearMap.surjective_rangeRestrict _)
  have hfin1 : Module.finrank K (LinearMap.range (cgMap K j k)) = j + k + 1 := by
    rw [LinearMap.finrank_range_of_inj (cgMap_injective j k), spinSpace_finrank]
  have hfin2 : Module.finrank K (LinearMap.range (cgMap₂ K j k hj hk)) = j + k - 1 := by
    rw [LinearMap.finrank_range_of_inj (cgMap₂_injective j k hj hk), spinSpace_finrank]
    omega
  have hdisj := disjoint_range_cgMap_cgMap₂ (K := K) j k hj hk
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (cgMap K j k)) (LinearMap.range (cgMap₂ K j k hj hk))
  rw [hdisj, finrank_bot, add_zero, hfin1, hfin2] at h
  exact h

end YangMills
