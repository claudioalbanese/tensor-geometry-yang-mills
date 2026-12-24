import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp
import YangMills.CGSecond
import YangMills.CGDet
import YangMills.CGGen

/-!
# YangMills.CGStr

The `tensorF`-strings through the general highest-weight vectors `topVec j k r`
of `YangMills.CGGen`, and the general Clebsch–Gordan map
`cgMapGen : V_{j+k-2r} → V_j ⊗ V_k` for the whole range `r ≤ min j k`.

## Main results

* `YangMills.tensorE_tensorF_pow_topVec_succ`: the `e`-string through `topVec j k r`:
  `e f^{n+1} v = (n+1)(m - n) f^n v` with `m = j + k - 2 r`.
* `YangMills.tensorF_pow_topVec_eq_zero`, `YangMills.tensorF_pow_topVec_ne_zero`,
  `YangMills.linearIndependent_tensorF_topVec`: the string vanishes one step past its
  length, is nonzero below its top index, and is linearly independent.
* `YangMills.cgMapGen`: the general Clebsch–Gordan map `V_{j+k-2r} → V_j ⊗ V_k`.
* `YangMills.cgMapGen_spinWeight`, `YangMills.cgMapGen_high`: its values on the weight-string
  basis and on the highest-weight vector.
* `YangMills.cgMapGen_spinF`, `YangMills.cgMapGen_spinH`, `YangMills.cgMapGen_spinE`:
  equivariance of the general map.
* `YangMills.cgMapGen_injective`, `YangMills.mulTensor_cgMapGen`: the map is injective and
  its image lies in the kernel of `mulTensor`.
* `YangMills.cgMapGen_zero`, `YangMills.cgMapGen_one`: the general map recovers `cgMap`
  and `cgMap₂` at `r = 0, 1`.
* `YangMills.disjoint_range_cgMap_cgMapGen`: the image of the general map is disjoint
  from the image of `cgMap`.
-/

namespace YangMills

open scoped TensorProduct
open Finset

variable {K : Type*} [Field K]

/-! ### The product algebra structure on `V ⊗ V` -/

private abbrev TP (K : Type*) [Field K] :=
  TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)

private lemma spinF_mul_X0 (x : MvPolynomial (Fin 2) K) :
    spinF (K := K) (MvPolynomial.X 0 * x)
      = MvPolynomial.X 1 * x + MvPolynomial.X 0 * spinF (K := K) x := by
  rw [spinF_mul, spinF_X0]

private lemma spinF_mul_X1 (x : MvPolynomial (Fin 2) K) :
    spinF (K := K) (MvPolynomial.X 1 * x) = MvPolynomial.X 1 * spinF (K := K) x := by
  rw [spinF_mul, spinF_X1, zero_mul, zero_add]

private lemma algMap_neg_one_mul (B : TP K) :
    algebraMap K (TP K) (-1) * B = -B := by
  induction B using TensorProduct.inductionOn with
  | tmul x y =>
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]
    have hx : algebraMap K (MvPolynomial (Fin 2) K) (-1) * x = -x := by
      rw [map_neg, map_one, neg_one_mul]
    rw [hx, TensorProduct.neg_tmul]
  | add a b ha hb =>
    rw [mul_add, ha, hb, neg_add]

/-- The derivative identity `tensorF (D · z) = D · tensorF z` for the determinant vector `D`. -/
private lemma tensorF_mul_detVec (z : TP K) :
    tensorF (K := K) (detVec K * z) = detVec K * tensorF (K := K) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have h1 : detVec K * (x ⊗ₜ[K] y)
        = (MvPolynomial.X 0 * x) ⊗ₜ[K] (MvPolynomial.X 1 * y)
          - (MvPolynomial.X 1 * x) ⊗ₜ[K] (MvPolynomial.X 0 * y) := by
      rw [detVec, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
    have hL : tensorF (K := K) (detVec K * (x ⊗ₜ[K] y))
        = ((MvPolynomial.X 0 * spinF (K := K) x) ⊗ₜ[K]
              (MvPolynomial.X 1 * y)
            + (MvPolynomial.X 0 * x) ⊗ₜ[K]
              (MvPolynomial.X 1 * spinF (K := K) y)
            - (MvPolynomial.X 1 * spinF (K := K) x) ⊗ₜ[K]
              (MvPolynomial.X 0 * y)
            - (MvPolynomial.X 1 * x) ⊗ₜ[K]
              (MvPolynomial.X 0 * spinF (K := K) y)) := by
      rw [h1, map_sub, tensorF_tmul, tensorF_tmul]
      simp only [spinF_mul_X0, spinF_mul_X1, TensorProduct.add_tmul,
        TensorProduct.tmul_add]
      abel
    have hR : detVec K * tensorF (K := K) (x ⊗ₜ[K] y)
        = ((MvPolynomial.X 0 * spinF (K := K) x) ⊗ₜ[K]
              (MvPolynomial.X 1 * y)
            + (MvPolynomial.X 0 * x) ⊗ₜ[K]
              (MvPolynomial.X 1 * spinF (K := K) y)
            - (MvPolynomial.X 1 * spinF (K := K) x) ⊗ₜ[K]
              (MvPolynomial.X 0 * y)
            - (MvPolynomial.X 1 * x) ⊗ₜ[K]
              (MvPolynomial.X 0 * spinF (K := K) y)) := by
      simp only [tensorF_tmul]
      rw [detVec, sub_mul, mul_add, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      abel
    rw [hL, hR]
  | add a b ha hb =>
    rw [mul_add, map_add, map_add, mul_add, ha, hb]

private lemma tensorF_mul_detVec_pow (r : ℕ) (z : TP K) :
    tensorF (K := K) (detVec K ^ r * z) = detVec K ^ r * tensorF (K := K) z := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, tensorF_mul_detVec, ih, mul_assoc]

private lemma tensorF_pow_mul_detVec_pow (m r : ℕ) (z : TP K) :
    ((tensorF (K := K)) ^ m) (detVec K ^ r * z)
      = detVec K ^ r * ((tensorF (K := K)) ^ m) z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, tensorF_mul_detVec_pow,
      Module.End.mul_apply]

/-- `topVec j k r = D ^ r (X 0 ^ (j - r) ⊗ X 0 ^ (k - r))` in the product algebra. -/
private lemma topVec_eq_detVec_pow_mul (j k r : ℕ) (hrj : r ≤ j) :
    topVec K j k r = detVec K ^ r *
      ((MvPolynomial.X 0 ^ (j - r) : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - r))) := by
  set A : TP K := (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 1) with hA
  set B : TP K := (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 0) with hB
  set Z : TP K := (MvPolynomial.X 0 ^ (j - r) : MvPolynomial (Fin 2) K) ⊗ₜ[K]
    (MvPolynomial.X 0 ^ (k - r)) with hZ
  have hdet : detVec K = A - B := by rw [detVec, hA, hB]
  have hAB : A - B = (-B) + A := by abel
  rw [hdet, hAB, add_pow, Finset.sum_mul, topVec]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  have hC : (Nat.choose r a : TP K)
      = algebraMap K (TP K) (Nat.choose r a : K) := (map_natCast _ _).symm
  have hpow : (-B) ^ a = algebraMap K (TP K) ((-1 : K) ^ a) * B ^ a := by
    rw [← algMap_neg_one_mul (K := K) B, mul_pow, map_pow]
  have hBA : B ^ a * A ^ (r - a)
      = (MvPolynomial.X 0 ^ (r - a) * MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (r - a)) := by
    rw [hB, hA, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul]
    congr 1
    exact mul_comm _ _
  have hBAZ : B ^ a * A ^ (r - a) * Z
      = (MvPolynomial.X 0 ^ (j - a) * MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ (k - r + a) * MvPolynomial.X 1 ^ (r - a)) := by
    rw [hBA, hZ, Algebra.TensorProduct.tmul_mul_tmul]
    congr 1
    · rw [mul_right_comm, ← pow_add, show r - a + (j - r) = j - a by omega]
    · rw [mul_right_comm, ← pow_add, show a + (k - r) = k - r + a by omega]
  symm
  calc ((-B) ^ a * A ^ (r - a) * (Nat.choose r a : TP K)) * Z
      = algebraMap K (TP K) ((-1 : K) ^ a) * B ^ a * A ^ (r - a)
          * algebraMap K (TP K) (Nat.choose r a : K) * Z := by
        rw [hpow, hC]
    _ = algebraMap K (TP K) ((Nat.choose r a : K) * ((-1 : K) ^ a))
          * (B ^ a * A ^ (r - a) * Z) := by
        rw [map_mul]
        ring
    _ = algebraMap K (TP K) ((Nat.choose r a : K) * ((-1 : K) ^ a))
          * ((MvPolynomial.X 0 ^ (j - a) * MvPolynomial.X 1 ^ a :
                MvPolynomial (Fin 2) K) ⊗ₜ[K]
              (MvPolynomial.X 0 ^ (k - r + a) * MvPolynomial.X 1 ^ (r - a))) := by
        rw [hBAZ]
    _ = ((Nat.choose r a : K) * ((-1 : K) ^ a)) •
          ((MvPolynomial.X 0 ^ (j - a) * MvPolynomial.X 1 ^ a :
                MvPolynomial (Fin 2) K) ⊗ₜ[K]
              (MvPolynomial.X 0 ^ (k - r + a) * MvPolynomial.X 1 ^ (r - a))) := by
        rw [Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Algebra.smul_def,
          TensorProduct.smul_tmul']

/-- The `tensorF`-iterates vanish past the total degree (characteristic free). -/
private lemma tensorF_pow_X0_tmul_eq_zero_gen {j k m : ℕ} (h : j + k < m) :
    ((tensorF (K := K)) ^ m)
        ((MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) = 0 := by
  rw [tensorF_pow_tmul]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.mem_range] at ha
  by_cases hle : a ≤ j
  · have hk : k < m - a := by omega
    have hz : ((spinF (K := K)) ^ (m - a)) (MvPolynomial.X 0 ^ k) = 0 := by
      have := spinF_pow_X0_pow_mul_X1_pow_eq_zero (K := K) k 0 (m - a) hk
      simpa using this
    rw [hz, TensorProduct.tmul_zero, smul_zero]
  · have ha' : j < a := by omega
    have hx : ((spinF (K := K)) ^ a) (MvPolynomial.X 0 ^ j) = 0 := by
      have := spinF_pow_X0_pow_mul_X1_pow_eq_zero (K := K) j 0 a ha'
      simpa using this
    rw [hx, TensorProduct.zero_tmul, smul_zero]

/-! ### The `tensorF`-string through `topVec` -/

/-- the `e`-string through `topVec j k r`: `e f^{n+1} v = (n+1)(m - n) f^n v` with
`m = j + k - 2r`. -/
theorem tensorE_tensorF_pow_topVec_succ (j k r n : ℕ) (hr : r ≤ min j k) :
    tensorE (K := K) (((tensorF (K := K)) ^ (n + 1)) (topVec K j k r))
      = (((n : K) + 1) * (((j : K) + (k : K) - 2 * (r : K)) - (n : K))) •
          (((tensorF (K := K)) ^ n) (topVec K j k r)) := by
  induction n with
  | zero =>
    have h := tensorE_comm_tensorF_apply (K := K) (topVec K j k r)
    rw [pow_one, sub_eq_iff_eq_add.mp h, tensorE_topVec j k r hr, map_zero, add_zero,
      tensorH_topVec j k r hr, pow_zero]
    congr 1
    push_cast
    ring
  | succ n ih =>
    have hstep : ((tensorF (K := K)) ^ (n + 1 + 1)) (topVec K j k r)
        = tensorF (K := K) (((tensorF (K := K)) ^ (n + 1)) (topVec K j k r)) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hstep]
    have hcomm := tensorE_comm_tensorF_apply (K := K)
      (((tensorF (K := K)) ^ (n + 1)) (topVec K j k r))
    rw [sub_eq_iff_eq_add.mp hcomm, ih, map_smul,
      tensorH_tensorF_pow_topVec j k r (n + 1) hr]
    rw [show tensorF (K := K) (((tensorF (K := K)) ^ n) (topVec K j k r))
        = ((tensorF (K := K)) ^ (n + 1)) (topVec K j k r) by
      rw [pow_succ', Module.End.mul_apply]]
    rw [← add_smul]
    congr 1
    push_cast
    ring

/-- the string of `topVec j k r` vanishes one step past its length. -/
theorem tensorF_pow_topVec_eq_zero (j k r : ℕ) (hr : r ≤ min j k) :
    ((tensorF (K := K)) ^ (j + k - 2 * r + 1)) (topVec K j k r) = 0 := by
  have hrj : r ≤ j := le_trans hr (min_le_left j k)
  rw [topVec_eq_detVec_pow_mul (K := K) j k r hrj, tensorF_pow_mul_detVec_pow]
  have hz : ((tensorF (K := K)) ^ (j + k - 2 * r + 1))
      ((MvPolynomial.X 0 ^ (j - r) : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - r))) = 0 := by
    apply tensorF_pow_X0_tmul_eq_zero_gen
    omega
  rw [hz, mul_zero]

/-- every vector of the string is nonzero in characteristic 0. -/
theorem tensorF_pow_topVec_ne_zero [CharZero K] (j k r m : ℕ) (hr : r ≤ min j k)
    (hm : m ≤ j + k - 2 * r) :
    ((tensorF (K := K)) ^ m) (topVec K j k r) ≠ 0 := by
  induction m with
  | zero =>
    simpa using topVec_ne_zero (K := K) j k r hr
  | succ m ih =>
    intro hzero
    have hle : m ≤ j + k - 2 * r := by omega
    have hE := tensorE_tensorF_pow_topVec_succ (K := K) j k r m hr
    rw [hzero, map_zero] at hE
    have hcoef : ((m : K) + 1) * (((j : K) + (k : K) - 2 * (r : K)) - (m : K)) ≠ 0 := by
      apply mul_ne_zero
      · have h1 : ((m : K) + 1) = ((m + 1 : ℕ) : K) := by push_cast; ring
        rw [h1]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      · have hEq : ((j : K) + (k : K) - 2 * (r : K)) - (m : K)
            = ((j + k - 2 * r - m : ℕ) : K) := by
          have h1 : ((j + k - 2 * r : ℕ) : K) = (j : K) + (k : K) - 2 * (r : K) := by
            rw [Nat.cast_sub (by omega : 2 * r ≤ j + k), Nat.cast_add, Nat.cast_mul,
              Nat.cast_ofNat]
          rw [← h1, ← Nat.cast_sub hle]
        rw [hEq]
        exact Nat.cast_ne_zero.mpr (by omega : j + k - 2 * r - m ≠ 0)
    have hz : ((tensorF (K := K)) ^ m) (topVec K j k r) = 0 := by
      rcases smul_eq_zero.mp hE.symm with h | h
      · exact absurd h hcoef
      · exact h
    exact ih hle hz

theorem linearIndependent_tensorF_topVec [CharZero K] (j k r : ℕ) (hr : r ≤ min j k) :
    LinearIndependent K (fun i : Fin (j + k - 2 * r + 1) =>
      ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r)) := by
  let μ : Fin (j + k - 2 * r + 1) → K :=
    fun i => ((j : K) + (k : K) - 2 * (r : K)) - 2 * ((i : ℕ) : K)
  have hμ : Function.Injective μ := by
    intro i i' h
    simp only [μ] at h
    have h2 : (2 : K) * ((i : ℕ) : K) = 2 * ((i' : ℕ) : K) := by
      linear_combination -h
    have hii : ((i : ℕ) : K) = ((i' : ℕ) : K) :=
      mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) h2
    exact Fin.ext (Nat.cast_injective hii)
  have h_eigen : ∀ i : Fin (j + k - 2 * r + 1),
      (tensorH (K := K)).HasEigenvector (μ i)
        (((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r)) := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      exact tensorH_tensorF_pow_topVec j k r (i : ℕ) hr
    · exact tensorF_pow_topVec_ne_zero j k r (i : ℕ) hr (by have := i.isLt; omega)
  exact Module.End.eigenvectors_linearIndependent' (tensorH (K := K)) μ hμ _ h_eigen

/-! ### The general Clebsch–Gordan map -/

set_option linter.unusedVariables false in
/-- the general Clebsch–Gordan map `V_{j+k-2r} → V_j ⊗ V_k`. -/
noncomputable def cgMapGen (K : Type*) [Field K] [CharZero K] (j k r : ℕ)
    (hr : r ≤ min j k) :
    spinSpace K (j + k - 2 * r) →ₗ[K]
      TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (spinWeightBasis (K := K) (j + k - 2 * r)).constr K
    (fun i : Fin (j + k - 2 * r + 1) => (tensorF (K := K) ^ (i : ℕ)) (topVec K j k r))

section GeneralCG

variable {K : Type*} [Field K] [CharZero K]

theorem cgMapGen_spinWeight (j k r : ℕ) (hr : r ≤ min j k)
    (i : Fin (j + k - 2 * r + 1)) :
    cgMapGen K j k r hr ⟨spinWeight K (j + k - 2 * r) i, spinWeight_mem (j + k - 2 * r) i⟩
      = (tensorF (K := K) ^ (i : ℕ)) (topVec K j k r) := by
  rw [cgMapGen]
  have hb : (⟨spinWeight K (j + k - 2 * r) i, spinWeight_mem (j + k - 2 * r) i⟩ :
        spinSpace K (j + k - 2 * r))
      = spinWeightBasis (K := K) (j + k - 2 * r) i := by
    rw [spinWeightBasis_apply]
  rw [hb]
  exact (spinWeightBasis (K := K) (j + k - 2 * r)).constr_basis K _ i

theorem cgMapGen_high (j k r : ℕ) (hr : r ≤ min j k) :
    cgMapGen K j k r hr ⟨spinWeight K (j + k - 2 * r) 0, spinWeight_mem (j + k - 2 * r) 0⟩
      = topVec K j k r := by
  have h := cgMapGen_spinWeight (K := K) (j := j) (k := k) (r := r) hr
    (0 : Fin (j + k - 2 * r + 1))
  simpa using h

theorem cgMapGen_spinF (j k r : ℕ) (hr : r ≤ min j k) (p : spinSpace K (j + k - 2 * r)) :
    cgMapGen K j k r hr ⟨spinF (p : MvPolynomial (Fin 2) K), spinF_mem (j + k - 2 * r) p.2⟩
      = tensorF (K := K) (cgMapGen K j k r hr p) := by
  have hcomp : (cgMapGen K j k r hr).comp (spinFSub (K := K) (j + k - 2 * r))
      = (tensorF (K := K)).comp (cgMapGen K j k r hr) := by
    apply (spinWeightBasis (K := K) (j + k - 2 * r)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rcases Nat.lt_or_ge (i : ℕ) (j + k - 2 * r) with hlt | hge
    · let i' : Fin (j + k - 2 * r + 1) := ⟨(i : ℕ) + 1, by omega⟩
      have hbi : spinFSub (K := K) (j + k - 2 * r)
          (spinWeightBasis (K := K) (j + k - 2 * r) i)
          = spinWeightBasis (K := K) (j + k - 2 * r) i' := by
        apply Subtype.ext
        rw [spinFSub_apply_coe, spinWeightBasis_apply, spinWeightBasis_apply,
          spinF_spinWeight]
      have h1 : cgMapGen K j k r hr (spinWeightBasis (K := K) (j + k - 2 * r) i')
          = (tensorF (K := K) ^ ((i : ℕ) + 1)) (topVec K j k r) := by
        rw [show (spinWeightBasis (K := K) (j + k - 2 * r) i' :
              spinSpace K (j + k - 2 * r))
            = ⟨spinWeight K (j + k - 2 * r) i', spinWeight_mem (j + k - 2 * r) i'⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2 * r) i']
        rw [cgMapGen_spinWeight]
      have h2 : cgMapGen K j k r hr (spinWeightBasis (K := K) (j + k - 2 * r) i)
          = (tensorF (K := K) ^ (i : ℕ)) (topVec K j k r) := by
        rw [show (spinWeightBasis (K := K) (j + k - 2 * r) i :
              spinSpace K (j + k - 2 * r))
            = ⟨spinWeight K (j + k - 2 * r) i, spinWeight_mem (j + k - 2 * r) i⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2 * r) i]
        rw [cgMapGen_spinWeight]
      rw [hbi, h1, h2, pow_succ', Module.End.mul_apply]
    · have hi : (i : ℕ) = j + k - 2 * r := by
        have := i.isLt
        omega
      have hbi : spinFSub (K := K) (j + k - 2 * r)
          (spinWeightBasis (K := K) (j + k - 2 * r) i) = 0 := by
        apply Subtype.ext
        rw [spinFSub_apply_coe, spinWeightBasis_apply, spinF_spinWeight, hi]
        exact spinWeight_eq_zero_of_lt (K := K) (by omega)
      have hcg : cgMapGen K j k r hr (spinWeightBasis (K := K) (j + k - 2 * r) i)
          = (tensorF (K := K) ^ (j + k - 2 * r)) (topVec K j k r) := by
        rw [show (spinWeightBasis (K := K) (j + k - 2 * r) i :
              spinSpace K (j + k - 2 * r))
            = ⟨spinWeight K (j + k - 2 * r) i, spinWeight_mem (j + k - 2 * r) i⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2 * r) i]
        rw [cgMapGen_spinWeight, hi]
      rw [hbi, map_zero, hcg]
      rw [← Module.End.mul_apply, ← pow_succ']
      exact (tensorF_pow_topVec_eq_zero (K := K) j k r hr).symm
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinFSub_eq (j + k - 2 * r) p]
  exact h

theorem cgMapGen_spinH (j k r : ℕ) (hr : r ≤ min j k) (p : spinSpace K (j + k - 2 * r)) :
    cgMapGen K j k r hr ⟨spinH (p : MvPolynomial (Fin 2) K), spinH_mem (j + k - 2 * r) p.2⟩
      = tensorH (K := K) (cgMapGen K j k r hr p) := by
  have h2r : 2 * r ≤ j + k := by
    have hrj : r ≤ j := le_trans hr (min_le_left j k)
    have hrk : r ≤ k := le_trans hr (min_le_right j k)
    omega
  have hcoe : ((j + k - 2 * r : ℕ) : K) = (j : K) + (k : K) - 2 * (r : K) := by
    rw [Nat.cast_sub h2r, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hcomp : (cgMapGen K j k r hr).comp (spinHSub (K := K) (j + k - 2 * r))
      = (tensorH (K := K)).comp (cgMapGen K j k r hr) := by
    apply (spinWeightBasis (K := K) (j + k - 2 * r)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    have hbi : spinHSub (K := K) (j + k - 2 * r)
        (spinWeightBasis (K := K) (j + k - 2 * r) i)
        = (((j + k - 2 * r : ℕ) : K) - 2 * (i : K)) •
            spinWeightBasis (K := K) (j + k - 2 * r) i := by
      apply Subtype.ext
      rw [spinHSub_apply_coe, spinWeightBasis_apply, spinH_spinWeight]
      simp
    have hcg : cgMapGen K j k r hr (spinWeightBasis (K := K) (j + k - 2 * r) i)
        = (tensorF (K := K) ^ (i : ℕ)) (topVec K j k r) := by
      rw [show (spinWeightBasis (K := K) (j + k - 2 * r) i :
            spinSpace K (j + k - 2 * r))
          = ⟨spinWeight K (j + k - 2 * r) i, spinWeight_mem (j + k - 2 * r) i⟩ from
        spinWeightBasis_apply (K := K) (j + k - 2 * r) i]
      rw [cgMapGen_spinWeight]
    rw [hbi, map_smul, hcg, tensorH_tensorF_pow_topVec j k r (i : ℕ) hr, hcoe]
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinHSub_eq (j + k - 2 * r) p]
  exact h

theorem cgMapGen_spinE (j k r : ℕ) (hr : r ≤ min j k) (p : spinSpace K (j + k - 2 * r)) :
    cgMapGen K j k r hr ⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem (j + k - 2 * r) p.2⟩
      = tensorE (K := K) (cgMapGen K j k r hr p) := by
  have h2r : 2 * r ≤ j + k := by
    have hrj : r ≤ j := le_trans hr (min_le_left j k)
    have hrk : r ≤ k := le_trans hr (min_le_right j k)
    omega
  have hcoe : ((j + k - 2 * r : ℕ) : K) = (j : K) + (k : K) - 2 * (r : K) := by
    rw [Nat.cast_sub h2r, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hcomp : (cgMapGen K j k r hr).comp (spinESub (K := K) (j + k - 2 * r))
      = (tensorE (K := K)).comp (cgMapGen K j k r hr) := by
    apply (spinWeightBasis (K := K) (j + k - 2 * r)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rcases i with ⟨m, hm⟩
    rcases m with _ | n
    · have hbi : spinESub (K := K) (j + k - 2 * r)
          (spinWeightBasis (K := K) (j + k - 2 * r) ⟨0, hm⟩) = 0 := by
        apply Subtype.ext
        rw [spinESub_apply_coe, spinWeightBasis_apply]
        simp [spinWeight, spinE_X0_pow]
      have hcg : cgMapGen K j k r hr
          (spinWeightBasis (K := K) (j + k - 2 * r) ⟨0, hm⟩) = topVec K j k r := by
        rw [show (spinWeightBasis (K := K) (j + k - 2 * r) ⟨0, hm⟩ :
              spinSpace K (j + k - 2 * r))
            = ⟨spinWeight K (j + k - 2 * r) (⟨0, hm⟩ : Fin (j + k - 2 * r + 1)),
                spinWeight_mem (j + k - 2 * r) (⟨0, hm⟩ : Fin (j + k - 2 * r + 1))⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2 * r) ⟨0, hm⟩]
        rw [cgMapGen_spinWeight]
        simp
      rw [hbi, map_zero, hcg, tensorE_topVec j k r hr]
    · let i' : Fin (j + k - 2 * r + 1) := ⟨n, by omega⟩
      have hbi : spinESub (K := K) (j + k - 2 * r)
          (spinWeightBasis (K := K) (j + k - 2 * r) ⟨n + 1, hm⟩)
          = (((n : K) + 1) * (((j + k - 2 * r : ℕ) : K) - (n : K))) •
              spinWeightBasis (K := K) (j + k - 2 * r) i' := by
        apply Subtype.ext
        rw [spinESub_apply_coe, spinWeightBasis_apply, spinWeightBasis_apply,
          spinE_spinWeight_succ]
        simp [i']
      have hcg' : cgMapGen K j k r hr (spinWeightBasis (K := K) (j + k - 2 * r) i')
          = (tensorF (K := K) ^ n) (topVec K j k r) := by
        rw [show (spinWeightBasis (K := K) (j + k - 2 * r) i' :
              spinSpace K (j + k - 2 * r))
            = ⟨spinWeight K (j + k - 2 * r) i', spinWeight_mem (j + k - 2 * r) i'⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2 * r) i']
        rw [cgMapGen_spinWeight]
      have hcg : cgMapGen K j k r hr (spinWeightBasis (K := K) (j + k - 2 * r) ⟨n + 1, hm⟩)
          = (tensorF (K := K) ^ (n + 1)) (topVec K j k r) := by
        rw [show (spinWeightBasis (K := K) (j + k - 2 * r) ⟨n + 1, hm⟩ :
              spinSpace K (j + k - 2 * r))
            = ⟨spinWeight K (j + k - 2 * r) (⟨n + 1, hm⟩ : Fin (j + k - 2 * r + 1)),
                spinWeight_mem (j + k - 2 * r) (⟨n + 1, hm⟩ : Fin (j + k - 2 * r + 1))⟩ from
          spinWeightBasis_apply (K := K) (j + k - 2 * r) ⟨n + 1, hm⟩]
        rw [cgMapGen_spinWeight]
      rw [hbi, map_smul, hcg', hcg, tensorE_tensorF_pow_topVec_succ j k r n hr, hcoe]
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinESub_eq (j + k - 2 * r) p]
  exact h

end GeneralCG

/-- the general map `V_{j+k-2r} → V_j ⊗ V_k` is injective. -/
theorem cgMapGen_injective [CharZero K] (j k r : ℕ) (hr : r ≤ min j k) :
    Function.Injective (cgMapGen K j k r hr) :=
  (spinWeightBasis (K := K) (j + k - 2 * r)).injective_constr_of_linearIndependent
    (linearIndependent_tensorF_topVec j k r hr)

/-- `mulTensor` vanishes on the image of the general map. -/
theorem mulTensor_cgMapGen [CharZero K] (j k r : ℕ) (hr : r ≤ min j k) (h0 : 0 < r)
    (p : spinSpace K (j + k - 2 * r)) : mulTensor (K := K) (cgMapGen K j k r hr p) = 0 := by
  have hp : p = ∑ i : Fin (j + k - 2 * r + 1),
      (spinWeightBasis (K := K) (j + k - 2 * r)).repr p i •
        spinWeightBasis (K := K) (j + k - 2 * r) i :=
    ((spinWeightBasis (K := K) (j + k - 2 * r)).sum_repr p).symm
  rw [hp, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, map_smul]
  have hcg : cgMapGen K j k r hr (spinWeightBasis (K := K) (j + k - 2 * r) i)
      = ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r) := by
    rw [show (spinWeightBasis (K := K) (j + k - 2 * r) i : spinSpace K (j + k - 2 * r))
        = ⟨spinWeight K (j + k - 2 * r) i, spinWeight_mem (j + k - 2 * r) i⟩ from
      spinWeightBasis_apply (K := K) (j + k - 2 * r) i]
    rw [cgMapGen_spinWeight]
  rw [hcg, mulTensor_tensorF_pow, mulTensor_topVec j k r hr h0, map_zero, smul_zero]

/-! ### Comparison with the first and second Clebsch–Gordan maps -/

theorem cgMapGen_zero [CharZero K] (j k : ℕ) :
    cgMapGen K j k 0 (Nat.zero_le _) = cgMap K j k := by
  apply (spinWeightBasis (K := K) (j + k)).ext
  intro i
  simp only [spinWeightBasis_apply]
  have hL : cgMapGen K j k 0 (Nat.zero_le _)
      ⟨spinWeight K (j + k) i, spinWeight_mem (j + k) i⟩
      = (tensorF (K := K) ^ (i : ℕ)) (topVec K j k 0) :=
    cgMapGen_spinWeight (K := K) (j := j) (k := k) (r := 0) (Nat.zero_le _) i
  have hR : cgMap K j k ⟨spinWeight K (j + k) i, spinWeight_mem (j + k) i⟩
      = (tensorF (K := K) ^ (i : ℕ)) ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) :=
    cgMap_spinWeight (K := K) j k i
  rw [hL, hR, topVec_zero]

theorem cgMapGen_one [CharZero K] (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hr : 1 ≤ min j k) : cgMapGen K j k 1 hr = cgMap₂ K j k hj hk := by
  apply (spinWeightBasis (K := K) (j + k - 2)).ext
  intro i
  simp only [spinWeightBasis_apply]
  have hL : cgMapGen K j k 1 hr
      ⟨spinWeight K (j + k - 2) i, spinWeight_mem (j + k - 2) i⟩
      = (tensorF (K := K) ^ (i : ℕ)) (topVec K j k 1) :=
    cgMapGen_spinWeight (K := K) (j := j) (k := k) (r := 1) hr i
  have hR : cgMap₂ K j k hj hk ⟨spinWeight K (j + k - 2) i, spinWeight_mem (j + k - 2) i⟩
      = (tensorF (K := K) ^ (i : ℕ)) (nextHigh K j k) :=
    cgMap₂_spinWeight (K := K) (j := j) (k := k) hj hk i
  rw [hL, hR, topVec_one j k hk]

/-- the image of the general map is disjoint from the image of `cgMap`. -/
theorem disjoint_range_cgMap_cgMapGen [CharZero K] (j k r : ℕ) (hr : r ≤ min j k)
    (h0 : 0 < r) :
    LinearMap.range (cgMap K j k) ⊓ LinearMap.range (cgMapGen K j k r hr) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_inf] at hz
  obtain ⟨p, rfl⟩ := hz.1
  obtain ⟨q, hq⟩ := hz.2
  have hmul := congrArg (fun w => mulTensor (K := K) w) hq
  rw [mulTensor_cgMapGen j k r hr h0 q, mulTensor_cgMap] at hmul
  have hp0 : p = 0 := Subtype.ext hmul.symm
  rw [hp0, map_zero]
  exact Submodule.zero_mem _

end YangMills
