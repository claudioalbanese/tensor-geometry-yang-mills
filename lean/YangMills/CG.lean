import Mathlib
import YangMills.Spin
import YangMills.Tensor

/-!
# YangMills.CG

The first Clebsch–Gordan step: the injective `sl₂`-equivariant map `V_{j+k} ↪ V_j ⊗ V_k`
sending the highest-weight vector to `X 0 ^ j ⊗ X 0 ^ k` (the top irreducible inside the
tensor product).

On the weight-string basis `spinWeight K (j + k) i = f^i (X 0 ^ (j + k))` of the
spin-`(j + k)` space, the Clebsch–Gordan map is diagonal: it sends `spinWeight K (j + k) i`
to `tensorF ^ i (X 0 ^ j ⊗ X 0 ^ k)`.

## Main results

* `YangMills.cgMap`: the Clebsch–Gordan map `V_{j+k} → V_j ⊗ V_k`.
* `YangMills.cgMap_spinWeight`: its value on the weight-string basis.
* `YangMills.cgMap_high`: it sends the highest-weight vector to `X 0 ^ j ⊗ X 0 ^ k`.
* `YangMills.cgMap_spinF`: `f`-equivariance of the map.
* `YangMills.cgMap_injective`: the map is injective.
* `YangMills.cgMap_spinH`, `YangMills.cgMap_spinE`: `h`- and `e`-equivariance of the map.
-/

namespace YangMills

open scoped TensorProduct
open Finset

section Basic

variable {K : Type*} [Field K]

/-- `f` shifts the weight string by one. -/
lemma spinF_spinWeight (j i : ℕ) :
    spinF (spinWeight K j i) = spinWeight K j (i + 1) := by
  unfold spinWeight
  rw [← Module.End.mul_apply, ← pow_succ']

/-- The weight string vanishes past its top index. -/
lemma spinWeight_eq_zero_of_lt [CharZero K] {j i : ℕ} (h : j < i) : spinWeight K j i = 0 := by
  have hbase : spinWeight K j (j + 1) = 0 := by
    rw [← spinF_spinWeight j j, spinWeight_eq (K := K) (le_refl j), map_smul,
      spinF_X0_pow_mul_X1_pow]
    simp
  have hstep : ∀ t : ℕ, spinWeight K j (j + 1 + t) = 0 := by
    intro t
    induction t with
    | zero => simpa using hbase
    | succ t ih =>
      rw [show j + 1 + (t + 1) = (j + 1 + t) + 1 by omega,
        ← spinF_spinWeight j (j + 1 + t), ih, map_zero]
  have hgeom : i = j + 1 + (i - (j + 1)) := by omega
  rw [hgeom]
  exact hstep (i - (j + 1))

end Basic

section DiagonalF

variable {K : Type*} [Field K]

/-- The left half `f ⊗ 1` of the diagonal `f`. -/
noncomputable def tFL :
    Module.End K (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :=
  TensorProduct.map (spinF (K := K))
    (LinearMap.id : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K)

/-- The right half `1 ⊗ f` of the diagonal `f`. -/
noncomputable def tFR :
    Module.End K (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :=
  TensorProduct.map
    (LinearMap.id : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K) (spinF (K := K))

lemma tensorF_eq_tFL_add_tFR : tensorF (K := K) = tFL (K := K) + tFR (K := K) := rfl

lemma commute_tFL_tFR : Commute (tFL (K := K)) (tFR (K := K)) := by
  rw [commute_iff_eq]
  apply TensorProduct.ext'
  intro x y
  simp [tFL, tFR, Module.End.mul_apply, TensorProduct.map_tmul]

lemma tFL_pow_apply (a : ℕ) (x y : MvPolynomial (Fin 2) K) :
    ((tFL (K := K)) ^ a) (x ⊗ₜ[K] y) = ((spinF (K := K) ^ a) x) ⊗ₜ[K] y := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, ih, tFL, TensorProduct.map_tmul, pow_succ',
      Module.End.mul_apply, LinearMap.id_apply]

lemma tFR_pow_apply (a : ℕ) (x y : MvPolynomial (Fin 2) K) :
    ((tFR (K := K)) ^ a) (x ⊗ₜ[K] y) = x ⊗ₜ[K] ((spinF (K := K) ^ a) y) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, ih, tFR, TensorProduct.map_tmul, pow_succ',
      Module.End.mul_apply, LinearMap.id_apply]

/-- The binomial expansion of the diagonal `f`-iterates. -/
lemma tensorF_pow_X0_tmul (m j k : ℕ) :
    ((tensorF (K := K)) ^ m)
        ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))
      = ∑ a ∈ range (m + 1),
          ((m.choose a : ℕ) : K) •
            (spinWeight K j a ⊗ₜ[K] spinWeight K k (m - a)) := by
  have hcomm := commute_tFL_tFR (K := K)
  calc ((tensorF (K := K)) ^ m)
        ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))
      = (∑ a ∈ range (m + 1), ((m.choose a : ℕ) : K) •
          ((tFL (K := K) ^ a) * (tFR (K := K) ^ (m - a))))
          ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
        rw [tensorF_eq_tFL_add_tFR, hcomm.add_pow' m,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
            (fun p : ℕ × ℕ =>
              (m.choose p.1) • ((tFL (K := K) ^ p.1) * (tFR (K := K) ^ p.2)))]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        rw [← Nat.cast_smul_eq_nsmul K]
    _ = ∑ a ∈ range (m + 1), ((m.choose a : ℕ) : K) •
          (spinWeight K j a ⊗ₜ[K] spinWeight K k (m - a)) := by
        rw [LinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro a _
        rw [LinearMap.smul_apply]
        congr 1
        rw [Module.End.mul_apply, tFR_pow_apply, tFL_pow_apply]
        simp [spinWeight]

/-- The diagonal `f`-iterates vanish past the total degree. -/
lemma tensorF_pow_X0_tmul_eq_zero [CharZero K] {j k m : ℕ} (h : j + k < m) :
    ((tensorF (K := K)) ^ m)
        ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) = 0 := by
  rw [tensorF_pow_X0_tmul]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.mem_range] at ha
  by_cases hle : a ≤ j
  · have hk : k < m - a := by omega
    rw [spinWeight_eq_zero_of_lt hk, TensorProduct.tmul_zero, smul_zero]
  · rw [spinWeight_eq_zero_of_lt (by omega : j < a), TensorProduct.zero_tmul, smul_zero]

end DiagonalF

section Multiplication

variable {K : Type*} [Field K]

/-- The multiplication map `V ⊗ V → V`, `x ⊗ₜ y ↦ x * y`. -/
noncomputable def mulTensor :
    TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) →ₗ[K]
      MvPolynomial (Fin 2) K :=
  LinearMap.mul' K (MvPolynomial (Fin 2) K)

lemma mulTensor_tmul (x y : MvPolynomial (Fin 2) K) :
    mulTensor (K := K) (x ⊗ₜ[K] y) = x * y :=
  LinearMap.mul'_apply

lemma spinF_mul (x y : MvPolynomial (Fin 2) K) :
    spinF (x * y) = spinF x * y + x * spinF y := by
  rw [spinF_apply, spinF_apply, spinF_apply, MvPolynomial.pderiv_mul]
  ring

lemma mulTensor_tensorF_comp :
    mulTensor (K := K) ∘ₗ tensorF (K := K)
      = (spinF (K := K)) ∘ₗ mulTensor (K := K) := by
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorF_tmul, map_add, mulTensor_tmul,
    mulTensor_tmul, mulTensor_tmul, spinF_mul]

lemma mulTensor_tensorF_apply
    (z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    mulTensor (K := K) (tensorF (K := K) z) = spinF (mulTensor (K := K) z) := by
  calc mulTensor (K := K) (tensorF (K := K) z)
      = (mulTensor (K := K) ∘ₗ tensorF (K := K)) z := rfl
    _ = ((spinF (K := K)) ∘ₗ mulTensor (K := K)) z := by rw [mulTensor_tensorF_comp]
    _ = spinF (mulTensor (K := K) z) := rfl

lemma mulTensor_tensorF_pow_X0 (m j k : ℕ) :
    mulTensor (K := K) (((tensorF (K := K)) ^ m)
        ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)))
      = spinWeight K (j + k) m := by
  have hbase : mulTensor (K := K)
      ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))
        = (MvPolynomial.X 0) ^ (j + k) := by
    rw [mulTensor_tmul, ← pow_add]
  induction m with
  | zero => simpa [spinWeight] using hbase
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, mulTensor_tensorF_apply, ih, spinF_spinWeight]

end Multiplication

section Equivariance

variable {K : Type*} [Field K]

lemma spinH_spinWeight (j i : ℕ) :
    spinH (spinWeight K j i) = ((j : K) - 2 * (i : K)) • spinWeight K j i := by
  induction i with
  | zero =>
    simp [spinWeight, spinH_X0_pow]
  | succ i ih =>
    rw [← spinF_spinWeight j i]
    rw [sub_eq_iff_eq_add.mp (spinH_comm_spinF_apply (spinWeight K j i))]
    rw [ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

lemma spinE_spinWeight_succ (j n : ℕ) :
    spinE (spinWeight K j (n + 1))
      = (((n : K) + 1) * ((j : K) - (n : K))) • spinWeight K j n := by
  induction n with
  | zero =>
    rw [show spinWeight K j 1 = spinF (spinWeight K j 0) from (spinF_spinWeight j 0).symm]
    rw [sub_eq_iff_eq_add.mp (spinE_comm_spinF_apply (spinWeight K j 0))]
    have h0 : spinE (spinWeight K j 0) = 0 := by
      simp [spinWeight, spinE_X0_pow]
    rw [h0, map_zero, add_zero, spinH_spinWeight]
    congr 1
    push_cast
    ring
  | succ n ih =>
    rw [show spinWeight K j (n + 1 + 1) = spinF (spinWeight K j (n + 1)) from
      (spinF_spinWeight j (n + 1)).symm]
    rw [sub_eq_iff_eq_add.mp (spinE_comm_spinF_apply (spinWeight K j (n + 1)))]
    rw [ih, map_smul, spinF_spinWeight, spinH_spinWeight, ← add_smul]
    congr 1
    push_cast
    ring

lemma tensorH_comm_tensorF_apply
    (z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    tensorH (tensorF z) - tensorF (tensorH z) = (-2 : K) • tensorF z := by
  have h := congrArg (fun f : Module.End K
      (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) => f z)
    tensorH_comm_tensorF
  rwa [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Module.End.mul_apply] at h

lemma tensorE_comm_tensorF_apply
    (z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    tensorE (tensorF z) - tensorF (tensorE z) = tensorH z := by
  have h := congrArg (fun f : Module.End K
      (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) => f z)
    tensorE_comm_tensorF
  rwa [Ring.lie_def, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply] at h

lemma tensorH_tensorF_pow_X0 (m j k : ℕ) :
    tensorH (K := K) (((tensorF (K := K)) ^ m)
        ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)))
      = (((j + k : ℕ) : K) - 2 * (m : K)) •
          (((tensorF (K := K)) ^ m)
            ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))) := by
  induction m with
  | zero =>
    rw [pow_zero, Module.End.one_apply, tensorH_high]
    congr 1
    push_cast
    ring
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    rw [sub_eq_iff_eq_add.mp (tensorH_comm_tensorF_apply ((tensorF (K := K) ^ m)
      ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))))]
    rw [ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

lemma tensorE_tensorF_pow_X0_succ (n j k : ℕ) :
    tensorE (K := K) (((tensorF (K := K)) ^ (n + 1))
        ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)))
      = (((n : K) + 1) * (((j + k : ℕ) : K) - (n : K))) •
          (((tensorF (K := K)) ^ n)
            ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))) := by
  induction n with
  | zero =>
    have h := tensorE_comm_tensorF_apply (K := K)
      ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))
    rw [pow_one, sub_eq_iff_eq_add.mp h, tensorE_high, map_zero, add_zero,
      tensorH_high, pow_zero]
    congr 1
    push_cast
    ring
  | succ n ih =>
    have hstep : ((tensorF (K := K)) ^ (n + 1 + 1))
        ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))
        = tensorF (K := K) (((tensorF (K := K)) ^ (n + 1))
          ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hstep]
    have hcomm := tensorE_comm_tensorF_apply (K := K)
      (((tensorF (K := K)) ^ (n + 1))
        ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)))
    rw [sub_eq_iff_eq_add.mp hcomm, ih, map_smul, tensorH_tensorF_pow_X0 (n + 1) j k]
    rw [show tensorF (K := K) (((tensorF (K := K)) ^ n)
          ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)))
        = ((tensorF (K := K)) ^ (n + 1))
          ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) by
      rw [pow_succ', Module.End.mul_apply]]
    rw [← add_smul]
    congr 1
    push_cast
    ring

end Equivariance

section CGMap

variable {K : Type*} [Field K] [CharZero K]

/-- The Clebsch–Gordan map `V_{j+k} → V_j ⊗ V_k`: on the weight-string basis it sends
`f^i (X 0 ^ (j + k))` to `f^i (X 0 ^ j ⊗ X 0 ^ k)` (diagonal `f = tensorF`). -/
noncomputable def cgMap (K : Type*) [Field K] [CharZero K] (j k : ℕ) :
    spinSpace K (j + k) →ₗ[K]
      TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (spinWeightBasis (K := K) (j + k)).constr K
    (fun i : Fin (j + k + 1) =>
      (tensorF (K := K) ^ (i : ℕ)) ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)))

theorem cgMap_spinWeight (j k : ℕ) (i : Fin (j + k + 1)) :
    cgMap K j k ⟨spinWeight K (j + k) i, spinWeight_mem (j + k) i⟩
      = (tensorF (K := K) ^ (i : ℕ)) ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
  rw [cgMap]
  have hb : (⟨spinWeight K (j + k) i, spinWeight_mem (j + k) i⟩ : spinSpace K (j + k))
      = spinWeightBasis (K := K) (j + k) i := by
    rw [spinWeightBasis_apply]
  rw [hb]
  exact (spinWeightBasis (K := K) (j + k)).constr_basis K _ i

theorem cgMap_high (j k : ℕ) :
    cgMap K j k ⟨spinWeight K (j + k) 0, spinWeight_mem (j + k) 0⟩
      = (MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k) := by
  have h := cgMap_spinWeight (K := K) (j := j) (k := k) (0 : Fin (j + k + 1))
  simpa using h

/-- `spinF` restricted to the spin-`j` space. -/
noncomputable def spinFSub (j : ℕ) : spinSpace K j →ₗ[K] spinSpace K j :=
  LinearMap.codRestrict (spinSpace K j)
    ((spinF (K := K)).comp (spinSpace K j).subtype)
    (fun p => spinF_mem j p.2)

omit [CharZero K] in
lemma spinFSub_apply_coe (j : ℕ) (p : spinSpace K j) :
    (spinFSub (K := K) j p : MvPolynomial (Fin 2) K)
      = spinF (p : MvPolynomial (Fin 2) K) := by
  rw [spinFSub, LinearMap.codRestrict_apply]
  rfl

omit [CharZero K] in
lemma spinFSub_eq (j : ℕ) (p : spinSpace K j) :
    spinFSub (K := K) j p
      = ⟨spinF (p : MvPolynomial (Fin 2) K), spinF_mem j p.2⟩ := by
  apply Subtype.ext
  rw [spinFSub_apply_coe]

/-- `spinH` restricted to the spin-`j` space. -/
noncomputable def spinHSub (j : ℕ) : spinSpace K j →ₗ[K] spinSpace K j :=
  LinearMap.codRestrict (spinSpace K j)
    ((spinH (K := K)).comp (spinSpace K j).subtype)
    (fun p => spinH_mem j p.2)

omit [CharZero K] in
lemma spinHSub_apply_coe (j : ℕ) (p : spinSpace K j) :
    (spinHSub (K := K) j p : MvPolynomial (Fin 2) K)
      = spinH (p : MvPolynomial (Fin 2) K) := by
  rw [spinHSub, LinearMap.codRestrict_apply]
  rfl

omit [CharZero K] in
lemma spinHSub_eq (j : ℕ) (p : spinSpace K j) :
    spinHSub (K := K) j p
      = ⟨spinH (p : MvPolynomial (Fin 2) K), spinH_mem j p.2⟩ := by
  apply Subtype.ext
  rw [spinHSub_apply_coe]

/-- `spinE` restricted to the spin-`j` space. -/
noncomputable def spinESub (j : ℕ) : spinSpace K j →ₗ[K] spinSpace K j :=
  LinearMap.codRestrict (spinSpace K j)
    ((spinE (K := K)).comp (spinSpace K j).subtype)
    (fun p => spinE_mem j p.2)

omit [CharZero K] in
lemma spinESub_apply_coe (j : ℕ) (p : spinSpace K j) :
    (spinESub (K := K) j p : MvPolynomial (Fin 2) K)
      = spinE (p : MvPolynomial (Fin 2) K) := by
  rw [spinESub, LinearMap.codRestrict_apply]
  rfl

omit [CharZero K] in
lemma spinESub_eq (j : ℕ) (p : spinSpace K j) :
    spinESub (K := K) j p
      = ⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem j p.2⟩ := by
  apply Subtype.ext
  rw [spinESub_apply_coe]

/-- `f`-equivariance (immediate from the definition). -/
theorem cgMap_spinF (j k : ℕ) (p : spinSpace K (j + k)) :
    cgMap K j k ⟨spinF (p : MvPolynomial (Fin 2) K), spinF_mem (j + k) p.2⟩
      = tensorF (K := K) (cgMap K j k p) := by
  have hcomp : (cgMap K j k).comp (spinFSub (K := K) (j + k))
      = (tensorF (K := K)).comp (cgMap K j k) := by
    apply (spinWeightBasis (K := K) (j + k)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rcases Nat.lt_or_ge (i : ℕ) (j + k) with hlt | hge
    · let i' : Fin (j + k + 1) := ⟨(i : ℕ) + 1, by omega⟩
      have hbi : spinFSub (K := K) (j + k) (spinWeightBasis (K := K) (j + k) i)
          = spinWeightBasis (K := K) (j + k) i' := by
        apply Subtype.ext
        rw [spinFSub_apply_coe, spinWeightBasis_apply, spinWeightBasis_apply,
          spinF_spinWeight]
      have h1 : cgMap K j k (spinWeightBasis (K := K) (j + k) i')
          = (tensorF (K := K) ^ ((i : ℕ) + 1))
              ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
        rw [show (spinWeightBasis (K := K) (j + k) i' : spinSpace K (j + k))
            = ⟨spinWeight K (j + k) i', spinWeight_mem (j + k) i'⟩ from
          spinWeightBasis_apply (K := K) (j + k) i']
        rw [cgMap_spinWeight]
      have h2 : cgMap K j k (spinWeightBasis (K := K) (j + k) i)
          = (tensorF (K := K) ^ (i : ℕ))
              ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
        rw [show (spinWeightBasis (K := K) (j + k) i : spinSpace K (j + k))
            = ⟨spinWeight K (j + k) i, spinWeight_mem (j + k) i⟩ from
          spinWeightBasis_apply (K := K) (j + k) i]
        rw [cgMap_spinWeight]
      rw [hbi, h1, h2, pow_succ', Module.End.mul_apply]
    · have hi : (i : ℕ) = j + k := by omega
      have hbi : spinFSub (K := K) (j + k) (spinWeightBasis (K := K) (j + k) i) = 0 := by
        apply Subtype.ext
        rw [spinFSub_apply_coe, spinWeightBasis_apply, spinF_spinWeight, hi]
        exact spinWeight_eq_zero_of_lt (K := K) (by omega)
      have hcg : cgMap K j k (spinWeightBasis (K := K) (j + k) i)
          = (tensorF (K := K) ^ (j + k))
              ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
        rw [show (spinWeightBasis (K := K) (j + k) i : spinSpace K (j + k))
            = ⟨spinWeight K (j + k) i, spinWeight_mem (j + k) i⟩ from
          spinWeightBasis_apply (K := K) (j + k) i]
        rw [cgMap_spinWeight, hi]
      rw [hbi, map_zero, hcg]
      rw [← Module.End.mul_apply, ← pow_succ']
      exact (tensorF_pow_X0_tmul_eq_zero (K := K) (m := j + k + 1) (by omega)).symm
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinFSub_eq (j + k) p]
  exact h

lemma mulTensor_cgMap (j k : ℕ) (p : spinSpace K (j + k)) :
    mulTensor (K := K) (cgMap K j k p) = (p : MvPolynomial (Fin 2) K) := by
  have hext : mulTensor (K := K) ∘ₗ cgMap K j k = (spinSpace K (j + k)).subtype := by
    apply (spinWeightBasis (K := K) (j + k)).ext
    intro i
    rw [LinearMap.comp_apply]
    rw [show (spinWeightBasis (K := K) (j + k) i : spinSpace K (j + k))
        = ⟨spinWeight K (j + k) i, spinWeight_mem (j + k) i⟩ from
      spinWeightBasis_apply (K := K) (j + k) i]
    rw [cgMap_spinWeight, mulTensor_tensorF_pow_X0]
    rfl
  have h := congrArg (fun f => f p) hext
  simpa using h

/-- **The map is injective**: `V_{j+k}` sits inside `V_j ⊗ V_k` as an irreducible. -/
theorem cgMap_injective (j k : ℕ) : Function.Injective (cgMap K j k) := by
  intro p q hpq
  have h := congrArg (fun z => mulTensor (K := K) z) hpq
  rw [mulTensor_cgMap, mulTensor_cgMap] at h
  exact Subtype.ext h

/-- `h`-equivariance of the Clebsch–Gordan map. -/
theorem cgMap_spinH (j k : ℕ) (p : spinSpace K (j + k)) :
    cgMap K j k ⟨spinH (p : MvPolynomial (Fin 2) K), spinH_mem (j + k) p.2⟩
      = tensorH (K := K) (cgMap K j k p) := by
  have hcomp : (cgMap K j k).comp (spinHSub (K := K) (j + k))
      = (tensorH (K := K)).comp (cgMap K j k) := by
    apply (spinWeightBasis (K := K) (j + k)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    have hbi : spinHSub (K := K) (j + k) (spinWeightBasis (K := K) (j + k) i)
        = (((j + k : ℕ) : K) - 2 * (i : K)) •
            spinWeightBasis (K := K) (j + k) i := by
      apply Subtype.ext
      rw [spinHSub_apply_coe, spinWeightBasis_apply, spinH_spinWeight]
      simp
    have hcg : cgMap K j k (spinWeightBasis (K := K) (j + k) i)
        = (tensorF (K := K) ^ (i : ℕ))
            ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
      rw [show (spinWeightBasis (K := K) (j + k) i : spinSpace K (j + k))
          = ⟨spinWeight K (j + k) i, spinWeight_mem (j + k) i⟩ from
        spinWeightBasis_apply (K := K) (j + k) i]
      rw [cgMap_spinWeight]
    rw [hbi, map_smul, hcg, tensorH_tensorF_pow_X0]
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinHSub_eq (j + k) p]
  exact h

/-- `e`-equivariance of the Clebsch–Gordan map. -/
theorem cgMap_spinE (j k : ℕ) (p : spinSpace K (j + k)) :
    cgMap K j k ⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem (j + k) p.2⟩
      = tensorE (K := K) (cgMap K j k p) := by
  have hcomp : (cgMap K j k).comp (spinESub (K := K) (j + k))
      = (tensorE (K := K)).comp (cgMap K j k) := by
    apply (spinWeightBasis (K := K) (j + k)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rcases i with ⟨m, hm⟩
    rcases m with _ | n
    · -- `i = 0`
      have hbi : spinESub (K := K) (j + k)
          (spinWeightBasis (K := K) (j + k) ⟨0, hm⟩) = 0 := by
        apply Subtype.ext
        rw [spinESub_apply_coe, spinWeightBasis_apply]
        simp [spinWeight, spinE_X0_pow]
      have hcg : cgMap K j k (spinWeightBasis (K := K) (j + k) ⟨0, hm⟩)
          = (MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k) := by
        rw [show (spinWeightBasis (K := K) (j + k) ⟨0, hm⟩ : spinSpace K (j + k))
            = ⟨spinWeight K (j + k) (⟨0, hm⟩ : Fin (j + k + 1)),
                spinWeight_mem (j + k) (⟨0, hm⟩ : Fin (j + k + 1))⟩ from
          spinWeightBasis_apply (K := K) (j + k) ⟨0, hm⟩]
        rw [cgMap_spinWeight]
        simp
      rw [hbi, map_zero, hcg, tensorE_high]
    · -- `i = n + 1`
      let i' : Fin (j + k + 1) := ⟨n, by omega⟩
      have hbi : spinESub (K := K) (j + k)
          (spinWeightBasis (K := K) (j + k) ⟨n + 1, hm⟩)
          = (((n : K) + 1) * (((j + k : ℕ) : K) - (n : K))) •
              spinWeightBasis (K := K) (j + k) i' := by
        apply Subtype.ext
        rw [spinESub_apply_coe, spinWeightBasis_apply, spinWeightBasis_apply,
          spinE_spinWeight_succ]
        simp [i']
      have hcg' : cgMap K j k (spinWeightBasis (K := K) (j + k) i')
          = (tensorF (K := K) ^ n)
              ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
        rw [show (spinWeightBasis (K := K) (j + k) i' : spinSpace K (j + k))
            = ⟨spinWeight K (j + k) i', spinWeight_mem (j + k) i'⟩ from
          spinWeightBasis_apply (K := K) (j + k) i']
        rw [cgMap_spinWeight]
      have hcg : cgMap K j k (spinWeightBasis (K := K) (j + k) ⟨n + 1, hm⟩)
          = (tensorF (K := K) ^ (n + 1))
              ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
        rw [show (spinWeightBasis (K := K) (j + k) ⟨n + 1, hm⟩ : spinSpace K (j + k))
            = ⟨spinWeight K (j + k) (⟨n + 1, hm⟩ : Fin (j + k + 1)),
                spinWeight_mem (j + k) (⟨n + 1, hm⟩ : Fin (j + k + 1))⟩ from
          spinWeightBasis_apply (K := K) (j + k) ⟨n + 1, hm⟩]
        rw [cgMap_spinWeight]
      rw [hbi, map_smul, hcg', hcg, tensorE_tensorF_pow_X0_succ]
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinESub_eq (j + k) p]
  exact h

end CGMap

end YangMills
