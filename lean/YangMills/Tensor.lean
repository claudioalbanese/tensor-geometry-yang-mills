import Mathlib
import YangMills.Spin

/-!
# YangMills.Tensor

The diagonal `sl₂` action on a tensor square of binary forms, the first step toward the
Clebsch–Gordan decomposition: the tensor product representation and its highest-weight vector.

Let `V = MvPolynomial (Fin 2) K` be the space of binary forms, with the `sl₂` action
`spinE`, `spinF`, `spinH` of `YangMills.Spin`. On the tensor square `V ⊗[K] V` we define the
diagonal (coproduct) operators `e ⊗ 1 + 1 ⊗ e`, `f ⊗ 1 + 1 ⊗ f` and `h ⊗ 1 + 1 ⊗ h`, and verify
that they satisfy the `sl₂` commutation relations. The pure tensor `X 0 ^ j ⊗ X 0 ^ k` is the
highest-weight vector of the tensor product, annihilated by the diagonal `e` with diagonal
`h`-eigenvalue `j + k`.

## Main results

* `YangMills.tensorE`, `YangMills.tensorF`, `YangMills.tensorH`: the diagonal `sl₂` operators
  `e ⊗ 1 + 1 ⊗ e`, `f ⊗ 1 + 1 ⊗ f`, `h ⊗ 1 + 1 ⊗ h` on the tensor square of binary forms.
* `YangMills.tensorE_comm_tensorF`, `YangMills.tensorH_comm_tensorE`,
  `YangMills.tensorH_comm_tensorF`: the diagonal `sl₂` commutation relations.
* `YangMills.tensorE_high`: the highest-weight vector `X 0 ^ j ⊗ X 0 ^ k` is annihilated by the
  diagonal `e`.
* `YangMills.tensorH_high`: that vector has diagonal `h`-eigenvalue `j + k`.
-/

namespace YangMills

open scoped TensorProduct

variable {K : Type*} [Field K]

/-- The diagonal (coproduct) `e` on the tensor square: `e ⊗ 1 + 1 ⊗ e`. -/
noncomputable def tensorE :
    Module.End K (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :=
  TensorProduct.map spinE LinearMap.id + TensorProduct.map LinearMap.id spinE

/-- The diagonal `f`: `f ⊗ 1 + 1 ⊗ f`. -/
noncomputable def tensorF :
    Module.End K (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :=
  TensorProduct.map spinF LinearMap.id + TensorProduct.map LinearMap.id spinF

/-- The diagonal `h`: `h ⊗ 1 + 1 ⊗ h`. -/
noncomputable def tensorH :
    Module.End K (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :=
  TensorProduct.map spinH LinearMap.id + TensorProduct.map LinearMap.id spinH

/-- `tensorE` acts on a pure tensor as `e ⊗ 1 + 1 ⊗ e`. -/
lemma tensorE_tmul (x y : MvPolynomial (Fin 2) K) :
    tensorE (x ⊗ₜ[K] y) = spinE x ⊗ₜ[K] y + x ⊗ₜ[K] spinE y := by
  simp [tensorE]

/-- `tensorF` acts on a pure tensor as `f ⊗ 1 + 1 ⊗ f`. -/
lemma tensorF_tmul (x y : MvPolynomial (Fin 2) K) :
    tensorF (x ⊗ₜ[K] y) = spinF x ⊗ₜ[K] y + x ⊗ₜ[K] spinF y := by
  simp [tensorF]

/-- `tensorH` acts on a pure tensor as `h ⊗ 1 + 1 ⊗ h`. -/
lemma tensorH_tmul (x y : MvPolynomial (Fin 2) K) :
    tensorH (x ⊗ₜ[K] y) = spinH x ⊗ₜ[K] y + x ⊗ₜ[K] spinH y := by
  simp [tensorH]

/-- Pointwise form of `⁅e, f⁆ = h`. -/
lemma spinE_comm_spinF_apply (p : MvPolynomial (Fin 2) K) :
    spinE (spinF p) - spinF (spinE p) = spinH p := by
  have h := congrArg (fun f : Module.End K (MvPolynomial (Fin 2) K) => f p) spinE_comm_spinF
  rwa [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at h

/-- Pointwise form of `⁅h, e⁆ = 2 • e`. -/
lemma spinH_comm_spinE_apply (p : MvPolynomial (Fin 2) K) :
    spinH (spinE p) - spinE (spinH p) = (2 : K) • spinE p := by
  have h := congrArg (fun f : Module.End K (MvPolynomial (Fin 2) K) => f p) spinH_comm_spinE
  rwa [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Module.End.mul_apply] at h

/-- Pointwise form of `⁅h, f⁆ = -2 • f`. -/
lemma spinH_comm_spinF_apply (p : MvPolynomial (Fin 2) K) :
    spinH (spinF p) - spinF (spinH p) = (-2 : K) • spinF p := by
  have h := congrArg (fun f : Module.End K (MvPolynomial (Fin 2) K) => f p) spinH_comm_spinF
  rwa [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Module.End.mul_apply] at h

/-- `⁅tensorE, tensorF⁆ = tensorH`. -/
theorem tensorE_comm_tensorF :
    ⁅(tensorE (K := K)), (tensorF (K := K))⁆ = (tensorH (K := K)) := by
  rw [Ring.lie_def]
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  calc tensorE (tensorF (x ⊗ₜ[K] y)) - tensorF (tensorE (x ⊗ₜ[K] y))
      = tensorE (spinF x ⊗ₜ[K] y + x ⊗ₜ[K] spinF y)
          - tensorF (spinE x ⊗ₜ[K] y + x ⊗ₜ[K] spinE y) := by
        rw [tensorF_tmul, tensorE_tmul]
    _ = (tensorE (spinF x ⊗ₜ[K] y) + tensorE (x ⊗ₜ[K] spinF y))
          - (tensorF (spinE x ⊗ₜ[K] y) + tensorF (x ⊗ₜ[K] spinE y)) := by
        rw [map_add, map_add]
    _ = ((spinE (spinF x) ⊗ₜ[K] y + spinF x ⊗ₜ[K] spinE y)
            + (spinE x ⊗ₜ[K] spinF y + x ⊗ₜ[K] spinE (spinF y)))
          - ((spinF (spinE x) ⊗ₜ[K] y + spinE x ⊗ₜ[K] spinF y)
            + (spinF x ⊗ₜ[K] spinE y + x ⊗ₜ[K] spinF (spinE y))) := by
        rw [tensorE_tmul, tensorE_tmul, tensorF_tmul, tensorF_tmul]
    _ = (spinE (spinF x) ⊗ₜ[K] y - spinF (spinE x) ⊗ₜ[K] y)
          + (x ⊗ₜ[K] spinE (spinF y) - x ⊗ₜ[K] spinF (spinE y)) := by
        abel
    _ = spinH x ⊗ₜ[K] y + x ⊗ₜ[K] spinH y := by
        rw [show spinE (spinF x) ⊗ₜ[K] y - spinF (spinE x) ⊗ₜ[K] y
              = spinH x ⊗ₜ[K] y by
              rw [← TensorProduct.sub_tmul, spinE_comm_spinF_apply],
            show x ⊗ₜ[K] spinE (spinF y) - x ⊗ₜ[K] spinF (spinE y)
              = x ⊗ₜ[K] spinH y by
              rw [← TensorProduct.tmul_sub, spinE_comm_spinF_apply]]
    _ = tensorH (x ⊗ₜ[K] y) := by
        rw [tensorH_tmul]

/-- `⁅tensorH, tensorE⁆ = 2 • tensorE`. -/
theorem tensorH_comm_tensorE :
    ⁅(tensorH (K := K)), (tensorE (K := K))⁆ = (2 : K) • (tensorE (K := K)) := by
  rw [Ring.lie_def]
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.smul_apply]
  calc tensorH (tensorE (x ⊗ₜ[K] y)) - tensorE (tensorH (x ⊗ₜ[K] y))
      = tensorH (spinE x ⊗ₜ[K] y + x ⊗ₜ[K] spinE y)
          - tensorE (spinH x ⊗ₜ[K] y + x ⊗ₜ[K] spinH y) := by
        rw [tensorE_tmul, tensorH_tmul]
    _ = (tensorH (spinE x ⊗ₜ[K] y) + tensorH (x ⊗ₜ[K] spinE y))
          - (tensorE (spinH x ⊗ₜ[K] y) + tensorE (x ⊗ₜ[K] spinH y)) := by
        rw [map_add, map_add]
    _ = ((spinH (spinE x) ⊗ₜ[K] y + spinE x ⊗ₜ[K] spinH y)
            + (spinH x ⊗ₜ[K] spinE y + x ⊗ₜ[K] spinH (spinE y)))
          - ((spinE (spinH x) ⊗ₜ[K] y + spinH x ⊗ₜ[K] spinE y)
            + (spinE x ⊗ₜ[K] spinH y + x ⊗ₜ[K] spinE (spinH y))) := by
        rw [tensorH_tmul, tensorH_tmul, tensorE_tmul, tensorE_tmul]
    _ = (spinH (spinE x) ⊗ₜ[K] y - spinE (spinH x) ⊗ₜ[K] y)
          + (x ⊗ₜ[K] spinH (spinE y) - x ⊗ₜ[K] spinE (spinH y)) := by
        abel
    _ = (2 : K) • (spinE x ⊗ₜ[K] y) + (2 : K) • (x ⊗ₜ[K] spinE y) := by
        rw [show spinH (spinE x) ⊗ₜ[K] y - spinE (spinH x) ⊗ₜ[K] y
              = (2 : K) • (spinE x ⊗ₜ[K] y) by
              rw [← TensorProduct.sub_tmul, spinH_comm_spinE_apply,
                TensorProduct.smul_tmul, TensorProduct.tmul_smul],
            show x ⊗ₜ[K] spinH (spinE y) - x ⊗ₜ[K] spinE (spinH y)
              = (2 : K) • (x ⊗ₜ[K] spinE y) by
              rw [← TensorProduct.tmul_sub, spinH_comm_spinE_apply,
                TensorProduct.tmul_smul]]
    _ = (2 : K) • tensorE (x ⊗ₜ[K] y) := by
        rw [← smul_add, tensorE_tmul]

/-- `⁅tensorH, tensorF⁆ = -2 • tensorF`. -/
theorem tensorH_comm_tensorF :
    ⁅(tensorH (K := K)), (tensorF (K := K))⁆ = (-2 : K) • (tensorF (K := K)) := by
  rw [Ring.lie_def]
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.smul_apply]
  calc tensorH (tensorF (x ⊗ₜ[K] y)) - tensorF (tensorH (x ⊗ₜ[K] y))
      = tensorH (spinF x ⊗ₜ[K] y + x ⊗ₜ[K] spinF y)
          - tensorF (spinH x ⊗ₜ[K] y + x ⊗ₜ[K] spinH y) := by
        rw [tensorF_tmul, tensorH_tmul]
    _ = (tensorH (spinF x ⊗ₜ[K] y) + tensorH (x ⊗ₜ[K] spinF y))
          - (tensorF (spinH x ⊗ₜ[K] y) + tensorF (x ⊗ₜ[K] spinH y)) := by
        rw [map_add, map_add]
    _ = ((spinH (spinF x) ⊗ₜ[K] y + spinF x ⊗ₜ[K] spinH y)
            + (spinH x ⊗ₜ[K] spinF y + x ⊗ₜ[K] spinH (spinF y)))
          - ((spinF (spinH x) ⊗ₜ[K] y + spinH x ⊗ₜ[K] spinF y)
            + (spinF x ⊗ₜ[K] spinH y + x ⊗ₜ[K] spinF (spinH y))) := by
        rw [tensorH_tmul, tensorH_tmul, tensorF_tmul, tensorF_tmul]
    _ = (spinH (spinF x) ⊗ₜ[K] y - spinF (spinH x) ⊗ₜ[K] y)
          + (x ⊗ₜ[K] spinH (spinF y) - x ⊗ₜ[K] spinF (spinH y)) := by
        abel
    _ = (-2 : K) • (spinF x ⊗ₜ[K] y) + (-2 : K) • (x ⊗ₜ[K] spinF y) := by
        rw [show spinH (spinF x) ⊗ₜ[K] y - spinF (spinH x) ⊗ₜ[K] y
              = (-2 : K) • (spinF x ⊗ₜ[K] y) by
              rw [← TensorProduct.sub_tmul, spinH_comm_spinF_apply,
                TensorProduct.smul_tmul, TensorProduct.tmul_smul],
            show x ⊗ₜ[K] spinH (spinF y) - x ⊗ₜ[K] spinF (spinH y)
              = (-2 : K) • (x ⊗ₜ[K] spinF y) by
              rw [← TensorProduct.tmul_sub, spinH_comm_spinF_apply,
                TensorProduct.tmul_smul]]
    _ = (-2 : K) • tensorF (x ⊗ₜ[K] y) := by
        rw [← smul_add, tensorF_tmul]

/-- The highest-weight vector `X 0 ^ j ⊗ X 0 ^ k` is annihilated by the diagonal `e`. -/
theorem tensorE_high (j k : ℕ) :
    tensorE (K := K) ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) = 0 := by
  rw [tensorE_tmul, spinE_X0_pow, spinE_X0_pow]
  simp

/-- It has `h`-eigenvalue `j + k`. -/
theorem tensorH_high (j k : ℕ) :
    tensorH (K := K) ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))
      = (((j + k : ℕ)) : K) • ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
  rw [tensorH_tmul, spinH_X0_pow, spinH_X0_pow]
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  rw [← add_smul, ← Nat.cast_add]

end YangMills
