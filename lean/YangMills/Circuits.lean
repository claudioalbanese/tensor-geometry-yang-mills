import Mathlib

/-!
# YangMills.Circuits

The closure of the circuit algebra for `SU(2)` (§10 of
`tensor-geometry-yang-mills.tex`).

For `A, B ∈ SL(2,ℂ)` one has `B⁻¹ = tr B · 1 − B` (Cayley–Hamilton in
`2 × 2` with `det B = 1`), hence

    tr(AB) + tr(A B⁻¹) = tr A · tr B .

So the product of two circuit operators `χ_{1/2}(hol_γ) χ_{1/2}(hol_{γ'})` is
a sum of two circuits, and a circuit *network* is a sum of circuits.
-/

namespace YangMills

open Matrix

/-- Cayley–Hamilton for `2 × 2` matrices: `A (tr A · 1 − A) = det A • 1`. -/
theorem mul_trace_sub_self (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A * (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) = A.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- For `det B = 1`, `B⁻¹ = tr B · 1 − B` and therefore
`tr(AB) + tr(A B⁻¹) = tr A · tr B`: the circuit algebra closes. -/
theorem trace_mul_add_trace_mul_inv (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * B).trace + (A * (B.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B)).trace
      = A.trace * B.trace := by
  have h1 : A * (B.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B)
      = B.trace • A - A * B := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [h1, Matrix.trace_sub, Matrix.trace_smul]
  ring

end YangMills
