import Mathlib

/-!
# YangMills.Dressing

The algebraic core of the one-step dressing: a block splitting `P ⊕ Q`,
the Riccati map, and the invariant-graph lemma.

The Lean statements use real matrices for the blocks; `P` and `Q` are finite
index types.
-/

namespace YangMills

open Matrix

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- The block matrix of a splitting `P ⊕ Q`. -/
def blockH (Hp : Matrix P P ℝ) (V : Matrix P Q ℝ) (Hq : Matrix Q Q ℝ) :
    Matrix (P ⊕ Q) (P ⊕ Q) ℝ :=
  Matrix.fromBlocks Hp V Vᵀ Hq

/-- The Riccati map `R(X) = Vᵀ + H_q X − X H_p − X V X`. -/
def riccati (Hp : Matrix P P ℝ) (V : Matrix P Q ℝ) (Hq : Matrix Q Q ℝ)
    (X : Matrix Q P ℝ) : Matrix Q P ℝ :=
  Vᵀ + Hq * X - X * Hp - X * V * X

/-- The graph vector `u ↦ (u, X u)`. -/
def graphVec (X : Matrix Q P ℝ) (u : P → ℝ) : P ⊕ Q → ℝ :=
  Sum.elim u (X.mulVec u)

/--
If `X` solves the Riccati equation `R(X) = 0`, the graph of `X` is invariant
under `blockH`, and the restriction to the graph is the effective operator
`E = H_p + V X`.
-/
theorem invariant_graph {Hp : Matrix P P ℝ} {V : Matrix P Q ℝ} {Hq : Matrix Q Q ℝ}
    {X : Matrix Q P ℝ} (h : riccati Hp V Hq X = 0) (u : P → ℝ) :
    (blockH Hp V Hq).mulVec (graphVec X u)
      = graphVec X ((Hp + V * X).mulVec u) := by
  have hE : Vᵀ + Hq * X = X * (Hp + V * X) := by
    simp only [riccati] at h
    calc Vᵀ + Hq * X
        = (Vᵀ + Hq * X - X * Hp - X * V * X) + (X * Hp + X * V * X) := by abel
      _ = X * Hp + X * V * X := by rw [h, zero_add]
      _ = X * (Hp + V * X) := by
            rw [show X * (Hp + V * X) = X * Hp + X * (V * X) from Matrix.mul_add X Hp (V * X)]
            rw [Matrix.mul_assoc]
  simp only [blockH, Matrix.fromBlocks_mulVec, graphVec, Sum.elim_inl, Sum.elim_inr,
    Function.comp_def]
  ext z
  cases z with
  | inl p =>
    simp only [Sum.elim_inl]
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
  | inr q =>
    simp only [Sum.elim_inr]
    rw [Matrix.mulVec_mulVec (M := Hq) (N := X)]
    rw [← Matrix.add_mulVec]
    rw [hE]
    rw [Matrix.mulVec_mulVec]

end YangMills
