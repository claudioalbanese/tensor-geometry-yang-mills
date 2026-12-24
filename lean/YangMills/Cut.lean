import Mathlib

/-!
# YangMills.Cut

The finite-dimensional layer of the level cut of a lattice gauge theory on a
block: the data `K(λ) = A + λ B'` of the cut (`Cut`), its spectrum
(`eigs`), its ground energy (`ground`) and its gap (`gap`).

This is the first layer of the formal statement of Theorem 11.1 of
`tensor-geometry-yang-mills.tex`; see `FORMALISATION.md` for the layers and
for what is still missing.
-/

namespace YangMills

open Matrix

/-- A *level cut*: the finite-dimensional data of the Kogut--Susskind
Hamiltonian of the cut, `K(λ) = A + λ B'`, with `A` (electric) and `B'`
(magnetic) self-adjoint on a finite-dimensional real Hilbert space of
dimension `dim ≥ 2`. -/
structure Cut where
  dim : ℕ
  hdim : 2 ≤ dim
  A : Matrix (Fin dim) (Fin dim) ℝ
  B : Matrix (Fin dim) (Fin dim) ℝ
  hA : A.IsHermitian
  hB : B.IsHermitian

namespace Cut

variable (c : Cut)

/-- The Hamiltonian of the cut, `K(λ) = A + λ B'`. -/
def K (lam : ℝ) : Matrix (Fin c.dim) (Fin c.dim) ℝ := c.A + lam • c.B

theorem K_isHermitian (lam : ℝ) : (c.K lam).IsHermitian :=
  c.hA.add (c.hB.smul (isSelfAdjoint_iff.mpr (star_trivial lam)))

/-- The spectrum of `K(λ)` as a function `Fin dim → ℝ` (Mathlib's
`IsHermitian.eigenvalues`). -/
noncomputable def eigs (lam : ℝ) : Fin c.dim → ℝ :=
  (c.K_isHermitian lam).eigenvalues

/-- The ground energy `E₀(λ)`: the least eigenvalue of `K(λ)`. -/
noncomputable def ground (lam : ℝ) : ℝ := sInf (Set.range (c.eigs lam))

/-- The gap `μ(λ)` above the ground state: the least excess of an eigenvalue
over the ground energy (and `0` when the ground state is degenerate). -/
noncomputable def gap (lam : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ j : Fin c.dim, c.ground lam < c.eigs lam j ∧
    d = c.eigs lam j - c.ground lam}

end Cut

end YangMills
