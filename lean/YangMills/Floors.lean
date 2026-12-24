import Mathlib

/-!
# YangMills.Floors

The floors of the quadratic Casimir at fixed number of fundamental factors,
`|λ| := ∑ pᵢ = k`, for the groups of §“All compact simple groups” of
`tensor-geometry-yang-mills.tex` other than `SU(n)` and `G₂`
(`YangMills.SUn`, `YangMills.Simple`):

* `c2Sp2`, `c2Sp3`, `c2SO7`, `c2F4` -- the Casimir in the normalisation
  `(θ,θ) = 2` from the Gram matrix of \eqref{eq:gen-gram} (Gram matrix
  `(ωᵢ,ωⱼ) = dᵢdⱼ (C⁻¹)ᵢⱼ` and `(ωᵢ,ρ)` computed from the Cartan matrix);
* `sp2_floor_one` … `f4_floor_four` -- the floors at `k = 1,2,3,4` printed in
  the note: `5/4, 3, 21/4, 8` (`Sp(2)`), `7/4, 4, 27/4, 10` (`Sp(3)`),
  `21/8, 6, 10, 117/8` (`SO(7)`), `6, 13, 21, 30` (`F₄`);
* `sp2_adjoint` … `f4_adjoint` -- `C₂(adj) = h^∨`: `3, 4, 5, 9`.
-/

namespace YangMills

/-! ### $Sp(2) \cong SO(5)$ -/

/-- The quadratic Casimir of $Sp(2) \cong SO(5)$ in the normalisation `(θ,θ) = 2`,
in the Dynkin labels `p, q`: `½⟨λ,λ⟩ + ⟨λ,ρ⟩` with the Gram matrix
`(ωᵢ,ωⱼ)` and `(ωᵢ,ρ)` from the Cartan matrix (eq. gen-gram of the note). -/
def c2Sp2 (p q : ℕ) : ℚ :=
  1 / 2 * (p : ℚ)^2 + 1 / 4 * (q : ℚ)^2 + 1 / 2 * (p : ℚ) * (q : ℚ) + 3 / 2 * (p : ℚ) + (q : ℚ)

/-- The floor of $C_2$ at $|λ| = 1$ for $Sp(2) \cong SO(5)$: $5/4$. -/
theorem sp2_floor_one :
    (∀ p q : ℕ, p + q = 1 → (5/4 : ℚ) ≤ c2Sp2 p q) ∧ c2Sp2 0 1 = 5/4 := by
  constructor
  · intro p q h
    have hp : p ≤ 1 := by omega
    have hq : q ≤ 1 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals (norm_num at h)
    all_goals norm_num [c2Sp2]
  · norm_num [c2Sp2]

/-- The floor of $C_2$ at $|λ| = 2$ for $Sp(2) \cong SO(5)$: $3$. -/
theorem sp2_floor_two :
    (∀ p q : ℕ, p + q = 2 → (3 : ℚ) ≤ c2Sp2 p q) ∧ c2Sp2 0 2 = 3 := by
  constructor
  · intro p q h
    have hp : p ≤ 2 := by omega
    have hq : q ≤ 2 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals (norm_num at h)
    all_goals norm_num [c2Sp2]
  · norm_num [c2Sp2]

/-- The floor of $C_2$ at $|λ| = 3$ for $Sp(2) \cong SO(5)$: $21/4$. -/
theorem sp2_floor_three :
    (∀ p q : ℕ, p + q = 3 → (21/4 : ℚ) ≤ c2Sp2 p q) ∧ c2Sp2 0 3 = 21/4 := by
  constructor
  · intro p q h
    have hp : p ≤ 3 := by omega
    have hq : q ≤ 3 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals (norm_num at h)
    all_goals norm_num [c2Sp2]
  · norm_num [c2Sp2]

/-- The floor of $C_2$ at $|λ| = 4$ for $Sp(2) \cong SO(5)$: $8$. -/
theorem sp2_floor_four :
    (∀ p q : ℕ, p + q = 4 → (8 : ℚ) ≤ c2Sp2 p q) ∧ c2Sp2 0 4 = 8 := by
  constructor
  · intro p q h
    have hp : p ≤ 4 := by omega
    have hq : q ≤ 4 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals (norm_num at h)
    all_goals norm_num [c2Sp2]
  · norm_num [c2Sp2]

/-- $C_2(\text{adj}) = 3 = h^\vee$ for $Sp(2) \cong SO(5)$: the adjoint is `(0,2)`. -/
theorem sp2_adjoint : c2Sp2 0 2 = 3 := by norm_num [c2Sp2]

/-! ### $Sp(3)$ -/

/-- The quadratic Casimir of $Sp(3)$ in the normalisation `(θ,θ) = 2`,
in the Dynkin labels `p, q, s`, from the Cartan matrix of $Sp(3)$. -/
def c2Sp3 (p q s : ℕ) : ℚ :=
  1 / 4 * (p : ℚ)^2 + 1 / 2 * (q : ℚ)^2 + 3 / 4 * (s : ℚ)^2 + 1 / 2 * (p : ℚ) * (q : ℚ) + 1 / 2 * (p : ℚ) * (s : ℚ) + (q : ℚ) * (s : ℚ) + 3 / 2 * (p : ℚ) + 5 / 2 * (q : ℚ) + 3 * (s : ℚ)

/-- The floor of $C_2$ at $|λ| = 1$ for $Sp(3)$: $7/4$. -/
theorem sp3_floor_one :
    (∀ p q s : ℕ, p + q + s = 1 → (7/4 : ℚ) ≤ c2Sp3 p q s) ∧ c2Sp3 1 0 0 = 7/4 := by
  constructor
  · intro p q s h
    have hp : p ≤ 1 := by omega
    have hq : q ≤ 1 := by omega
    have hs : s ≤ 1 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals (norm_num at h)
    all_goals norm_num [c2Sp3]
  · norm_num [c2Sp3]

/-- The floor of $C_2$ at $|λ| = 2$ for $Sp(3)$: $4$. -/
theorem sp3_floor_two :
    (∀ p q s : ℕ, p + q + s = 2 → (4 : ℚ) ≤ c2Sp3 p q s) ∧ c2Sp3 2 0 0 = 4 := by
  constructor
  · intro p q s h
    have hp : p ≤ 2 := by omega
    have hq : q ≤ 2 := by omega
    have hs : s ≤ 2 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals (norm_num at h)
    all_goals norm_num [c2Sp3]
  · norm_num [c2Sp3]

/-- The floor of $C_2$ at $|λ| = 3$ for $Sp(3)$: $27/4$. -/
theorem sp3_floor_three :
    (∀ p q s : ℕ, p + q + s = 3 → (27/4 : ℚ) ≤ c2Sp3 p q s) ∧ c2Sp3 3 0 0 = 27/4 := by
  constructor
  · intro p q s h
    have hp : p ≤ 3 := by omega
    have hq : q ≤ 3 := by omega
    have hs : s ≤ 3 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals (norm_num at h)
    all_goals norm_num [c2Sp3]
  · norm_num [c2Sp3]

/-- The floor of $C_2$ at $|λ| = 4$ for $Sp(3)$: $10$. -/
theorem sp3_floor_four :
    (∀ p q s : ℕ, p + q + s = 4 → (10 : ℚ) ≤ c2Sp3 p q s) ∧ c2Sp3 4 0 0 = 10 := by
  constructor
  · intro p q s h
    have hp : p ≤ 4 := by omega
    have hq : q ≤ 4 := by omega
    have hs : s ≤ 4 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals (norm_num at h)
    all_goals norm_num [c2Sp3]
  · norm_num [c2Sp3]

/-- $C_2(\text{adj}) = 4 = h^\vee$ for $Sp(3)$: the adjoint is `(2,0,0)`. -/
theorem sp3_adjoint : c2Sp3 2 0 0 = 4 := by norm_num [c2Sp3]

/-! ### $SO(7)$ -/

/-- The quadratic Casimir of $SO(7)$ in the normalisation `(θ,θ) = 2`,
in the Dynkin labels `p, q, s`, from the Cartan matrix of $SO(7)$. -/
def c2SO7 (p q s : ℕ) : ℚ :=
  1 / 2 * (p : ℚ)^2 + (q : ℚ)^2 + 3 / 8 * (s : ℚ)^2 + (p : ℚ) * (q : ℚ) + 1 / 2 * (p : ℚ) * (s : ℚ) + (q : ℚ) * (s : ℚ) + 5 / 2 * (p : ℚ) + 4 * (q : ℚ) + 9 / 4 * (s : ℚ)

/-- The floor of $C_2$ at $|λ| = 1$ for $SO(7)$: $21/8$. -/
theorem so7_floor_one :
    (∀ p q s : ℕ, p + q + s = 1 → (21/8 : ℚ) ≤ c2SO7 p q s) ∧ c2SO7 0 0 1 = 21/8 := by
  constructor
  · intro p q s h
    have hp : p ≤ 1 := by omega
    have hq : q ≤ 1 := by omega
    have hs : s ≤ 1 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals (norm_num at h)
    all_goals norm_num [c2SO7]
  · norm_num [c2SO7]

/-- The floor of $C_2$ at $|λ| = 2$ for $SO(7)$: $6$. -/
theorem so7_floor_two :
    (∀ p q s : ℕ, p + q + s = 2 → (6 : ℚ) ≤ c2SO7 p q s) ∧ c2SO7 0 0 2 = 6 := by
  constructor
  · intro p q s h
    have hp : p ≤ 2 := by omega
    have hq : q ≤ 2 := by omega
    have hs : s ≤ 2 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals (norm_num at h)
    all_goals norm_num [c2SO7]
  · norm_num [c2SO7]

/-- The floor of $C_2$ at $|λ| = 3$ for $SO(7)$: $10$. -/
theorem so7_floor_three :
    (∀ p q s : ℕ, p + q + s = 3 → (10 : ℚ) ≤ c2SO7 p q s) ∧ c2SO7 1 0 2 = 10 := by
  constructor
  · intro p q s h
    have hp : p ≤ 3 := by omega
    have hq : q ≤ 3 := by omega
    have hs : s ≤ 3 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals (norm_num at h)
    all_goals norm_num [c2SO7]
  · norm_num [c2SO7]

/-- The floor of $C_2$ at $|λ| = 4$ for $SO(7)$: $117/8$. -/
theorem so7_floor_four :
    (∀ p q s : ℕ, p + q + s = 4 → (117/8 : ℚ) ≤ c2SO7 p q s) ∧ c2SO7 1 0 3 = 117/8 := by
  constructor
  · intro p q s h
    have hp : p ≤ 4 := by omega
    have hq : q ≤ 4 := by omega
    have hs : s ≤ 4 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals (norm_num at h)
    all_goals norm_num [c2SO7]
  · norm_num [c2SO7]

/-- $C_2(\text{adj}) = 5 = h^\vee$ for $SO(7)$: the adjoint is `(0,1,0)`. -/
theorem so7_adjoint : c2SO7 0 1 0 = 5 := by norm_num [c2SO7]

/-! ### $F_4$ -/

/-- The quadratic Casimir of $F_4$ in the normalisation `(θ,θ) = 2`,
in the Dynkin labels `p, q, s, t`, from the Cartan matrix of $F_4$. -/
def c2F4 (p q s t : ℕ) : ℚ :=
  1 / 2 * (p : ℚ)^2 + 3 / 2 * (q : ℚ)^2 + 3 * (s : ℚ)^2 + (t : ℚ)^2 + 3 / 2 * (p : ℚ) * (q : ℚ) + 2 * (p : ℚ) * (s : ℚ) + (p : ℚ) * (t : ℚ) + 4 * (q : ℚ) * (s : ℚ) + 2 * (q : ℚ) * (t : ℚ) + 3 * (s : ℚ) * (t : ℚ) + 11 / 2 * (p : ℚ) + 21 / 2 * (q : ℚ) + 15 * (s : ℚ) + 8 * (t : ℚ)

/-- The floor of $C_2$ at $|λ| = 1$ for $F_4$: $6$. -/
theorem f4_floor_one :
    (∀ p q s t : ℕ, p + q + s + t = 1 → (6 : ℚ) ≤ c2F4 p q s t) ∧ c2F4 1 0 0 0 = 6 := by
  constructor
  · intro p q s t h
    have hp : p ≤ 1 := by omega
    have hq : q ≤ 1 := by omega
    have hs : s ≤ 1 := by omega
    have ht : t ≤ 1 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals interval_cases t
    all_goals (norm_num at h)
    all_goals norm_num [c2F4]
  · norm_num [c2F4]

/-- The floor of $C_2$ at $|λ| = 2$ for $F_4$: $13$. -/
theorem f4_floor_two :
    (∀ p q s t : ℕ, p + q + s + t = 2 → (13 : ℚ) ≤ c2F4 p q s t) ∧ c2F4 2 0 0 0 = 13 := by
  constructor
  · intro p q s t h
    have hp : p ≤ 2 := by omega
    have hq : q ≤ 2 := by omega
    have hs : s ≤ 2 := by omega
    have ht : t ≤ 2 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals interval_cases t
    all_goals (norm_num at h)
    all_goals norm_num [c2F4]
  · norm_num [c2F4]

/-- The floor of $C_2$ at $|λ| = 3$ for $F_4$: $21$. -/
theorem f4_floor_three :
    (∀ p q s t : ℕ, p + q + s + t = 3 → (21 : ℚ) ≤ c2F4 p q s t) ∧ c2F4 3 0 0 0 = 21 := by
  constructor
  · intro p q s t h
    have hp : p ≤ 3 := by omega
    have hq : q ≤ 3 := by omega
    have hs : s ≤ 3 := by omega
    have ht : t ≤ 3 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals interval_cases t
    all_goals (norm_num at h)
    all_goals norm_num [c2F4]
  · norm_num [c2F4]

/-- The floor of $C_2$ at $|λ| = 4$ for $F_4$: $30$. -/
theorem f4_floor_four :
    (∀ p q s t : ℕ, p + q + s + t = 4 → (30 : ℚ) ≤ c2F4 p q s t) ∧ c2F4 4 0 0 0 = 30 := by
  constructor
  · intro p q s t h
    have hp : p ≤ 4 := by omega
    have hq : q ≤ 4 := by omega
    have hs : s ≤ 4 := by omega
    have ht : t ≤ 4 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases s
    all_goals interval_cases t
    all_goals (norm_num at h)
    all_goals norm_num [c2F4]
  · norm_num [c2F4]

/-- $C_2(\text{adj}) = 9 = h^\vee$ for $F_4$: the adjoint is `(0,0,0,1)`. -/
theorem f4_adjoint : c2F4 0 0 0 1 = 9 := by norm_num [c2F4]

end YangMills
