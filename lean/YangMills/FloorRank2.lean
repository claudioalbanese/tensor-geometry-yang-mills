import Mathlib
import YangMills.Floors
import YangMills.Simple

/-!
# YangMills.FloorRank2

The Casimir floor at **every** level for the rank-2 groups `Sp(2) ≅ SO(5)` and
`G₂`: the statement `eq:gen-floor` of the note, `min_{|λ|=k} C₂(λ) ≥ ½ c_G k² + c_0 k`
with the exact constants, all `k`:

* `sp2_floor_all` -- `min_{p+q=k} C₂ = k²/4 + k`, attained at `(0,k)`;
* `g2_floor_all` -- `min_{p+q=k} C₂ = k²/3 + 5k/3`, attained at `(0,k)`;
* `sp2_floor_growth`, `g2_floor_growth` -- the same inequalities with the
  level substituted, in the `½ c_G k² + c_0 k` form with `c_G = 1/2` resp.
  `2/3` and `c_0 = 1` resp. `5/3`.
-/

namespace YangMills

/-! ### Helper identities -/

/-- The residual of the `Sp(2)` floor is `p(p+2)/4 ≥ 0`. -/
private lemma c2Sp2_growth (p q : ℕ) :
    (1 / 4 : ℚ) * ((p : ℚ) + q) ^ 2 + ((p : ℚ) + q) ≤ c2Sp2 p q := by
  have h : c2Sp2 p q
      - ((1 / 4 : ℚ) * ((p : ℚ) + q) ^ 2 + ((p : ℚ) + q))
      = (p : ℚ) * ((p : ℚ) + 2) / 4 := by
    unfold c2Sp2
    ring
  have hp : (0 : ℚ) ≤ (p : ℚ) := Nat.cast_nonneg p
  have hnn : (0 : ℚ) ≤ (p : ℚ) * ((p : ℚ) + 2) / 4 :=
    div_nonneg (mul_nonneg hp (by linarith)) (by norm_num)
  linarith

/-- The residual of the `G₂` floor is `p(2p+q+4)/3 ≥ 0`. -/
private lemma c2G2_growth (p q : ℕ) :
    (1 / 3 : ℚ) * ((p : ℚ) + q) ^ 2 + 5 / 3 * ((p : ℚ) + q) ≤ c2G2 p q := by
  have h : c2G2 p q
      - ((1 / 3 : ℚ) * ((p : ℚ) + q) ^ 2 + 5 / 3 * ((p : ℚ) + q))
      = (p : ℚ) * (2 * (p : ℚ) + (q : ℚ) + 4) / 3 := by
    unfold c2G2
    ring
  have hp : (0 : ℚ) ≤ (p : ℚ) := Nat.cast_nonneg p
  have hq : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have hnn : (0 : ℚ) ≤ (p : ℚ) * (2 * (p : ℚ) + (q : ℚ) + 4) / 3 :=
    div_nonneg (mul_nonneg hp (by linarith)) (by norm_num)
  linarith

/-! ### The floors at every level -/

/-- **the `Sp(2)` floor at every level**: `min_{p+q=k} C₂ = k²/4 + k`, attained at `(0,k)`. -/
theorem sp2_floor_all (k : ℕ) :
    (∀ p q : ℕ, p + q = k → (k : ℚ) ^ 2 / 4 + (k : ℚ) ≤ c2Sp2 p q) ∧
    c2Sp2 0 k = (k : ℚ) ^ 2 / 4 + (k : ℚ) := by
  constructor
  · intro p q h
    have hk : (k : ℚ) = (p : ℚ) + (q : ℚ) := by
      rw [← h]
      push_cast
      ring
    have hbridge : (k : ℚ) ^ 2 / 4 + (k : ℚ)
        = (1 / 4 : ℚ) * ((p : ℚ) + q) ^ 2 + ((p : ℚ) + q) := by
      rw [hk]
      ring
    rw [hbridge]
    exact c2Sp2_growth p q
  · unfold c2Sp2
    push_cast
    ring

/-- **the `G₂` floor at every level**: `min_{p+q=k} C₂ = k²/3 + 5k/3`, attained at `(0,k)`. -/
theorem g2_floor_all (k : ℕ) :
    (∀ p q : ℕ, p + q = k → (k : ℚ) ^ 2 / 3 + 5 * (k : ℚ) / 3 ≤ c2G2 p q) ∧
    c2G2 0 k = (k : ℚ) ^ 2 / 3 + 5 * (k : ℚ) / 3 := by
  constructor
  · intro p q h
    have hk : (k : ℚ) = (p : ℚ) + (q : ℚ) := by
      rw [← h]
      push_cast
      ring
    have hbridge : (k : ℚ) ^ 2 / 3 + 5 * (k : ℚ) / 3
        = (1 / 3 : ℚ) * ((p : ℚ) + q) ^ 2 + 5 / 3 * ((p : ℚ) + q) := by
      rw [hk]
      ring
    rw [hbridge]
    exact c2G2_growth p q
  · unfold c2G2
    push_cast
    ring

/-! ### The `eq:gen-floor` form -/

/-- the same floors in the `eq:gen-floor` form `½ c_G k² + c_0 k` with the paper's constants
`c_G = ½` (`Sp(2)`) and `c_G = 2/3` (`G₂`), `c_0 = 1` resp. `5/3`. -/
theorem sp2_floor_growth (p q : ℕ) :
    (1 / 4 : ℚ) * ((p : ℚ) + q) ^ 2 + ((p : ℚ) + q) ≤ c2Sp2 p q :=
  c2Sp2_growth p q

/-- the `G₂` floor in the `eq:gen-floor` form with `c_G = 2/3`, `c_0 = 5/3`. -/
theorem g2_floor_growth (p q : ℕ) :
    (1 / 3 : ℚ) * ((p : ℚ) + q) ^ 2 + 5 / 3 * ((p : ℚ) + q) ≤ c2G2 p q :=
  c2G2_growth p q

end YangMills
