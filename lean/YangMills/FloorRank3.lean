import Mathlib
import YangMills.Floors

/-!
# YangMills.FloorRank3

The Casimir floor at **every** level for the rank-3 groups `Sp(3)` and `SO(7)`:
the statement `eq:gen-floor` of the note, `min_{|λ|=k} C₂(λ) ≥ ½ c_G k² + c_0 k`,
all `k`.

## Main results

* `sp3_floor_all` -- the exact `Sp(3)` floor `min_{p+q+s=k} C₂ = k²/4 + 3k/2`,
  attained at `(k,0,0)`;
* `so7_floor_growth` -- the `SO(7)` growth `k²/3 + 9k/4 ≤ C₂` for every diagram;
* `sp3_floor_growth` -- the `Sp(3)` growth `k²/4 + 3k/2 ≤ C₂` for every diagram.
-/

namespace YangMills

/-- **the `Sp(3)` floor at every level**: `min_{p+q+s=k} C₂ = k²/4 + 3k/2`, attained at `(k,0,0)`. -/
theorem sp3_floor_all (k : ℕ) :
    (∀ p q s : ℕ, p + q + s = k → (k : ℚ) ^ 2 / 4 + 3 * (k : ℚ) / 2 ≤ c2Sp3 p q s) ∧
    c2Sp3 k 0 0 = (k : ℚ) ^ 2 / 4 + 3 * (k : ℚ) / 2 := by
  constructor
  · intro p q s h
    have hk : (k : ℚ) = (p : ℚ) + q + s := by exact_mod_cast h.symm
    rw [hk]
    have hp : (0 : ℚ) ≤ p := Nat.cast_nonneg p
    have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg q
    have hs : (0 : ℚ) ≤ s := Nat.cast_nonneg s
    have hD :
        c2Sp3 p q s - (((p : ℚ) + q + s) ^ 2 / 4 + 3 * ((p : ℚ) + q + s) / 2)
          = 1 / 4 * (q : ℚ) ^ 2 + 1 / 2 * (s : ℚ) ^ 2 + 1 / 2 * (q : ℚ) * (s : ℚ)
            + (q : ℚ) + 3 / 2 * (s : ℚ) := by
      unfold c2Sp3
      ring
    nlinarith [sq_nonneg (q : ℚ), sq_nonneg (s : ℚ), mul_nonneg hq hs]
  · unfold c2Sp3
    push_cast
    ring

/-- **the `SO(7)` floor growth** (`eq:gen-floor`): with `c_G = 2/3`, `c_0 = 9/4`,
`½ c_G k² + c_0 k ≤ C₂` for every diagram, `k = p + q + s`. -/
theorem so7_floor_growth (p q s : ℕ) :
    (1 / 3 : ℚ) * ((p : ℚ) + q + s) ^ 2 + 9 / 4 * ((p : ℚ) + q + s) ≤ c2SO7 p q s := by
  have hp : (0 : ℚ) ≤ p := Nat.cast_nonneg p
  have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg q
  have hD :
      c2SO7 p q s - ((1 / 3 : ℚ) * ((p : ℚ) + q + s) ^ 2 + 9 / 4 * ((p : ℚ) + q + s))
        = 1 / 24 * ((s : ℚ) - 2 * (p : ℚ) + 4 * (q : ℚ)) ^ 2 + (p : ℚ) * (q : ℚ)
          + 1 / 4 * (p : ℚ) + 7 / 4 * (q : ℚ) := by
    unfold c2SO7
    ring
  nlinarith [sq_nonneg ((s : ℚ) - 2 * (p : ℚ) + 4 * (q : ℚ)), mul_nonneg hp hq]

/-- the `Sp(3)` growth in the `½ c_G k² + c_0 k` form with `c_G = 1/2`, `c_0 = 3/2`. -/
theorem sp3_floor_growth (p q s : ℕ) :
    (1 / 4 : ℚ) * ((p : ℚ) + q + s) ^ 2 + 3 / 2 * ((p : ℚ) + q + s) ≤ c2Sp3 p q s := by
  have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg q
  have hs : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  have hD :
      c2Sp3 p q s - ((1 / 4 : ℚ) * ((p : ℚ) + q + s) ^ 2 + 3 / 2 * ((p : ℚ) + q + s))
        = 1 / 4 * (q : ℚ) ^ 2 + 1 / 2 * (s : ℚ) ^ 2 + 1 / 2 * (q : ℚ) * (s : ℚ)
          + (q : ℚ) + 3 / 2 * (s : ℚ) := by
    unfold c2Sp3
    ring
  nlinarith [sq_nonneg (q : ℚ), sq_nonneg (s : ℚ), mul_nonneg hq hs]

end YangMills
