import Mathlib

/-!
# YangMills.LevelCut

The matrix form of the reachability bound, which is the combinatorial content
of item (i) of Theorem 11.1 (`tensor-geometry-yang-mills.tex`, §"Removing the
`j` cut"):

* `coefMat A B m k` is the coefficient of `λ^k` in `(A + λ B)^m`;
* `coefMat_level_le`: if `A` preserves the level and `B` moves it by at most
  one on its nonzero entries, then a nonzero coefficient of `λ^k` in the entry
  `(i, j)` forces `lev j ≤ lev i + k`.

Read with `i` the (level-0) vacuum state: the coefficient of `λ^k` only
connects to states of level at most `k`, so the level-`L` cut reproduces every
coefficient of order `k ≤ L`.
-/

namespace YangMills

open Matrix

/-- The coefficient of `λ^k` in `(A + λ B)^m`, as a matrix:
`coefMat A B 0 0 = 1`, `coefMat A B 0 (k+1) = 0`, and
`coefMat A B (m+1) k = coefMat A B m k * A + coefMat A B m (k-1) * B`. -/
def coefMat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => coefMat A B m 0 * A
  | m + 1, k + 1 => coefMat A B m (k + 1) * A + coefMat A B m k * B

/-- The level bound: if `A` preserves the level (`A i j ≠ 0 → lev i = lev j`)
and `B` moves it by at most one, then a nonzero coefficient of `λ^k` in
`(A + λ B)^m` at the entry `(i, j)` forces `lev j ≤ lev i + k`. -/
theorem coefMat_level_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ)
    (hA : ∀ i j, A i j ≠ 0 → lev i = lev j)
    (hB : ∀ i j, B i j ≠ 0 → lev i ≤ lev j + 1 ∧ lev j ≤ lev i + 1) :
    ∀ (m k : ℕ) (i j : Fin n), coefMat A B m k i j ≠ 0 → lev j ≤ lev i + k := by
  intro m
  induction m with
  | zero =>
      intro k i j h
      rcases k with _ | k
      · simp only [coefMat] at h
        have hij : i = j := by
          by_contra hne
          simp [hne] at h
        subst hij
        simp
      · simp [coefMat] at h
  | succ m ih =>
      intro k i j h
      rcases k with _ | k
      · -- k = 0: only `A` steps
        rw [coefMat] at h
        rw [Matrix.mul_apply] at h
        obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        have hij : coefMat A B m 0 i l ≠ 0 := left_ne_zero_of_mul hl
        have hlj : A l j ≠ 0 := right_ne_zero_of_mul hl
        have h1 : lev l ≤ lev i + 0 := ih 0 i l hij
        have h2 : lev l = lev j := hA l j hlj
        omega
      · -- k+1: `A` or `B` at the last step
        have hrec : ((coefMat A B m (k + 1) * A) i j) + ((coefMat A B m k * B) i j) ≠ 0 := by
          simpa [coefMat, Matrix.add_apply] using h
        rcases eq_or_ne ((coefMat A B m (k + 1) * A) i j) 0 with hzero | hnz
        · -- the `B` term
          have hBterm : ((coefMat A B m k * B) i j) ≠ 0 := by
            intro hz
            exact hrec (by rw [hzero, hz, add_zero])
          rw [Matrix.mul_apply] at hBterm
          obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hBterm
          have hil : coefMat A B m k i l ≠ 0 := left_ne_zero_of_mul hl
          have hlj : B l j ≠ 0 := right_ne_zero_of_mul hl
          have h1 : lev l ≤ lev i + k := ih k i l hil
          have h2 : lev j ≤ lev l + 1 := (hB l j hlj).2
          omega
        · -- the `A` term
          rw [Matrix.mul_apply] at hnz
          obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          have hil : coefMat A B m (k + 1) i l ≠ 0 := left_ne_zero_of_mul hl
          have hlj : A l j ≠ 0 := right_ne_zero_of_mul hl
          have h1 : lev l ≤ lev i + (k + 1) := ih (k + 1) i l hil
          have h2 : lev l = lev j := hA l j hlj
          omega

end YangMills
