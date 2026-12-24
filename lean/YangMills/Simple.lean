import Mathlib

/-!
# YangMills.Simple

The statements for a general compact simple group of §“Removing the `j` cut”
(`sec:gauge-grade`) and of the main theorem of
`tensor-geometry-yang-mills.tex`:

* `step_le` -- the step lemma in its general form: if the level is a linear
  functional `w` that is non-negative on every simple root, and
  `λ' = λ + μ − Σ nᵢ αᵢ` with `nᵢ ≥ 0`, then `d(λ') ≤ d(λ) + d(μ)`;
* `c2G2` -- the quadratic Casimir of `G₂` in the normalisation `(θ,θ) = 2`,
  `C₂(p,q) = p² + pq + q²/3 + 3p + 5q/3`;
* `g2_casimir` -- `C₂(14) = 4` (the adjoint, `= h∨`) and `C₂(7) = 2`;
* `g2_floor_one` … `g2_floor_four` -- the floors `2, 14/3, 8, 12` of `C₂` at
  `|λ| = 1,2,3,4`.
-/

namespace YangMills

/-! ### The step lemma in general form -/

/--
Let `w i ≥ 0` be the level of the simple root `αᵢ`, and let
`λ' = λ + μ − Σᵢ nᵢ αᵢ` with `nᵢ ≥ 0` (coordinates `a`, `b`, `n` in the basis
of simple roots).  Then `d(λ') ≤ d(λ) + d(μ)`.
-/
theorem step_le {r : ℕ} (w : Fin r → ℚ) (hw : ∀ i, 0 ≤ w i)
    (a b n : Fin r → ℕ) :
    (∑ i, w i * ((a i : ℚ) + (b i : ℚ) - (n i : ℚ)))
      ≤ (∑ i, w i * (a i : ℚ)) + (∑ i, w i * (b i : ℚ)) := by
  have hsplit : ∑ i, w i * ((a i : ℚ) + (b i : ℚ) - (n i : ℚ))
      = (∑ i, w i * (a i : ℚ)) + (∑ i, w i * (b i : ℚ)) - ∑ i, w i * (n i : ℚ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnonneg : 0 ≤ ∑ i, w i * (n i : ℚ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)
  rw [hsplit]
  linarith

/-- **The cut is finite.**  The level is `d(p) = ∑ sᵢ pᵢ` with `sᵢ > 0`
rational (`eq. gen-level` of the note); there are finitely many weights `p`
with `d(p) ≤ M` — the irreps of a link in the cut `{d ≤ L d(μ)}`.  The bound
used is `pᵢ ≤ ⌊M / sᵢ⌋`. -/
theorem finite_level_set {r : ℕ} (s : Fin r → ℚ) (hs : ∀ i, 0 < s i) (M : ℚ) :
    {p : Fin r → ℕ | ∑ i, s i * (p i : ℚ) ≤ M}.Finite := by
  have hsub : {p : Fin r → ℕ | ∑ i, s i * (p i : ℚ) ≤ M}
      ⊆ Set.pi Set.univ (fun i => Set.Iic ⌊M / s i⌋₊) := by
    intro p hp i _
    have h1 : s i * (p i : ℚ) ≤ ∑ j, s j * (p j : ℚ) :=
      Finset.single_le_sum (f := fun j => s j * (p j : ℚ))
        (fun j _ => mul_nonneg (le_of_lt (hs j)) (Nat.cast_nonneg _)) (Finset.mem_univ i)
    have h2 : s i * (p i : ℚ) ≤ M := le_trans h1 hp
    have h3 : (p i : ℚ) ≤ M / s i := by
      rw [le_div_iff₀ (hs i)]
      linarith
    exact Nat.le_floor h3
  refine (Set.Finite.pi (fun i => ?_)).subset hsub
  exact Set.finite_Iic ⌊M / s i⌋₊

/-- **The count of the cut.**  The number of weights of level `≤ M` is at
most `∏ᵢ (⌊M / sᵢ⌋ + 1)`; in particular the cut `{d ≤ L d(μ)}` of a link is
finite, with this crude bound (the note prints the sharper
`binom(⌊L d(μ)/s_min⌋ + r, r)`). -/
theorem card_level_set_le {r : ℕ} (s : Fin r → ℚ) (hs : ∀ i, 0 < s i) (M : ℚ) :
    Nat.card {p : Fin r → ℕ | ∑ i, s i * (p i : ℚ) ≤ M}
      ≤ ∏ i, (⌊M / s i⌋₊ + 1) := by
  rw [Nat.card_coe_set_eq]
  set T : Finset (Fin r → ℕ) :=
    Fintype.piFinset (fun i : Fin r => Finset.range (⌊M / s i⌋₊ + 1)) with hT
  have hsub : {p : Fin r → ℕ | ∑ i, s i * (p i : ℚ) ≤ M} ⊆ (T : Set (Fin r → ℕ)) := by
    intro p hp
    rw [Finset.mem_coe, hT, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have h1 : s i * (p i : ℚ) ≤ ∑ j, s j * (p j : ℚ) :=
      Finset.single_le_sum (f := fun j => s j * (p j : ℚ))
        (fun j _ => mul_nonneg (le_of_lt (hs j)) (Nat.cast_nonneg _)) (Finset.mem_univ i)
    have h2 : s i * (p i : ℚ) ≤ M := le_trans h1 hp
    have h3 : (p i : ℚ) ≤ M / s i := by
      rw [le_div_iff₀ (hs i)]
      linarith
    have h4 : p i ≤ ⌊M / s i⌋₊ := Nat.le_floor h3
    omega
  calc {p : Fin r → ℕ | ∑ i, s i * (p i : ℚ) ≤ M}.ncard
      ≤ (T : Set (Fin r → ℕ)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet T)
    _ = T.card := Set.ncard_coe_finset T
    _ = ∏ i, (⌊M / s i⌋₊ + 1) := by
        rw [hT, Fintype.card_piFinset]
        simp

/-! ### `G₂`: the Casimir and its floor -/

/-- The quadratic Casimir of `G₂` in the normalisation `(θ,θ) = 2`, in the
Dynkin labels `(p,q)`: `C₂ = p² + pq + q²/3 + 3p + 5q/3`. -/
def c2G2 (p q : ℕ) : ℚ :=
  (p : ℚ) ^ 2 + (p : ℚ) * (q : ℚ) + (q : ℚ) ^ 2 / 3 + 3 * (p : ℚ) + 5 * (q : ℚ) / 3

/-- `C₂(14) = 4 = h∨` (the adjoint) and `C₂(7) = 2`. -/
theorem g2_casimir : c2G2 1 0 = 4 ∧ c2G2 0 1 = 2 := by
  constructor <;> norm_num [c2G2]

/-- The floor of `C₂` at `|λ| = 1` for `G₂`: `2`, at the `7`. -/
theorem g2_floor_one :
    (∀ p q : ℕ, p + q = 1 → (2 : ℚ) ≤ c2G2 p q) ∧ c2G2 0 1 = 2 := by
  constructor
  · intro p q h
    have hp : p ≤ 1 := by omega
    have hq : q ≤ 1 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals (norm_num at h)
    all_goals norm_num [c2G2]
  · norm_num [c2G2]

/-- The floor of `C₂` at `|λ| = 2` for `G₂`: `14/3`. -/
theorem g2_floor_two :
    (∀ p q : ℕ, p + q = 2 → (14 / 3 : ℚ) ≤ c2G2 p q) ∧ c2G2 0 2 = 14 / 3 := by
  constructor
  · intro p q h
    have hp : p ≤ 2 := by omega
    have hq : q ≤ 2 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals (norm_num at h)
    all_goals norm_num [c2G2]
  · norm_num [c2G2]

/-- The floor of `C₂` at `|λ| = 3` for `G₂`: `8`. -/
theorem g2_floor_three :
    (∀ p q : ℕ, p + q = 3 → (8 : ℚ) ≤ c2G2 p q) ∧ c2G2 0 3 = 8 := by
  constructor
  · intro p q h
    have hp : p ≤ 3 := by omega
    have hq : q ≤ 3 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals (norm_num at h)
    all_goals norm_num [c2G2]
  · norm_num [c2G2]

/-- The floor of `C₂` at `|λ| = 4` for `G₂`: `12`. -/
theorem g2_floor_four :
    (∀ p q : ℕ, p + q = 4 → (12 : ℚ) ≤ c2G2 p q) ∧ c2G2 0 4 = 12 := by
  constructor
  · intro p q h
    have hp : p ≤ 4 := by omega
    have hq : q ≤ 4 := by omega
    interval_cases p
    all_goals interval_cases q
    all_goals (norm_num at h)
    all_goals norm_num [c2G2]
  · norm_num [c2G2]

end YangMills
