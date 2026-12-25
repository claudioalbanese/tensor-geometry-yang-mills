import Mathlib

/-!
# YangMills.DressingSeries

The dressing equation `e^{-D(λ)} H(λ) e^{D(λ)} |0⟩ = E(λ) |0⟩` with
`H(λ) = H₀ + λ H₁` and `D(λ) = ∑_{n ≥ 1} λⁿ Dₙ`, expanded in powers of `λ`:
the coefficient of `λ^{n+1}` is linear in `D_{n+1}` plus a remainder `R_n`
depending on `D₁,…,Dₙ` only, and the equation at order `n+1` gives
`D_{n+1}|0⟩ = -(H₀ - E₀)⁻¹_Q Q R_n|0⟩` and `E_{n+1}`.

## Main results

* `YangMills.expSer_coeff_zero` : `[λ⁰] exp D = 1`
* `YangMills.expSer_coeff_eq_of_coeff_eq` : with zero constant term, `[λⁿ] exp D`
  depends only on `D₁,…,Dₙ`
* `YangMills.conjSer_coeff_zero` : `[λ⁰] (e^{-D} X e^{D}) = X₀`
* `YangMills.conjSer_coeff_succ` : the order-`n+1` expansion of the conjugate
* `YangMills.resTerm_congr` : the remainder depends only on `D₁,…,Dₙ`
* `YangMills.recursion`, `YangMills.recursion'` : the order-`n+1` dressing recursion
* `YangMills.recursion_E`, `YangMills.recursion_D` : solving for `E_{n+1}` and `D_{n+1}|0⟩`
-/

namespace YangMills

open scoped PowerSeries

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `λ ↦ H₀ + λ H₁`. -/
def hamSer (A B : Module.End K V) : PowerSeries (Module.End K V) :=
  PowerSeries.mk (fun n => if n = 0 then A else if n = 1 then B else 0)

/-- `exp` of a series, coefficientwise: `[λⁿ] exp D = ∑_{k ≤ n} (k!)⁻¹ [λⁿ] Dᵏ`. -/
noncomputable def expSer (D : PowerSeries (Module.End K V)) : PowerSeries (Module.End K V) :=
  PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n + 1),
    ((Nat.factorial k : K)⁻¹) • ((D ^ k).coeff n))

/-- the conjugation `e^{-D} X e^{D}`. -/
noncomputable def conjSer (D X : PowerSeries (Module.End K V)) : PowerSeries (Module.End K V) :=
  expSer (-D) * X * expSer D

theorem expSer_coeff_zero (D : PowerSeries (Module.End K V)) :
    (expSer D).coeff 0 = 1 := by
  simp [expSer]

/-! ### Auxiliary facts on powers of a series with vanishing constant term -/

/-- a series with zero constant term has `Dᵏ` of order at least `k`. -/
private theorem coeff_pow_eq_zero_of_lt (D : PowerSeries (Module.End K V))
    (hD : D.coeff 0 = 0) : ∀ k i, i < k → (D ^ k).coeff i = 0 := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    intro i hi
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.2 with h2 | h2
    · rw [h2, hD, mul_zero]
    · have hlt : p.1 < k := by omega
      rw [ih p.1 hlt, zero_mul]

/-- if two series agree up to order `n`, so do their `k`-th powers (up to order `n`). -/
private theorem coeff_pow_congr {D D' : PowerSeries (Module.End K V)} {n : ℕ}
    (h : ∀ i ≤ n, D.coeff i = D'.coeff i) (k : ℕ) :
    ∀ i ≤ n, (D ^ k).coeff i = (D' ^ k).coeff i := by
  induction k with
  | zero =>
    intro i _
    simp
  | succ k ih =>
    intro i hi
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [ih p.1 (by omega), h p.2 (by omega)]

/-- if two series with zero constant term agree up to order `n`, then for `m ≥ 2`
their `m`-th powers agree in the coefficient of `λ^{n+1}`. -/
private theorem coeff_pow_succ_congr {D D' : PowerSeries (Module.End K V)}
    (hD : D.coeff 0 = 0) (hD' : D'.coeff 0 = 0) {n : ℕ}
    (h : ∀ i ≤ n, D.coeff i = D'.coeff i) :
    ∀ m, 2 ≤ m → (D ^ m).coeff (n + 1) = (D' ^ m).coeff (n + 1) := by
  intro m hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hm' : 1 ≤ m' := by omega
  rw [pow_succ', pow_succ', PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · rw [h1, hD, hD', zero_mul, zero_mul]
  · rcases Nat.eq_zero_or_pos p.2 with h2 | h2
    · rw [h2, coeff_pow_eq_zero_of_lt D hD m' 0 hm',
        coeff_pow_eq_zero_of_lt D' hD' m' 0 hm', mul_zero, mul_zero]
    · have h1n : p.1 ≤ n := by omega
      have h2n : p.2 ≤ n := by omega
      rw [h p.1 h1n, coeff_pow_congr h m' p.2 h2n]

theorem expSer_coeff_eq_of_coeff_eq {D D' : PowerSeries (Module.End K V)}
    (hD : D.coeff 0 = 0) (hD' : D'.coeff 0 = 0) (n : ℕ)
    (h : ∀ i ≤ n, D.coeff i = D'.coeff i) :
    (expSer D).coeff n = (expSer D').coeff n := by
  have _ := hD
  have _ := hD'
  rw [expSer, expSer, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [coeff_pow_congr h k n le_rfl]

theorem conjSer_coeff_zero (D X : PowerSeries (Module.End K V)) :
    (conjSer D X).coeff 0 = X.coeff 0 := by
  simp [conjSer, PowerSeries.coeff_mul, expSer_coeff_zero]

/-! ### Tail of the exponential series -/

/-- the part of `[λ^{n+1}] exp D` that is independent of `D_{n+1}`. -/
private noncomputable def expTail (D : PowerSeries (Module.End K V)) (n : ℕ) :
    Module.End K V :=
  (expSer D).coeff (n + 1) - D.coeff (n + 1)

/-- explicit description of `expTail D n` as a sum over the powers `Dᵏ`, `k ≥ 2`. -/
private theorem expTail_eq_sum (D : PowerSeries (Module.End K V)) (n : ℕ) :
    expTail D n =
      ∑ k ∈ Finset.range n,
        ((Nat.factorial (k + 2) : K)⁻¹) • ((D ^ (k + 2)).coeff (n + 1)) := by
  have hf0 : ((Nat.factorial 0 : K)⁻¹) • ((D ^ 0).coeff (n + 1)) = 0 := by
    simp [PowerSeries.coeff_one]
  have hf1 : ((Nat.factorial 1 : K)⁻¹) • ((D ^ 1).coeff (n + 1)) = D.coeff (n + 1) := by
    simp
  rw [expTail, expSer, PowerSeries.coeff_mk]
  rw [Finset.sum_range_succ'
    (f := fun k => ((Nat.factorial k : K)⁻¹) • ((D ^ k).coeff (n + 1)))]
  rw [Finset.sum_range_succ'
    (f := fun k => ((Nat.factorial (k + 1) : K)⁻¹) • ((D ^ (k + 1)).coeff (n + 1)))]
  rw [hf0, hf1, add_zero, add_sub_cancel_right]

/-- `expTail D n` depends only on `D₁,…,Dₙ`. -/
private theorem expTail_congr {D D' : PowerSeries (Module.End K V)}
    (hD : D.coeff 0 = 0) (hD' : D'.coeff 0 = 0) (n : ℕ)
    (h : ∀ i ≤ n, D.coeff i = D'.coeff i) :
    expTail D n = expTail D' n := by
  rw [expTail_eq_sum, expTail_eq_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [coeff_pow_succ_congr hD hD' h (k + 2) (by omega)]

/-! ### Comparison lemmas for products -/

private theorem coeff_mul_congr_left {a a' b : PowerSeries (Module.End K V)} {n : ℕ}
    (h : ∀ i ≤ n, a.coeff i = a'.coeff i) :
    ∀ i ≤ n, (a * b).coeff i = (a' * b).coeff i := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h p.1 (by omega)]

private theorem coeff_mul_congr_right {a b b' : PowerSeries (Module.End K V)} {n : ℕ}
    (h : ∀ i ≤ n, b.coeff i = b'.coeff i) :
    ∀ i ≤ n, (a * b).coeff i = (a * b').coeff i := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h p.2 (by omega)]

private theorem coeff_mul_sub_left (a a' b : PowerSeries (Module.End K V)) (n : ℕ)
    (h : ∀ i ≤ n, a.coeff i = a'.coeff i) :
    (a * b).coeff (n + 1) - (a' * b).coeff (n + 1)
      = (a.coeff (n + 1) - a'.coeff (n + 1)) * b.coeff 0 := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  have hmem : (n + 1, 0) ∈ Finset.HasAntidiagonal.antidiagonal (n + 1) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    simp
  refine (Finset.sum_eq_single_of_mem (n + 1, 0) hmem ?_).trans ?_
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hle : p.1 ≤ n := by
      by_contra hc
      have hc' : n < p.1 := Nat.lt_of_not_le hc
      exact hne (Prod.ext (by omega) (by omega))
    rw [h p.1 hle, sub_self, zero_mul]
  · rfl

private theorem coeff_mul_sub_right (a b b' : PowerSeries (Module.End K V)) (n : ℕ)
    (h : ∀ i ≤ n, b.coeff i = b'.coeff i) :
    (a * b).coeff (n + 1) - (a * b').coeff (n + 1)
      = a.coeff 0 * (b.coeff (n + 1) - b'.coeff (n + 1)) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have hmem : (0, n + 1) ∈ Finset.HasAntidiagonal.antidiagonal (n + 1) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    simp
  refine (Finset.sum_eq_single_of_mem (0, n + 1) hmem ?_).trans ?_
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hle : p.2 ≤ n := by
      by_contra hc
      have hc' : n < p.2 := Nat.lt_of_not_le hc
      exact hne (Prod.ext (by omega) (by omega))
    rw [h p.2 hle, sub_self, mul_zero]
  · rfl

/-! ### The remainder term -/

/-- the remainder in the order-`n+1` expansion of the conjugated Hamiltonian. -/
noncomputable def resTerm (A B : Module.End K V) (D : PowerSeries (Module.End K V)) (n : ℕ) :
    Module.End K V :=
  (conjSer D (hamSer A B)).coeff (n + 1) - (A * D.coeff (n + 1) - D.coeff (n + 1) * A)

theorem conjSer_coeff_succ (A B : Module.End K V) (D : PowerSeries (Module.End K V)) (n : ℕ) :
    (conjSer D (hamSer A B)).coeff (n + 1)
      = A * D.coeff (n + 1) - D.coeff (n + 1) * A + resTerm A B D n := by
  rw [resTerm]
  abel

theorem resTerm_congr {A B : Module.End K V} {D D' : PowerSeries (Module.End K V)}
    (hD : D.coeff 0 = 0) (hD' : D'.coeff 0 = 0) (n : ℕ)
    (h : ∀ i ≤ n, D.coeff i = D'.coeff i) :
    resTerm A B D n = resTerm A B D' n := by
  let X : PowerSeries (Module.End K V) := hamSer A B
  let a : PowerSeries (Module.End K V) := expSer (-D)
  let a' : PowerSeries (Module.End K V) := expSer (-D')
  let b : PowerSeries (Module.End K V) := expSer D
  let b' : PowerSeries (Module.End K V) := expSer D'
  have hnegcoeff : ∀ i, (-D).coeff i = -(D.coeff i) :=
    fun i => map_neg (PowerSeries.coeff i) D
  have hnegcoeff' : ∀ i, (-D').coeff i = -(D'.coeff i) :=
    fun i => map_neg (PowerSeries.coeff i) D'
  have hneg : ∀ i ≤ n, (-D).coeff i = (-D').coeff i := by
    intro i hi
    rw [hnegcoeff, hnegcoeff', h i hi]
  have hneg0 : (-D).coeff 0 = 0 := by rw [hnegcoeff, hD, neg_zero]
  have hneg0' : (-D').coeff 0 = 0 := by rw [hnegcoeff', hD', neg_zero]
  have ha : ∀ i ≤ n, a.coeff i = a'.coeff i :=
    fun i hi => expSer_coeff_eq_of_coeff_eq hneg0 hneg0' i
      (fun j hj => hneg j (le_trans hj hi))
  have hb : ∀ i ≤ n, b.coeff i = b'.coeff i :=
    fun i hi => expSer_coeff_eq_of_coeff_eq hD hD' i
      (fun j hj => h j (le_trans hj hi))
  have hta : expTail (-D) n = expTail (-D') n := expTail_congr hneg0 hneg0' n hneg
  have htb : expTail D n = expTail D' n := expTail_congr hD hD' n h
  let Y : PowerSeries (Module.End K V) := a * X
  let Y' : PowerSeries (Module.End K V) := a' * X
  have hY : ∀ i ≤ n, Y.coeff i = Y'.coeff i := coeff_mul_congr_left ha
  have hA0 : X.coeff 0 = A := by
    show (hamSer A B).coeff 0 = A
    rw [hamSer, PowerSeries.coeff_mk]
    simp
  have hb0 : b.coeff 0 = 1 := expSer_coeff_zero D
  have hY0 : Y.coeff 0 = A := by
    change (a * X).coeff 0 = A
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      show a.coeff 0 = 1 from expSer_coeff_zero (-D), hA0, one_mul]
  have hY'0 : Y'.coeff 0 = A := by
    change (a' * X).coeff 0 = A
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      show a'.coeff 0 = 1 from expSer_coeff_zero (-D'), hA0, one_mul]
  have hY1 : Y.coeff (n + 1) - Y'.coeff (n + 1)
      = (a.coeff (n + 1) - a'.coeff (n + 1)) * A := by
    have h := coeff_mul_sub_left a a' X n ha
    rwa [hA0] at h
  have hYb : (Y * b).coeff (n + 1) - (Y' * b).coeff (n + 1)
      = (Y.coeff (n + 1) - Y'.coeff (n + 1)) * b.coeff 0 :=
    coeff_mul_sub_left Y Y' b n hY
  have hYb' : (Y' * b).coeff (n + 1) - (Y' * b').coeff (n + 1)
      = Y'.coeff 0 * (b.coeff (n + 1) - b'.coeff (n + 1)) :=
    coeff_mul_sub_right Y' b b' n hb
  have hconj : (Y * b).coeff (n + 1) - (Y' * b').coeff (n + 1)
      = (a.coeff (n + 1) - a'.coeff (n + 1)) * A
        + A * (b.coeff (n + 1) - b'.coeff (n + 1)) := by
    calc (Y * b).coeff (n + 1) - (Y' * b').coeff (n + 1)
        = ((Y * b).coeff (n + 1) - (Y' * b).coeff (n + 1))
            + ((Y' * b).coeff (n + 1) - (Y' * b').coeff (n + 1)) := by abel
      _ = (Y.coeff (n + 1) - Y'.coeff (n + 1)) * b.coeff 0
            + Y'.coeff 0 * (b.coeff (n + 1) - b'.coeff (n + 1)) := by rw [hYb, hYb']
      _ = (a.coeff (n + 1) - a'.coeff (n + 1)) * A
            + A * (b.coeff (n + 1) - b'.coeff (n + 1)) := by
          rw [hY1, hY'0, hb0, mul_one]
  have hta' : a.coeff (n + 1) + D.coeff (n + 1)
      = a'.coeff (n + 1) + D'.coeff (n + 1) := by
    have h := hta
    simp only [expTail] at h
    rw [hnegcoeff, hnegcoeff', sub_neg_eq_add, sub_neg_eq_add] at h
    exact h
  have htb' : b.coeff (n + 1) - D.coeff (n + 1)
      = b'.coeff (n + 1) - D'.coeff (n + 1) := htb
  have ha_delta : a.coeff (n + 1) - a'.coeff (n + 1)
      = -(D.coeff (n + 1) - D'.coeff (n + 1)) := by
    have h' : a.coeff (n + 1) + D.coeff (n + 1)
        = D'.coeff (n + 1) + a'.coeff (n + 1) := by
      rw [hta', add_comm (a'.coeff (n + 1)) (D'.coeff (n + 1))]
    rw [show a.coeff (n + 1) - a'.coeff (n + 1)
        = D'.coeff (n + 1) - D.coeff (n + 1) from
      (sub_eq_sub_iff_add_eq_add).mpr h', neg_sub]
  have hb_delta : b.coeff (n + 1) - b'.coeff (n + 1)
      = D.coeff (n + 1) - D'.coeff (n + 1) := by
    have h : b.coeff (n + 1) + D'.coeff (n + 1)
        = b'.coeff (n + 1) + D.coeff (n + 1) :=
      (sub_eq_sub_iff_add_eq_add).mp htb'
    rw [sub_eq_sub_iff_add_eq_add, add_comm (D.coeff (n + 1)) (b'.coeff (n + 1))]
    exact h
  have hkey : (Y * b).coeff (n + 1) - (Y' * b').coeff (n + 1)
      = A * (D.coeff (n + 1) - D'.coeff (n + 1))
        - (D.coeff (n + 1) - D'.coeff (n + 1)) * A := by
    rw [hconj, ha_delta, hb_delta, neg_mul]
    abel
  have hsub : (A * D.coeff (n + 1) - D.coeff (n + 1) * A)
      - (A * D'.coeff (n + 1) - D'.coeff (n + 1) * A)
      = A * (D.coeff (n + 1) - D'.coeff (n + 1))
        - (D.coeff (n + 1) - D'.coeff (n + 1)) * A := by
    rw [mul_sub, sub_mul]
    abel
  unfold resTerm conjSer
  change (Y * b).coeff (n + 1) - (A * D.coeff (n + 1) - D.coeff (n + 1) * A)
      = (Y' * b').coeff (n + 1) - (A * D'.coeff (n + 1) - D'.coeff (n + 1) * A)
  rw [← sub_eq_zero]
  have hdiff :
      ((Y * b).coeff (n + 1) - (A * D.coeff (n + 1) - D.coeff (n + 1) * A))
        - ((Y' * b').coeff (n + 1) - (A * D'.coeff (n + 1) - D'.coeff (n + 1) * A))
      = ((Y * b).coeff (n + 1) - (Y' * b').coeff (n + 1))
        - ((A * D.coeff (n + 1) - D.coeff (n + 1) * A)
          - (A * D'.coeff (n + 1) - D'.coeff (n + 1) * A)) := by abel
  rw [hdiff, hkey, hsub, sub_self]

/-! ### The dressing equation and its recursive form -/

/-- the dressing equation, coefficientwise: `[λⁿ] (e^{-D} H e^{D}) |0⟩ = E_n |0⟩`. -/
def DressingEq (A B : Module.End K V) (D : PowerSeries (Module.End K V)) (E : PowerSeries K)
    (v0 : V) : Prop :=
  ∀ n, (conjSer D (hamSer A B)).coeff n v0 = E.coeff n • v0

theorem recursion (A B : Module.End K V) (D : PowerSeries (Module.End K V)) (E : PowerSeries K)
    (v0 : V) (E0 : K) (hA : A v0 = E0 • v0) (hD : DressingEq A B D E v0) (n : ℕ) :
    (A * D.coeff (n + 1)) v0 - (D.coeff (n + 1) * A) v0 + resTerm A B D n v0
      = E.coeff (n + 1) • v0 := by
  have _ := hA
  have h := hD (n + 1)
  rw [conjSer_coeff_succ] at h
  simpa only [LinearMap.add_apply, LinearMap.sub_apply] using h

theorem recursion' (A B : Module.End K V) (D : PowerSeries (Module.End K V)) (E : PowerSeries K)
    (v0 : V) (E0 : K) (hA : A v0 = E0 • v0) (hD : DressingEq A B D E v0) (n : ℕ) :
    (A - E0 • (1 : Module.End K V)) (D.coeff (n + 1) v0)
      = E.coeff (n + 1) • v0 - resTerm A B D n v0 := by
  have h1 : (A * D.coeff (n + 1)) v0 = A (D.coeff (n + 1) v0) :=
    Module.End.mul_apply A (D.coeff (n + 1)) v0
  have h2 : (D.coeff (n + 1) * A) v0 = E0 • (D.coeff (n + 1) v0) := by
    rw [Module.End.mul_apply, hA, map_smul]
  have h := recursion A B D E v0 E0 hA hD n
  rw [h1, h2] at h
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, eq_sub_iff_add_eq]
  exact h

/-! ### Solving for `E_{n+1}` and `D_{n+1}|0⟩` -/

/-- **solving for `E_{n+1}`**: with a left eigenfunctional `lam` at `E₀`,
`E_{n+1} = lam (R_n |0⟩) / lam |0⟩`. -/
theorem recursion_E (A B : Module.End K V) (D : PowerSeries (Module.End K V)) (E : PowerSeries K)
    (v0 : V) (E0 : K) (hA : A v0 = E0 • v0) (hD : DressingEq A B D E v0) (n : ℕ)
    (lam : Module.Dual K V) (hlam : ∀ w, lam (A w) = E0 * lam w) (hne : lam v0 ≠ 0) :
    E.coeff (n + 1) = lam (resTerm A B D n v0) / lam v0 := by
  have h1 : lam ((A * D.coeff (n + 1)) v0) = E0 * lam (D.coeff (n + 1) v0) := by
    rw [Module.End.mul_apply, hlam]
  have h2 : lam ((D.coeff (n + 1) * A) v0) = E0 * lam (D.coeff (n + 1) v0) := by
    rw [Module.End.mul_apply, hA, map_smul, map_smul, smul_eq_mul]
  have h3 : lam (E.coeff (n + 1) • v0) = E.coeff (n + 1) * lam v0 := by
    rw [map_smul, smul_eq_mul]
  have h := congrArg lam (recursion A B D E v0 E0 hA hD n)
  simp only [map_add, map_sub, h1, h2, h3] at h
  rw [sub_self, zero_add] at h
  rw [eq_div_iff hne]
  exact h.symm

/-- **solving for `D_{n+1}|0⟩`**: if the projection `Q` commutes with `H₀ - E₀` and `G` is
a left inverse of `H₀ - E₀` on the range of `Q`, then
`Q (D_{n+1}|0⟩) = - G (Q (R_n |0⟩))`. -/
theorem recursion_D (A B : Module.End K V) (D : PowerSeries (Module.End K V)) (E : PowerSeries K)
    (v0 : V) (E0 : K) (hA : A v0 = E0 • v0) (hD : DressingEq A B D E v0) (n : ℕ)
    (Q : Module.End K V) (hQidem : Q * Q = Q) (hQv0 : Q v0 = 0)
    (hQcomm : ∀ w, Q ((A - E0 • (1 : Module.End K V)) w)
      = (A - E0 • (1 : Module.End K V)) (Q w))
    (G : Module.End K V)
    (hG : ∀ w, Q w = w → G ((A - E0 • (1 : Module.End K V)) w) = w) :
    Q (D.coeff (n + 1) v0) = - G (Q (resTerm A B D n v0)) := by
  have hrec := recursion' A B D E v0 E0 hA hD n
  have h1 : Q ((A - E0 • (1 : Module.End K V)) (D.coeff (n + 1) v0))
      = - Q (resTerm A B D n v0) := by
    rw [hrec]
    simp only [map_sub, map_smul, hQv0, smul_zero, zero_sub]
  rw [hQcomm] at h1
  have hidem : ∀ w : V, Q (Q w) = Q w := by
    intro w
    rw [← Module.End.mul_apply, hQidem]
  have h2 := hG (Q (D.coeff (n + 1) v0)) (hidem _)
  rw [← h2, h1, map_neg]

end YangMills
