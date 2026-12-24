import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp
import YangMills.CGGen
import YangMills.CGStr
import YangMills.CGKer
import YangMills.WeightSpace
import YangMills.WeightProj

/-!
# YangMills.CGComplete

Completeness of the Clebsch–Gordan decomposition: the summands
`range (cgMapGen j k r)`, `r ≤ min j k`, are independent and fill the graded
piece `tensorPiece j k`, so that `V_j ⊗ V_k = ⊕_r V_{j+k-2r}`.
-/

namespace YangMills

open Finset
open scoped TensorProduct

variable {K : Type*} [Field K]

private abbrev VSq (K : Type*) [Field K] : Type _ :=
  TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)

/-! ### Local helpers for the weight projections -/

private lemma tensorH_tensorMonomialBasis_coe (j k : ℕ) (p : Fin (j + 1) × Fin (k + 1)) :
    tensorH (K := K) ((tensorMonomialBasis K j k p : tensorPiece K j k) : VSq K)
      = ((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K)) •
        ((tensorMonomialBasis K j k p : tensorPiece K j k) : VSq K) := by
  simp only [tensorMonomialBasis_apply, tensorH_monoTensor]

private lemma coefficients_eigen (j k : ℕ) (z : tensorPiece K j k) (mu : K)
    (hz : tensorH (K := K) ((z : tensorPiece K j k) : VSq K)
      = mu • ((z : tensorPiece K j k) : VSq K)) :
    ∀ p : Fin (j + 1) × Fin (k + 1),
      (tensorMonomialBasis K j k).repr z p *
        (((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K)) - mu) = 0 := by
  intro p
  let B := tensorMonomialBasis K j k
  let c : Fin (j + 1) × Fin (k + 1) → K := fun q => B.repr z q
  let w : Fin (j + 1) × Fin (k + 1) → K :=
    fun q => ((2 * ((q.1 : ℕ) + (q.2 : ℕ)) : K) - ((j + k : ℕ) : K))
  have hsum : (z : VSq K) = ∑ q, c q • ((B q : tensorPiece K j k) : VSq K) := by
    have h := congrArg (Submodule.subtype (tensorPiece K j k)) (B.sum_repr z)
    simp only [map_sum, map_smul, Submodule.coe_subtype] at h
    exact h.symm
  have hH : ∑ q, (c q * w q) • ((B q : tensorPiece K j k) : VSq K) = mu • (z : VSq K) := by
    have h := congrArg (tensorH (K := K)) hsum
    rw [hz] at h
    rw [h, map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_smul, tensorH_tensorMonomialBasis_coe, ← smul_smul]
  have hmu : ∑ q, (mu * c q) • ((B q : tensorPiece K j k) : VSq K) = mu • (z : VSq K) := by
    rw [hsum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [smul_smul]
  have hzero : ∑ q, (c q * (w q - mu)) • ((B q : tensorPiece K j k) : VSq K) = 0 := by
    have h1 : ∑ q, (c q * w q) • ((B q : tensorPiece K j k) : VSq K)
        - ∑ q, (mu * c q) • ((B q : tensorPiece K j k) : VSq K) = 0 :=
      sub_eq_zero.mpr (hH.trans hmu.symm)
    rw [← Finset.sum_sub_distrib] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro q _
    have hsub : c q * (w q - mu) = c q * w q - mu * c q := by ring
    rw [hsub]
    exact sub_smul (c q * w q) (mu * c q) ((B q : tensorPiece K j k) : VSq K)
  have hzero' : ∑ q, (c q * (w q - mu)) • monoTensor K j k q.1 q.2 = 0 := by
    rw [← hzero]
    apply Finset.sum_congr rfl
    intro q _
    simp only [B, tensorMonomialBasis_apply]
  have hcoeff := (Fintype.linearIndependent_iff.mp
      (monoTensor_linearIndependent (K := K) j k))
      (fun q => c q * (w q - mu)) hzero' p
  simpa only [B, c, w] using hcoeff

private lemma weightProj_eq_sum_repr (j k m : ℕ) (z : tensorPiece K j k) :
    weightProj K j k m z =
      ∑ p : Fin (j + 1) × Fin (k + 1),
        (if (p.1 : ℕ) + (p.2 : ℕ) = m then
            (tensorMonomialBasis K j k).repr z p else 0) •
          tensorMonomialBasis K j k p := by
  conv_lhs => rw [← (tensorMonomialBasis K j k).sum_repr z]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul, weightProj_apply_basis]
  by_cases hc : (p.1 : ℕ) + (p.2 : ℕ) = m
  · simp [hc]
  · simp [hc]

/-- a `tensorH`-eigenvector of a different weight is killed by the projection. -/
theorem weightProj_eq_zero_of_eigen_of_ne [CharZero K] (j k m : ℕ) (z : tensorPiece K j k) {mu : K}
    (hz : tensorH (K := K) ((z : tensorPiece K j k) : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      = mu • ((z : tensorPiece K j k) : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)))
    (hne : mu ≠ (((2 * m : ℕ) : K) - ((j + k : ℕ) : K))) :
    weightProj K j k m z = 0 := by
  rw [weightProj_eq_sum_repr]
  have hcoeff := coefficients_eigen (K := K) j k z mu hz
  apply Finset.sum_eq_zero
  intro p _
  by_cases hc : (p.1 : ℕ) + (p.2 : ℕ) = m
  · have hw : ((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K))
        = (((2 * m : ℕ) : K) - ((j + k : ℕ) : K)) := by
      have hcK : ((p.1 : ℕ) : K) + ((p.2 : ℕ) : K) = (m : K) := by
        rw [← Nat.cast_add, hc]
      push_cast
      rw [hcK]
    have hwne : ((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K)) - mu ≠ 0 := by
      rw [hw]
      exact sub_ne_zero.mpr (Ne.symm hne)
    have hcp : (tensorMonomialBasis K j k).repr z p = 0 := by
      rcases mul_eq_zero.mp (hcoeff p) with h | h
      · exact h
      · exact absurd h hwne
    simp [hc, hcp]
  · simp [hc]

/-- the top-weight projection of the `r`-th summand kills the summands of smaller highest weight. -/
theorem weightProj_cgMapGen_of_lt [CharZero K] (j k r s : ℕ) (hr : r ≤ min j k) (hs : s ≤ min j k)
    (hlt : r < s) (p : spinSpace K (j + k - 2 * s)) :
    weightProj K j k (j + k - r) ⟨cgMapGen K j k s hs p, cgMapGen_mem_tensorPiece j k s hs p⟩ = 0 := by
  let mS := j + k - 2 * s
  let B := spinWeightBasis (K := K) mS
  let c : Fin (mS + 1) → K := fun i => B.repr p i
  have hp : p = ∑ i : Fin (mS + 1), c i • B i := (B.sum_repr p).symm
  have hv : cgMapGen K j k s hs p
      = ∑ i : Fin (mS + 1), c i • ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k s) := by
    rw [hp, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    congr 1
    have hBi : B i = ⟨spinWeight K mS i, spinWeight_mem mS i⟩ :=
      spinWeightBasis_apply (K := K) mS i
    rw [hBi]
    exact cgMapGen_spinWeight j k s hs i
  have hcg : (⟨cgMapGen K j k s hs p, cgMapGen_mem_tensorPiece j k s hs p⟩ : tensorPiece K j k)
      = ∑ i : Fin (mS + 1), c i •
          (⟨((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k s),
            tensorF_pow_mem_tensorPiece j k (topVec_mem_tensorPiece j k s hs) (i : ℕ)⟩ :
              tensorPiece K j k) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact hv
  rw [hcg, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  suffices hz : weightProj K j k (j + k - r)
      ⟨((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k s),
        tensorF_pow_mem_tensorPiece j k (topVec_mem_tensorPiece j k s hs) (i : ℕ)⟩ = 0 by
    rw [hz, smul_zero]
  apply weightProj_eq_zero_of_eigen_of_ne (j := j) (k := k) (m := j + k - r)
    (mu := ((j : K) + (k : K) - 2 * (s : K)) - 2 * (i : K))
  · simpa using tensorH_tensorF_pow_topVec (K := K) j k s (i : ℕ) hs
  · intro hEq
    have hrjk : r ≤ j + k := by
      have hr1 : r ≤ j := le_trans hr (min_le_left j k)
      omega
    have hc : (((2 * (j + k - r) : ℕ) : K) - ((j + k : ℕ) : K))
        = ((j : K) + (k : K) - 2 * (r : K)) := by
      have h1 : ((2 * (j + k - r) : ℕ) : K)
          = (2 : K) * ((j : K) + (k : K) - (r : K)) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hrjk, Nat.cast_add]
      rw [h1, Nat.cast_add]
      ring
    rw [hc] at hEq
    have h2 : (2 : K) * ((r : K) - (s : K) - (i : K)) = 0 := by
      linear_combination hEq
    have h3 : (r : K) - (s : K) - (i : K) = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (by norm_num : (2 : K) ≠ 0)
      · exact h
    have hcast : (r : K) = ((s + (i : ℕ) : ℕ) : K) := by
      push_cast
      linear_combination h3
    have hnat : r = s + (i : ℕ) := Nat.cast_injective hcast
    omega

/-! ### Disjointness from the sum of the higher summands -/

private noncomputable def aboveSum (K : Type*) [Field K] [CharZero K] (j k r : ℕ) :
    Submodule K (VSq K) :=
  ⨆ (s : {s : ℕ // s ≤ min j k ∧ r < s}), LinearMap.range (cgMapGen K j k s.1 s.2.1)

/-- the `r`-th summand meets the sum of the summands above it trivially. -/
theorem disjoint_range_cgMapGen_iSup [CharZero K] (j k r : ℕ) (hr : r ≤ min j k) :
    LinearMap.range (cgMapGen K j k r hr) ⊓
        ⨆ (s : {s : ℕ // s ≤ min j k ∧ r < s}), LinearMap.range (cgMapGen K j k s s.2.1)
      = ⊥ := by
  change LinearMap.range (cgMapGen K j k r hr) ⊓ aboveSum K j k r = ⊥
  have hAbove_le : aboveSum K j k r ≤ tensorPiece K j k := by
    rw [aboveSum]
    apply iSup_le
    intro s z hz
    obtain ⟨p, rfl⟩ := hz
    exact cgMapGen_mem_tensorPiece j k s.1 s.2.1 p
  have hR_le : LinearMap.range (cgMapGen K j k r hr) ≤ tensorPiece K j k := by
    intro z hz
    obtain ⟨p, rfl⟩ := hz
    exact cgMapGen_mem_tensorPiece j k r hr p
  have hkill : ∀ z ∈ aboveSum K j k r, ∀ hz : z ∈ tensorPiece K j k,
      weightProj K j k (j + k - r) ⟨z, hz⟩ = 0 := by
    intro z hz
    change z ∈ ⨆ (s : {s : ℕ // s ≤ min j k ∧ r < s}),
      LinearMap.range (cgMapGen K j k s.1 s.2.1) at hz
    have hm : z ∈ tensorPiece K j k ∧
        ∀ hz : z ∈ tensorPiece K j k, weightProj K j k (j + k - r) ⟨z, hz⟩ = 0 := by
      refine Submodule.iSup_induction
        (p := fun (s : {s : ℕ // s ≤ min j k ∧ r < s}) =>
          LinearMap.range (cgMapGen K j k s.1 s.2.1))
        (motive := fun z => z ∈ tensorPiece K j k ∧
          ∀ hz : z ∈ tensorPiece K j k, weightProj K j k (j + k - r) ⟨z, hz⟩ = 0)
        hz ?_ ?_ ?_
      · intro s x hx
        obtain ⟨p, rfl⟩ := hx
        refine ⟨cgMapGen_mem_tensorPiece j k s.1 s.2.1 p, ?_⟩
        intro hxP
        exact weightProj_cgMapGen_of_lt j k r s.1 hr s.2.1 s.2.2 p
      · refine ⟨Submodule.zero_mem _, ?_⟩
        intro hz0
        change weightProj K j k (j + k - r) (0 : tensorPiece K j k) = 0
        simp
      · intro x y ihx ihy
        obtain ⟨hxP, hxQ⟩ := ihx
        obtain ⟨hyP, hyQ⟩ := ihy
        refine ⟨Submodule.add_mem _ hxP hyP, ?_⟩
        intro hxyP
        have hsum : (⟨x, hxP⟩ + ⟨y, hyP⟩ : tensorPiece K j k) = ⟨x + y, hxyP⟩ := rfl
        rw [← hsum, map_add, hxQ hxP, hyQ hyP, add_zero]
    exact hm.2
  by_contra hne
  have hle : LinearMap.range (cgMapGen K j k r hr) ⊓ aboveSum K j k r ≤ tensorPiece K j k :=
    le_trans inf_le_left hR_le
  have hinv : ∀ z ∈ LinearMap.range (cgMapGen K j k r hr) ⊓ aboveSum K j k r,
      tensorE (K := K) z ∈ LinearMap.range (cgMapGen K j k r hr) ⊓ aboveSum K j k r := by
    intro z hz
    rw [Submodule.mem_inf] at hz
    obtain ⟨hzR, hzA⟩ := hz
    rw [Submodule.mem_inf]
    constructor
    · obtain ⟨p, rfl⟩ := hzR
      exact ⟨⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem (j + k - 2 * r) p.2⟩,
        cgMapGen_spinE j k r hr p⟩
    · change z ∈ ⨆ (s : {s : ℕ // s ≤ min j k ∧ r < s}),
        LinearMap.range (cgMapGen K j k s.1 s.2.1) at hzA
      refine Submodule.iSup_induction
        (p := fun (s : {s : ℕ // s ≤ min j k ∧ r < s}) =>
          LinearMap.range (cgMapGen K j k s.1 s.2.1))
        (motive := fun z => tensorE (K := K) z ∈ aboveSum K j k r) hzA ?_ ?_ ?_
      · intro s x hx
        obtain ⟨p, rfl⟩ := hx
        exact Submodule.mem_iSup_of_mem s
          ⟨⟨spinE (p : MvPolynomial (Fin 2) K),
              spinE_mem (j + k - 2 * s.1) p.2⟩,
            cgMapGen_spinE j k s.1 s.2.1 p⟩
      · simp
      · intro x y ihx ihy
        rw [map_add]
        exact Submodule.add_mem _ ihx ihy
  obtain ⟨z, hzU, hz0, hzE⟩ := exists_highest_weight_of_le j k
    (LinearMap.range (cgMapGen K j k r hr) ⊓ aboveSum K j k r) hle hinv hne
  rw [Submodule.mem_inf] at hzU
  obtain ⟨hzR, hzA⟩ := hzU
  obtain ⟨p, hp⟩ := hzR
  have hE : tensorE (K := K) (cgMapGen K j k r hr p) = 0 := by
    rw [hp]
    exact hzE
  obtain ⟨c, hc⟩ := ker_tensorE_range_cgMapGen j k r hr p hE
  have hcne : c ≠ 0 := by
    intro hc0
    apply hz0
    rw [← hp, hc, hc0, zero_smul]
  have htopAbove : topVec K j k r ∈ aboveSum K j k r := by
    have hzEq : z = c • topVec K j k r := by rw [← hp, hc]
    have hmem : c⁻¹ • z ∈ aboveSum K j k r := Submodule.smul_mem _ _ hzA
    have hval : c⁻¹ • z = topVec K j k r := by
      rw [hzEq, smul_smul, inv_mul_cancel₀ hcne, one_smul]
    rwa [hval] at hmem
  have hQ0 : weightProj K j k (j + k - r)
      ⟨topVec K j k r, topVec_mem_tensorPiece j k r hr⟩ = 0 :=
    hkill (topVec K j k r) htopAbove (topVec_mem_tensorPiece j k r hr)
  have hself := weightProj_topVec (K := K) j k r hr
  have hsub0 : (⟨topVec K j k r, topVec_mem_tensorPiece j k r hr⟩ : tensorPiece K j k) = 0 := by
    rw [← hself]
    exact hQ0
  have htop0 : topVec K j k r = 0 := by
    have h2 := congrArg Subtype.val hsub0
    simpa using h2
  exact topVec_ne_zero j k r hr htop0

/-! ### Dimensions and completeness -/

private noncomputable def fullSum (K : Type*) [Field K] [CharZero K] (j k : ℕ) :
    Submodule K (VSq K) :=
  ⨆ (r : {r : ℕ // r ≤ min j k}), LinearMap.range (cgMapGen K j k r.1 r.2)

private lemma aboveSum_le_tensorPiece [CharZero K] (j k r : ℕ) :
    aboveSum K j k r ≤ tensorPiece K j k := by
  rw [aboveSum]
  apply iSup_le
  intro s z hz
  obtain ⟨p, rfl⟩ := hz
  exact cgMapGen_mem_tensorPiece j k s.1 s.2.1 p

private lemma aboveSum_eq_succ [CharZero K] (j k r : ℕ) (hr1 : r + 1 ≤ min j k) :
    aboveSum K j k r =
      LinearMap.range (cgMapGen K j k (r + 1) hr1) ⊔ aboveSum K j k (r + 1) := by
  apply le_antisymm
  · rw [aboveSum]
    apply iSup_le
    intro s
    obtain ⟨sv, hsv1, hsv2⟩ := s
    by_cases hcase : sv = r + 1
    · subst hcase
      have hrange : LinearMap.range (cgMapGen K j k (r + 1) hsv1)
          = LinearMap.range (cgMapGen K j k (r + 1) hr1) := by
        rfl
      rw [hrange]
      exact le_sup_left
    · have hgt : r + 1 < sv := by omega
      have hle : LinearMap.range (cgMapGen K j k sv hsv1) ≤ aboveSum K j k (r + 1) := by
        rw [aboveSum]
        exact le_iSup (fun (t : {t : ℕ // t ≤ min j k ∧ r + 1 < t}) =>
          LinearMap.range (cgMapGen K j k t.1 t.2.1)) ⟨sv, hsv1, hgt⟩
      exact le_trans hle le_sup_right
  · apply sup_le
    · rw [aboveSum]
      have h := le_iSup (fun (t : {t : ℕ // t ≤ min j k ∧ r < t}) =>
        LinearMap.range (cgMapGen K j k t.1 t.2.1)) ⟨r + 1, hr1, by omega⟩
      simpa using h
    · rw [aboveSum, aboveSum]
      apply iSup_le
      intro s
      have h := le_iSup (fun (t : {t : ℕ // t ≤ min j k ∧ r < t}) =>
        LinearMap.range (cgMapGen K j k t.1 t.2.1)) ⟨s.1, s.2.1, by
          have := s.2.2
          omega⟩
      simpa using h

private lemma finrank_range_cgMapGen [CharZero K] (j k r : ℕ) (hr : r ≤ min j k) :
    Module.finrank K ↥(LinearMap.range (cgMapGen K j k r hr)) = j + k - 2 * r + 1 := by
  rw [LinearMap.finrank_range_of_inj (cgMapGen_injective j k r hr)]
  exact spinSpace_finrank (K := K) (j + k - 2 * r)

private lemma finrank_aboveSum_aux [CharZero K] (j k : ℕ) :
    ∀ d q : ℕ, q + d = min j k →
      Module.finrank K ↥(aboveSum K j k q)
        = ∑ s ∈ Finset.Ico (q + 1) (min j k + 1), (j + k - 2 * s + 1) := by
  intro d
  induction d with
  | zero =>
    intro q hq
    have hqm : q = min j k := by omega
    subst hqm
    have hempty : aboveSum K j k (min j k) = ⊥ := by
      rw [aboveSum, eq_bot_iff]
      exact iSup_le (fun s => by exfalso; have := s.2; omega)
    rw [hempty]
    simp
  | succ d ih =>
    intro q hq
    have hq1 : q + 1 ≤ min j k := by omega
    have hrec := aboveSum_eq_succ (K := K) j k q hq1
    have hdisj : LinearMap.range (cgMapGen K j k (q + 1) hq1) ⊓ aboveSum K j k (q + 1) = ⊥ := by
      have h := disjoint_range_cgMapGen_iSup (K := K) j k (q + 1) hq1
      simpa [aboveSum] using h
    have htp : FiniteDimensional K (tensorPiece K j k) :=
      (tensorMonomialBasis K j k).finiteDimensional_of_finite
    have hsp : FiniteDimensional K (spinSpace K (j + k - 2 * (q + 1))) :=
      (spinWeightBasis (K := K) (j + k - 2 * (q + 1))).finiteDimensional_of_finite
    have hrange_fin : FiniteDimensional K ↥(LinearMap.range (cgMapGen K j k (q + 1) hq1)) := by
      infer_instance
    have habove_fin : FiniteDimensional K ↥(aboveSum K j k (q + 1)) :=
      Submodule.finiteDimensional_of_le (aboveSum_le_tensorPiece j k (q + 1))
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (cgMapGen K j k (q + 1) hq1)) (aboveSum K j k (q + 1))
    rw [hdisj, finrank_bot, add_zero] at hsum
    have ih' := ih (q + 1) (by omega : q + 1 + d = min j k)
    rw [hrec, hsum, finrank_range_cgMapGen j k (q + 1) hq1, ih']
    have hcons := Finset.sum_Ico_consecutive (fun s => j + k - 2 * s + 1)
      (show q + 1 ≤ q + 2 by omega) (show q + 2 ≤ min j k + 1 by omega)
    have hsingle : (∑ s ∈ Finset.Ico (q + 1) (q + 2), (j + k - 2 * s + 1))
        = j + k - 2 * (q + 1) + 1 := by
      have hI : Finset.Ico (q + 1) (q + 2) = {q + 1} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hI]
      simp
    rw [← hcons, hsingle]

/-- **completeness in dimension form.** -/
theorem finrank_iSup_range_cgMapGen [CharZero K] (j k : ℕ) :
    Module.finrank K ↥(⨆ (r : {r : ℕ // r ≤ min j k}), LinearMap.range (cgMapGen K j k r r.2))
      = (j + 1) * (k + 1) := by
  change Module.finrank K ↥(fullSum K j k) = (j + 1) * (k + 1)
  have hAbove0 := finrank_aboveSum_aux (K := K) j k (min j k) 0 (by omega)
  have hfull_eq : fullSum K j k =
      LinearMap.range (cgMapGen K j k 0 (Nat.zero_le (min j k))) ⊔ aboveSum K j k 0 := by
    apply le_antisymm
    · rw [fullSum]
      apply iSup_le
      intro s
      obtain ⟨sv, hsv⟩ := s
      by_cases hs0 : sv = 0
      · subst hs0
        have hrange : LinearMap.range (cgMapGen K j k 0 hsv)
            = LinearMap.range (cgMapGen K j k 0 (Nat.zero_le (min j k))) := by
          rfl
        rw [hrange]
        exact le_sup_left
      · have hpos : 0 < sv := Nat.pos_of_ne_zero hs0
        have hle : LinearMap.range (cgMapGen K j k sv hsv) ≤ aboveSum K j k 0 := by
          rw [aboveSum]
          exact le_iSup (fun (t : {t : ℕ // t ≤ min j k ∧ 0 < t}) =>
            LinearMap.range (cgMapGen K j k t.1 t.2.1)) ⟨sv, hsv, hpos⟩
        exact le_trans hle le_sup_right
    · apply sup_le
      · rw [fullSum]
        exact le_iSup (fun (t : {t : ℕ // t ≤ min j k}) =>
          LinearMap.range (cgMapGen K j k t.1 t.2)) ⟨0, Nat.zero_le (min j k)⟩
      · rw [aboveSum, fullSum]
        apply iSup_le
        intro s
        exact le_iSup (fun (t : {t : ℕ // t ≤ min j k}) =>
          LinearMap.range (cgMapGen K j k t.1 t.2)) ⟨s.1, s.2.1⟩
  have htp : FiniteDimensional K (tensorPiece K j k) :=
    (tensorMonomialBasis K j k).finiteDimensional_of_finite
  have hsp : FiniteDimensional K (spinSpace K (j + k - 2 * 0)) :=
    (spinWeightBasis (K := K) (j + k - 2 * 0)).finiteDimensional_of_finite
  have hrange_fin : FiniteDimensional K ↥(LinearMap.range (cgMapGen K j k 0 (Nat.zero_le (min j k)))) := by
    infer_instance
  have habove_fin : FiniteDimensional K ↥(aboveSum K j k 0) :=
    Submodule.finiteDimensional_of_le (aboveSum_le_tensorPiece j k 0)
  have hdisj0 : LinearMap.range (cgMapGen K j k 0 (Nat.zero_le (min j k))) ⊓ aboveSum K j k 0 = ⊥ := by
    have h := disjoint_range_cgMapGen_iSup (K := K) j k 0 (Nat.zero_le (min j k))
    simpa [aboveSum] using h
  have hsup0 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (cgMapGen K j k 0 (Nat.zero_le (min j k)))) (aboveSum K j k 0)
  rw [hdisj0, finrank_bot, add_zero] at hsup0
  rw [hfull_eq, hsup0, finrank_range_cgMapGen j k 0 (Nat.zero_le (min j k)), hAbove0]
  have hsum_eq : (j + k - 2 * 0 + 1) + ∑ s ∈ Finset.Ico 1 (min j k + 1), (j + k - 2 * s + 1)
      = ∑ r ∈ Finset.range (min j k + 1), (j + k - 2 * r + 1) := by
    have hcons := Finset.sum_Ico_consecutive (fun s => j + k - 2 * s + 1)
      (show 0 ≤ 1 by omega) (show 1 ≤ min j k + 1 by omega)
    have h01 : (∑ s ∈ Finset.Ico 0 1, (j + k - 2 * s + 1)) = j + k - 2 * 0 + 1 := by
      have hI : Finset.Ico 0 1 = {0} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hI]
      simp
    rw [Finset.range_eq_Ico, ← hcons, h01]
  rw [hsum_eq]
  exact (tensorPiece_finrank_sum j k).symm

/-- **the Clebsch–Gordan decomposition, concretely**: `V_j ⊗ V_k = ⊕_r V_{j+k−2r}`. -/
theorem tensorPiece_eq_iSup_range_cgMapGen [CharZero K] (j k : ℕ) :
    tensorPiece K j k = ⨆ (r : {r : ℕ // r ≤ min j k}), LinearMap.range (cgMapGen K j k r r.2) := by
  change tensorPiece K j k = fullSum K j k
  have htp : FiniteDimensional K (tensorPiece K j k) :=
    (tensorMonomialBasis K j k).finiteDimensional_of_finite
  have hle : fullSum K j k ≤ tensorPiece K j k := by
    rw [fullSum]
    apply iSup_le
    intro r z hz
    obtain ⟨p, rfl⟩ := hz
    exact cgMapGen_mem_tensorPiece j k r.1 r.2 p
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  change Module.finrank K ↥(⨆ (r : {r : ℕ // r ≤ min j k}), LinearMap.range (cgMapGen K j k r r.2))
      = Module.finrank K ↥(tensorPiece K j k)
  rw [finrank_iSup_range_cgMapGen (K := K) j k, tensorPiece_finrank]

/-! ### Stretch: the combined Clebsch–Gordan map -/

private noncomputable def natSubtypeLeEquiv (n : ℕ) : {r : ℕ // r ≤ n} ≃ Fin (n + 1) where
  toFun r := ⟨r.1, Nat.lt_succ_of_le r.2⟩
  invFun i := ⟨i.1, Nat.le_of_lt_succ i.2⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => Fin.ext rfl

private noncomputable instance fintypeNatSubtypeLe (n : ℕ) : Fintype {r : ℕ // r ≤ n} :=
  Fintype.ofEquiv (Fin (n + 1)) (natSubtypeLeEquiv n).symm

/-- the combined Clebsch–Gordan map out of the direct sum. -/
noncomputable def cgMapSum (K : Type*) [Field K] [CharZero K] (j k : ℕ) :
    (∀ r : {r : ℕ // r ≤ min j k}, spinSpace K (j + k - 2 * r)) →ₗ[K]
      TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  ∑ r : {r : ℕ // r ≤ min j k},
    (cgMapGen K j k r r.2).comp (LinearMap.proj r)

theorem cgMapSum_apply [CharZero K] (j k : ℕ)
    (Phi : ∀ r : {r : ℕ // r ≤ min j k}, spinSpace K (j + k - 2 * r)) :
    cgMapSum K j k Phi = ∑ r : {r : ℕ // r ≤ min j k}, cgMapGen K j k r r.2 (Phi r) := by
  rw [cgMapSum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp [LinearMap.comp_apply]

private lemma range_cgMapSum_eq [CharZero K] (j k : ℕ) :
    LinearMap.range (cgMapSum K j k) = fullSum K j k := by
  apply le_antisymm
  · intro y hy
    obtain ⟨Phi, rfl⟩ := hy
    rw [cgMapSum_apply]
    apply Submodule.sum_mem
    intro r _
    rw [fullSum]
    exact Submodule.mem_iSup_of_mem r ⟨Phi r, rfl⟩
  · rw [fullSum]
    apply iSup_le
    intro r z hz
    obtain ⟨p, rfl⟩ := hz
    refine ⟨Pi.single r p, ?_⟩
    rw [cgMapSum_apply]
    have hsum : (∑ s : {s : ℕ // s ≤ min j k},
        cgMapGen K j k s s.2
          ((Pi.single r p : ∀ s : {s : ℕ // s ≤ min j k},
            spinSpace K (j + k - 2 * s)) s))
        = cgMapGen K j k r r.2 p := by
      calc (∑ s : {s : ℕ // s ≤ min j k},
          cgMapGen K j k s s.2
            ((Pi.single r p : ∀ s : {s : ℕ // s ≤ min j k},
              spinSpace K (j + k - 2 * s)) s))
          = cgMapGen K j k r r.2
              ((Pi.single r p : ∀ s : {s : ℕ // s ≤ min j k},
                spinSpace K (j + k - 2 * s)) r) := by
              refine Finset.sum_eq_single r ?_ ?_
              · intro s _ hsr
                simp [Pi.single_eq_of_ne hsr]
              · intro hnot
                exact absurd (Finset.mem_univ r) hnot
        _ = cgMapGen K j k r r.2 p := by rw [Pi.single_eq_same]
    rw [hsum]

private lemma sum_subtype_le_eq [CharZero K] (j k : ℕ) :
    (∑ r : {r : ℕ // r ≤ min j k}, (j + k - 2 * r + 1))
      = ∑ r ∈ Finset.range (min j k + 1), (j + k - 2 * r + 1) := by
  have h := Fintype.sum_equiv (natSubtypeLeEquiv (min j k))
    (fun r : {r : ℕ // r ≤ min j k} => (j + k - 2 * r + 1))
    (fun i : Fin (min j k + 1) => (j + k - 2 * (i : ℕ) + 1))
    (fun r => by simp [natSubtypeLeEquiv])
  rw [h]
  exact Fin.sum_univ_eq_sum_range (fun r : ℕ => j + k - 2 * r + 1) (min j k + 1)

private lemma finrank_cgDomain [CharZero K] (j k : ℕ) :
    Module.finrank K (∀ r : {r : ℕ // r ≤ min j k}, spinSpace K (j + k - 2 * r))
      = (j + 1) * (k + 1) := by
  have hfin : ∀ r : {r : ℕ // r ≤ min j k},
      FiniteDimensional K (spinSpace K (j + k - 2 * r)) :=
    fun r => (spinWeightBasis (K := K) (j + k - 2 * r)).finiteDimensional_of_finite
  rw [Module.finrank_pi_fintype]
  simp only [spinSpace_finrank]
  rw [sum_subtype_le_eq (K := K) j k]
  exact (tensorPiece_finrank_sum j k).symm

/-- **`V_j ⊗ V_k ≅ ⊕_r V_{j+k−2r}`**: the combined map is injective. -/
theorem cgMapSum_injective [CharZero K] (j k : ℕ) : Function.Injective (cgMapSum K j k) := by
  have hdom : FiniteDimensional K
      (∀ r : {r : ℕ // r ≤ min j k}, spinSpace K (j + k - 2 * r)) := by
    have hfin : ∀ r : {r : ℕ // r ≤ min j k},
        FiniteDimensional K (spinSpace K (j + k - 2 * r)) :=
      fun r => (spinWeightBasis (K := K) (j + k - 2 * r)).finiteDimensional_of_finite
    infer_instance
  have hrank := LinearMap.finrank_range_add_finrank_ker (cgMapSum K j k)
  have hrange : Module.finrank K ↥(LinearMap.range (cgMapSum K j k)) = (j + 1) * (k + 1) := by
    rw [range_cgMapSum_eq]
    exact finrank_iSup_range_cgMapGen (K := K) j k
  have hdomrank : Module.finrank K
      (∀ r : {r : ℕ // r ≤ min j k}, spinSpace K (j + k - 2 * r)) = (j + 1) * (k + 1) :=
    finrank_cgDomain (K := K) j k
  rw [hrange, hdomrank] at hrank
  have hker0 : Module.finrank K ↥(LinearMap.ker (cgMapSum K j k)) = 0 := by omega
  have hkerbot : LinearMap.ker (cgMapSum K j k) = ⊥ := (Submodule.finrank_eq_zero).mp hker0
  exact LinearMap.ker_eq_bot.mp hkerbot

/-- and its range is the whole graded piece. -/
theorem range_cgMapSum [CharZero K] (j k : ℕ) :
    LinearMap.range (cgMapSum K j k) = tensorPiece K j k := by
  rw [range_cgMapSum_eq]
  exact (tensorPiece_eq_iSup_range_cgMapGen (K := K) j k).symm

end YangMills
