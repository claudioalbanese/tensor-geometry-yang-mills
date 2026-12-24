import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp
import YangMills.CGSecond
import YangMills.CGDet
import YangMills.CGGen
import YangMills.CGStr
import YangMills.KerE
import YangMills.PieceWeight

/-!
# YangMills.CGKer

The kernels of `tensorE` on the general Clebsch–Gordan summands, and the
pairwise disjointness of the summands `range (cgMapGen j k r)` inside `V_j ⊗ V_k`.

## Main results

* `YangMills.cgMapGen_mem_tensorPiece`: each summand lies in the graded piece.
* `YangMills.ker_tensorE_range_cgMapGen`: the kernel of `tensorE` on the `r`-th summand
  is spanned by `topVec j k r`.
* `YangMills.topVec_not_proportional`: highest-weight vectors of different summands
  are not proportional.
* `YangMills.disjoint_range_cgMapGen`: the summands `range (cgMapGen j k r)` are pairwise
  disjoint inside `V_j ⊗ V_k`.
* `YangMills.range_cgMapGen_le_weights`: every `tensorH`-weight of the `r`-th summand is
  at most `j + k - 2 r`.
-/

namespace YangMills

open scoped TensorProduct

variable {K : Type*} [Field K]

/-- each summand lies in the graded piece. -/
theorem cgMapGen_mem_tensorPiece [CharZero K] (j k r : ℕ) (hr : r ≤ min j k)
    (p : spinSpace K (j + k - 2 * r)) :
    cgMapGen K j k r hr p ∈ tensorPiece K j k := by
  have hp : p = ∑ i : Fin (j + k - 2 * r + 1),
      (spinWeightBasis (K := K) (j + k - 2 * r)).repr p i •
        spinWeightBasis (K := K) (j + k - 2 * r) i :=
    ((spinWeightBasis (K := K) (j + k - 2 * r)).sum_repr p).symm
  rw [hp, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  have hcg : cgMapGen K j k r hr (spinWeightBasis (K := K) (j + k - 2 * r) i)
      = ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r) := by
    rw [show (spinWeightBasis (K := K) (j + k - 2 * r) i : spinSpace K (j + k - 2 * r))
        = ⟨spinWeight K (j + k - 2 * r) i,
            spinWeight_mem (j + k - 2 * r) i⟩ from
      spinWeightBasis_apply (K := K) (j + k - 2 * r) i]
    exact cgMapGen_spinWeight j k r hr i
  rw [hcg]
  exact tensorF_pow_mem_tensorPiece j k (topVec_mem_tensorPiece j k r hr) (i : ℕ)

/-- the kernel of `tensorE` on the `r`-th summand is spanned by `topVec j k r`. -/
theorem ker_tensorE_range_cgMapGen [CharZero K] (j k r : ℕ) (hr : r ≤ min j k)
    (p : spinSpace K (j + k - 2 * r)) (h : tensorE (K := K) (cgMapGen K j k r hr p) = 0) :
    ∃ c : K, cgMapGen K j k r hr p = c • topVec K j k r := by
  have hcg : cgMapGen K j k r hr
      ⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem (j + k - 2 * r) p.2⟩ = 0 := by
    rw [cgMapGen_spinE]
    exact h
  have hzero : (⟨spinE (p : MvPolynomial (Fin 2) K),
      spinE_mem (j + k - 2 * r) p.2⟩ : spinSpace K (j + k - 2 * r)) = 0 := by
    apply cgMapGen_injective (K := K) j k r hr
    rw [hcg, map_zero]
  have hE0 : spinE (p : MvPolynomial (Fin 2) K) = 0 := by
    have h' := congrArg Subtype.val hzero
    simpa using h'
  obtain ⟨c, hc⟩ := (spinE_eq_zero_iff (K := K) (j + k - 2 * r) p).mp hE0
  refine ⟨c, ?_⟩
  rw [hc, map_smul, cgMapGen_high]

/-- highest-weight vectors of different summands are not proportional. -/
theorem topVec_not_proportional [CharZero K] (j k r s : ℕ) (hr : r ≤ min j k)
    (hs : s ≤ min j k) (hrs : r ≠ s) : ∀ c : K, topVec K j k r ≠ c • topVec K j k s := by
  intro c h
  have hHr : tensorH (K := K) (topVec K j k r)
      = ((j : K) + (k : K) - 2 * (r : K)) • topVec K j k r :=
    tensorH_topVec j k r hr
  have hHs : tensorH (K := K) (topVec K j k s)
      = ((j : K) + (k : K) - 2 * (s : K)) • topVec K j k s :=
    tensorH_topVec j k s hs
  have hprod : ((j : K) + (k : K) - 2 * (r : K)) • topVec K j k r
      = ((j : K) + (k : K) - 2 * (s : K)) • topVec K j k r := by
    calc ((j : K) + (k : K) - 2 * (r : K)) • topVec K j k r
        = tensorH (K := K) (topVec K j k r) := hHr.symm
      _ = tensorH (K := K) (c • topVec K j k s) := by rw [h]
      _ = c • tensorH (K := K) (topVec K j k s) := by rw [map_smul]
      _ = c • (((j : K) + (k : K) - 2 * (s : K)) • topVec K j k s) := by rw [hHs]
      _ = ((j : K) + (k : K) - 2 * (s : K)) • (c • topVec K j k s) := smul_comm _ _ _
      _ = ((j : K) + (k : K) - 2 * (s : K)) • topVec K j k r := by rw [← h]
  have hdiff : (((j : K) + (k : K) - 2 * (r : K)) - ((j : K) + (k : K) - 2 * (s : K))) •
      topVec K j k r = 0 := by
    have hs := sub_smul ((j : K) + (k : K) - 2 * (r : K))
      ((j : K) + (k : K) - 2 * (s : K)) (topVec K j k r)
    rw [hs, hprod, sub_self]
  have hcoef : (((j : K) + (k : K) - 2 * (r : K)) -
      ((j : K) + (k : K) - 2 * (s : K))) ≠ 0 := by
    intro hzero
    have h2 : (2 : K) * ((s : K) - (r : K)) = 0 := by linear_combination hzero
    have h3 : (s : K) - (r : K) = 0 :=
      (mul_eq_zero.mp h2).resolve_left (by norm_num : (2 : K) ≠ 0)
    have h4 : (s : K) = (r : K) := sub_eq_zero.mp h3
    exact hrs (Nat.cast_injective h4).symm
  have hnt : topVec K j k r = 0 := by
    rcases smul_eq_zero.mp hdiff with h' | h'
    · exact absurd h' hcoef
    · exact h'
  exact topVec_ne_zero j k r hr hnt

/-- **pairwise disjointness of the summands** inside `V_j ⊗ V_k`. -/
theorem disjoint_range_cgMapGen [CharZero K] (j k r s : ℕ) (hr : r ≤ min j k)
    (hs : s ≤ min j k) (hrs : r ≠ s) :
    LinearMap.range (cgMapGen K j k r hr) ⊓ LinearMap.range (cgMapGen K j k s hs) = ⊥ := by
  have hUle :
      (LinearMap.range (cgMapGen K j k r hr) ⊓ LinearMap.range (cgMapGen K j k s hs))
        ≤ tensorPiece K j k := by
    intro w hw
    rw [Submodule.mem_inf] at hw
    obtain ⟨p, rfl⟩ := hw.1
    exact cgMapGen_mem_tensorPiece j k r hr p
  have hUinv : ∀ w ∈ (LinearMap.range (cgMapGen K j k r hr) ⊓
      LinearMap.range (cgMapGen K j k s hs)),
      tensorE (K := K) w ∈ (LinearMap.range (cgMapGen K j k r hr) ⊓
        LinearMap.range (cgMapGen K j k s hs)) := by
    intro w hw
    rw [Submodule.mem_inf] at hw
    obtain ⟨p, rfl⟩ := hw.1
    obtain ⟨q, hq⟩ := hw.2
    rw [Submodule.mem_inf]
    constructor
    · exact ⟨⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem (j + k - 2 * r) p.2⟩,
        cgMapGen_spinE j k r hr p⟩
    · refine ⟨⟨spinE (q : MvPolynomial (Fin 2) K), spinE_mem (j + k - 2 * s) q.2⟩, ?_⟩
      rw [cgMapGen_spinE, hq]
  by_contra hne
  obtain ⟨w, hwU, hw0, hwE⟩ := exists_highest_weight_of_le j k
    (LinearMap.range (cgMapGen K j k r hr) ⊓ LinearMap.range (cgMapGen K j k s hs))
    hUle hUinv hne
  rw [Submodule.mem_inf] at hwU
  obtain ⟨p, hp⟩ := hwU.1
  obtain ⟨q, hq⟩ := hwU.2
  have hE1 : tensorE (K := K) (cgMapGen K j k r hr p) = 0 := by
    rw [hp]; exact hwE
  have hE2 : tensorE (K := K) (cgMapGen K j k s hs q) = 0 := by
    rw [hq]; exact hwE
  obtain ⟨c, hc⟩ := ker_tensorE_range_cgMapGen j k r hr p hE1
  obtain ⟨c', hc'⟩ := ker_tensorE_range_cgMapGen j k s hs q hE2
  have hEq : c • topVec K j k r = c' • topVec K j k s := by
    calc c • topVec K j k r = cgMapGen K j k r hr p := hc.symm
      _ = w := hp
      _ = cgMapGen K j k s hs q := hq.symm
      _ = c' • topVec K j k s := hc'
  have hc'ne : c' ≠ 0 := by
    intro h0
    apply hw0
    rw [← hq, hc', h0, zero_smul]
  have hprop : topVec K j k s = (c'⁻¹ * c) • topVec K j k r := by
    have h1 : c'⁻¹ • (c • topVec K j k r) = c'⁻¹ • (c' • topVec K j k s) := by
      rw [hEq]
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hc'ne, one_smul] at h1
    exact h1.symm
  exact topVec_not_proportional j k s r hs hr hrs.symm (c'⁻¹ * c) hprop

/-- every weight of a vector of the `r`-summand is at most `j + k - 2 r`. -/
theorem range_cgMapGen_le_weights [CharZero K] (j k r : ℕ) (hr : r ≤ min j k)
    (p : spinSpace K (j + k - 2 * r)) (hp : cgMapGen K j k r hr p ≠ 0) {mu : K}
    (heig : tensorH (K := K) (cgMapGen K j k r hr p) = mu • cgMapGen K j k r hr p) :
    ∃ i : ℕ, i ≤ j + k - 2 * r ∧
      mu = (((j : K) + (k : K) - 2 * (r : K)) - 2 * (i : K)) := by
  let m : ℕ := j + k - 2 * r
  have hm : m = j + k - 2 * r := rfl
  have h2r : 2 * r ≤ j + k := by
    have hrj : r ≤ j := le_trans hr (min_le_left j k)
    have hrk : r ≤ k := le_trans hr (min_le_right j k)
    omega
  have hcoe : (m : K) = (j : K) + (k : K) - 2 * (r : K) := by
    rw [hm, Nat.cast_sub h2r, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  let c : Fin (m + 1) → K := fun i => (spinWeightBasis (K := K) m).repr p i
  have hp_sum : p = ∑ i : Fin (m + 1), c i • spinWeightBasis (K := K) m i :=
    ((spinWeightBasis (K := K) m).sum_repr p).symm
  have hcg : cgMapGen K j k r hr p
      = ∑ i : Fin (m + 1), c i • ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r) := by
    rw [hp_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    congr 1
    rw [show (spinWeightBasis (K := K) m i : spinSpace K m)
        = ⟨spinWeight K m i, spinWeight_mem m i⟩ from spinWeightBasis_apply (K := K) m i]
    exact cgMapGen_spinWeight (K := K) j k r hr i
  have hHsum : tensorH (K := K) (cgMapGen K j k r hr p)
      = ∑ i : Fin (m + 1), (c i * ((m : K) - 2 * (i : K))) •
          ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r) := by
    rw [hcg, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, tensorH_tensorF_pow_topVec j k r (i : ℕ) hr, ← hcoe, smul_smul]
  have hmuval : mu • cgMapGen K j k r hr p
      = ∑ i : Fin (m + 1), (mu * c i) •
          ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r) := by
    rw [hcg, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul]
  have hzero : ∑ i : Fin (m + 1), (c i * (((m : K) - 2 * (i : K)) - mu)) •
      ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r) = 0 := by
    have h1 : ∑ i : Fin (m + 1), (c i * ((m : K) - 2 * (i : K))) •
        ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r)
        = ∑ i : Fin (m + 1), (mu * c i) •
          ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r) := by
      rw [← hHsum, heig, hmuval]
    have h2 : ∑ i : Fin (m + 1), (c i * ((m : K) - 2 * (i : K))) •
        ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r)
        - ∑ i : Fin (m + 1), (mu * c i) •
          ((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r) = 0 := sub_eq_zero.mpr h1
    rw [← Finset.sum_sub_distrib] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro i _
    have hsc : c i * ((m : K) - 2 * (i : K) - mu)
        = c i * ((m : K) - 2 * (i : K)) - mu * c i := by ring
    rw [hsc]
    exact sub_smul (c i * ((m : K) - 2 * (i : K))) (mu * c i)
      (((tensorF (K := K)) ^ (i : ℕ)) (topVec K j k r))
  have hcoeff : ∀ i : Fin (m + 1),
      c i * (((m : K) - 2 * (i : K)) - mu) = 0 :=
    (Fintype.linearIndependent_iff.mp (linearIndependent_tensorF_topVec j k r hr))
      (fun i => c i * (((m : K) - 2 * (i : K)) - mu)) hzero
  have hex : ∃ i : Fin (m + 1), c i ≠ 0 := by
    by_contra hcon
    have hzero_all : ∀ i : Fin (m + 1), c i = 0 := by
      intro i
      by_contra hci
      exact hcon ⟨i, hci⟩
    apply hp
    rw [hcg]
    apply Finset.sum_eq_zero
    intro i _
    rw [hzero_all i, zero_smul]
  obtain ⟨i, hi⟩ := hex
  refine ⟨(i : ℕ), ?_, ?_⟩
  · have hlt := i.isLt
    omega
  · rcases mul_eq_zero.mp (hcoeff i) with h | h
    · exact absurd h hi
    · have h2 : (m : K) - 2 * (i : K) = mu := sub_eq_zero.mp h
      rw [← h2, hcoe]

end YangMills
