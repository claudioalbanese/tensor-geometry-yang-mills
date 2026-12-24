import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp
import YangMills.CGSecond
import YangMills.CGDet

/-!
# YangMills.KerE

The highest-weight vectors as kernels: on the spin-`m` space the kernel of the
raising operator `spinE` is spanned by the top vector `X 0 ^ m`, and on the
Clebsch–Gordan summands the kernel of `tensorE` is spanned by the corresponding
highest-weight vector (`X 0 ^ j ⊗ X 0 ^ k`, `nextHigh`).
-/

namespace YangMills

open scoped TensorProduct
open Finset

variable {K : Type*} [Field K]

private lemma spinE_spinWeight_zero (m : ℕ) :
    spinE (spinWeight K m 0) = 0 := by
  rw [spinWeight, pow_zero, Module.End.one_apply, spinE_X0_pow]

private lemma spinF_spinWeight_last [CharZero K] (m : ℕ) :
    spinF (spinWeight K m m) = 0 := by
  rw [spinF_spinWeight, spinWeight_eq_zero_of_lt (K := K) (Nat.lt_succ_self m)]

/-- on the spin-`m` space, `e` kills only multiples of the top vector `X 0 ^ m`. -/
theorem spinE_eq_zero_iff [CharZero K] (m : ℕ) (p : spinSpace K m) :
    spinE (p : MvPolynomial (Fin 2) K) = 0 ↔
      ∃ c : K, p = c • (⟨spinWeight K m 0, spinWeight_mem m 0⟩ : spinSpace K m) := by
  constructor
  · intro hzero
    let c : Fin (m + 1) → K := fun i => (spinWeightBasis (K := K) m).repr p i
    have hprep : p = ∑ i : Fin (m + 1), c i • spinWeightBasis (K := K) m i :=
      ((spinWeightBasis (K := K) m).sum_repr p).symm
    have hp : (p : MvPolynomial (Fin 2) K)
        = ∑ i : Fin (m + 1), c i • spinWeight K m i := by
      rw [hprep]
      simp
    have hE : spinE (p : MvPolynomial (Fin 2) K)
        = ∑ i : Fin m,
            (c i.succ * ((((i : ℕ) : K) + 1) * ((m : K) - ((i : ℕ) : K)))) •
              spinWeight K m i := by
      rw [hp, map_sum]
      simp_rw [map_smul]
      rw [Fin.sum_univ_succ]
      have h0 : spinE (spinWeight K m (((0 : Fin (m + 1)) : ℕ))) = 0 := by
        rw [Fin.val_zero, spinE_spinWeight_zero]
      rw [h0, smul_zero, zero_add]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ, spinE_spinWeight_succ m (i : ℕ), smul_smul]
    have hli : LinearIndependent K (fun i : Fin (m + 1) => spinWeight K m (i : ℕ)) :=
      spinWeight_linearIndependent (K := K) m
    have hcoef : ∀ i : Fin m,
        c i.succ * ((((i : ℕ) : K) + 1) * ((m : K) - ((i : ℕ) : K))) = 0 := by
      intro i
      let d : Fin m → K := fun j =>
        c j.succ * ((((j : ℕ) : K) + 1) * ((m : K) - ((j : ℕ) : K)))
      let g : Fin (m + 1) → K := Fin.lastCases (motive := fun _ => K) (0 : K) d
      have hsum : ∑ j : Fin (m + 1), g j • spinWeight K m (j : ℕ) = 0 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : g (Fin.last m) = 0 := by
          change Fin.lastCases (motive := fun _ => K) (0 : K) d (Fin.last m) = 0
          simp
        rw [hlast, zero_smul, add_zero]
        have hterm : ∀ j : Fin m,
            g (Fin.castSucc j) • spinWeight K m ((Fin.castSucc j : Fin (m + 1)) : ℕ)
              = d j • spinWeight K m (j : ℕ) := by
          intro j
          have hg : g (Fin.castSucc j) = d j := by
            change Fin.lastCases (motive := fun _ => K) (0 : K) d (Fin.castSucc j) = d j
            simp
          rw [hg, Fin.val_castSucc]
        rw [Finset.sum_congr rfl (fun j _ => hterm j)]
        simpa using hE.symm.trans hzero
      have hg0 := Fintype.linearIndependent_iff.mp hli g hsum
      have h := hg0 (Fin.castSucc i)
      have hg : g (Fin.castSucc i) = d i := by
        change Fin.lastCases (motive := fun _ => K) (0 : K) d (Fin.castSucc i) = d i
        simp
      rw [hg] at h
      exact h
    have hne : ∀ i : Fin m,
        ((((i : ℕ) : K) + 1) * ((m : K) - ((i : ℕ) : K))) ≠ 0 := by
      intro i
      apply mul_ne_zero
      · have hcast : (((i : ℕ) : K) + 1) = (((i : ℕ) + 1 : ℕ) : K) := by push_cast; ring
        rw [hcast]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      · have hle : (i : ℕ) ≤ m := Nat.le_of_lt i.isLt
        rw [← Nat.cast_sub hle]
        exact Nat.cast_ne_zero.mpr (by have := i.isLt; omega)
    have hcsucc : ∀ i : Fin m, c i.succ = 0 := by
      intro i
      exact (mul_eq_zero.mp (hcoef i)).resolve_right (hne i)
    refine ⟨c 0, ?_⟩
    rw [hprep, Fin.sum_univ_succ]
    simp only [hcsucc, zero_smul, Finset.sum_const_zero, add_zero, spinWeightBasis_apply,
      Fin.val_zero]
  · rintro ⟨c, rfl⟩
    change spinE (c • spinWeight K m 0) = 0
    rw [map_smul, spinE_spinWeight_zero, smul_zero]

/-- on the spin-`m` space, `f` kills only multiples of the bottom vector `X 1 ^ m`. -/
theorem spinF_eq_zero_iff [CharZero K] (m : ℕ) (p : spinSpace K m) :
    spinF (p : MvPolynomial (Fin 2) K) = 0 ↔
      ∃ c : K, p = c • (⟨spinWeight K m m, spinWeight_mem m m⟩ : spinSpace K m) := by
  constructor
  · intro hzero
    let c : Fin (m + 1) → K := fun i => (spinWeightBasis (K := K) m).repr p i
    have hprep : p = ∑ i : Fin (m + 1), c i • spinWeightBasis (K := K) m i :=
      ((spinWeightBasis (K := K) m).sum_repr p).symm
    have hp : (p : MvPolynomial (Fin 2) K)
        = ∑ i : Fin (m + 1), c i • spinWeight K m i := by
      rw [hprep]
      simp
    have hF : spinF (p : MvPolynomial (Fin 2) K)
        = ∑ i : Fin m, c (Fin.castSucc i) • spinWeight K m ((i : ℕ) + 1) := by
      rw [hp, map_sum]
      simp_rw [map_smul]
      rw [Fin.sum_univ_castSucc]
      have hlast : spinF (spinWeight K m (((Fin.last m : Fin (m + 1)) : ℕ))) = 0 := by
        rw [Fin.val_last]
        exact spinF_spinWeight_last (K := K) m
      rw [hlast, smul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_castSucc, spinF_spinWeight]
    have hli : LinearIndependent K (fun i : Fin (m + 1) => spinWeight K m (i : ℕ)) :=
      spinWeight_linearIndependent (K := K) m
    have hcoef : ∀ i : Fin m, c (Fin.castSucc i) = 0 := by
      intro i
      let d : Fin m → K := fun j => c (Fin.castSucc j)
      let g : Fin (m + 1) → K := Fin.cases (motive := fun _ => K) (0 : K) d
      have hsum : ∑ j : Fin (m + 1), g j • spinWeight K m (j : ℕ) = 0 := by
        rw [Fin.sum_univ_succ]
        have h0 : g (0 : Fin (m + 1)) = 0 := by
          change Fin.cases (motive := fun _ => K) (0 : K) d (0 : Fin (m + 1)) = 0
          simp
        rw [h0, zero_smul, zero_add]
        have hterm : ∀ j : Fin m,
            g j.succ • spinWeight K m ((j.succ : Fin (m + 1)) : ℕ)
              = c (Fin.castSucc j) • spinWeight K m ((j : ℕ) + 1) := by
          intro j
          have hg : g j.succ = d j := by
            change Fin.cases (motive := fun _ => K) (0 : K) d (Fin.succ j) = d j
            simp
          rw [hg, Fin.val_succ]
        rw [Finset.sum_congr rfl (fun j _ => hterm j)]
        simpa using hF.symm.trans hzero
      have hg0 := Fintype.linearIndependent_iff.mp hli g hsum
      have h := hg0 (Fin.succ i)
      have hg : g (Fin.succ i) = d i := by
        change Fin.cases (motive := fun _ => K) (0 : K) d (Fin.succ i) = d i
        simp
      rw [hg] at h
      exact h
    refine ⟨c (Fin.last m), ?_⟩
    rw [hprep, Fin.sum_univ_castSucc]
    have hz : ∑ i : Fin m,
        c (Fin.castSucc i) • spinWeightBasis (K := K) m (Fin.castSucc i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hcoef i, zero_smul]
    rw [hz, zero_add]
    simp only [spinWeightBasis_apply, Fin.val_last]
  · rintro ⟨c, rfl⟩
    change spinF (c • spinWeight K m m) = 0
    rw [map_smul, spinF_spinWeight_last (K := K) m, smul_zero]

/-- the kernel of `tensorE` on the top Clebsch–Gordan summand is spanned by `X 0 ^ j ⊗ X 0 ^ k`. -/
theorem ker_tensorE_range_cgMap [CharZero K] (j k : ℕ) (p : spinSpace K (j + k))
    (h : tensorE (K := K) (cgMap K j k p) = 0) :
    ∃ c : K, cgMap K j k p = c • ((MvPolynomial.X 0 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 ^ k)) := by
  have hcg : cgMap K j k ⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem (j + k) p.2⟩ = 0 := by
    rw [cgMap_spinE]
    exact h
  have hzero : (⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem (j + k) p.2⟩ :
      spinSpace K (j + k)) = 0 := by
    apply cgMap_injective (K := K) j k
    rw [hcg, map_zero]
  have hE0 : spinE (p : MvPolynomial (Fin 2) K) = 0 := by
    have h := congrArg Subtype.val hzero
    simpa using h
  obtain ⟨c, hc⟩ := (spinE_eq_zero_iff (K := K) (j + k) p).mp hE0
  refine ⟨c, ?_⟩
  rw [hc, map_smul, cgMap_high]

/-- the kernel of `tensorE` on the second summand is spanned by `nextHigh`. -/
theorem ker_tensorE_range_cgMap₂ [CharZero K] (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (p : spinSpace K (j + k - 2)) (h : tensorE (K := K) (cgMap₂ K j k hj hk p) = 0) :
    ∃ c : K, cgMap₂ K j k hj hk p = c • nextHigh K j k := by
  have hcg : cgMap₂ K j k hj hk
      ⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem (j + k - 2) p.2⟩ = 0 := by
    rw [cgMap₂_spinE]
    exact h
  have hzero : (⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem (j + k - 2) p.2⟩ :
      spinSpace K (j + k - 2)) = 0 := by
    apply cgMap₂_injective (K := K) j k hj hk
    rw [hcg, map_zero]
  have hE0 : spinE (p : MvPolynomial (Fin 2) K) = 0 := by
    have h := congrArg Subtype.val hzero
    simpa using h
  obtain ⟨c, hc⟩ := (spinE_eq_zero_iff (K := K) (j + k - 2) p).mp hE0
  refine ⟨c, ?_⟩
  rw [hc, map_smul, cgMap₂_high]

/-- the two highest-weight vectors of distinct weights are not proportional. -/
theorem nextHigh_not_proportional_nextHigh₂ [CharZero K] (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    ∀ c : K, nextHigh K j k ≠ c • nextHigh₂ K j k := by
  intro c h
  have hj1 : 1 ≤ j := by omega
  have hk1 : 1 ≤ k := by omega
  have hH1 : tensorH (K := K) (nextHigh K j k) = ((j : K) + (k : K) - 2) • nextHigh K j k :=
    tensorH_nextHigh hj1 hk1
  have hH2 : tensorH (K := K) (nextHigh₂ K j k) = ((j : K) + (k : K) - 4) • nextHigh₂ K j k :=
    tensorH_nextHigh₂ hj hk
  have hprod : ((j : K) + (k : K) - 2) • nextHigh K j k
      = ((j : K) + (k : K) - 4) • nextHigh K j k := by
    calc ((j : K) + (k : K) - 2) • nextHigh K j k
        = tensorH (K := K) (nextHigh K j k) := hH1.symm
      _ = tensorH (K := K) (c • nextHigh₂ K j k) := by rw [h]
      _ = c • tensorH (K := K) (nextHigh₂ K j k) := by rw [map_smul]
      _ = c • (((j : K) + (k : K) - 4) • nextHigh₂ K j k) := by rw [hH2]
      _ = ((j : K) + (k : K) - 4) • (c • nextHigh₂ K j k) := smul_comm _ _ _
      _ = ((j : K) + (k : K) - 4) • nextHigh K j k := by rw [← h]
  have hdiff : (((j : K) + (k : K) - 2) - ((j : K) + (k : K) - 4)) • nextHigh K j k = 0 := by
    rw [sub_smul ((j : K) + (k : K) - 2) ((j : K) + (k : K) - 4) (nextHigh K j k)]
    rw [hprod, sub_self]
  have h2 : (((j : K) + (k : K) - 2) - ((j : K) + (k : K) - 4)) = (2 : K) := by ring
  rw [h2] at hdiff
  have hnt : nextHigh K j k = 0 := by
    rcases smul_eq_zero.mp hdiff with hc | hc
    · exact absurd hc (by norm_num : (2 : K) ≠ 0)
    · exact hc
  exact nextHigh_ne_zero hj1 hk1 hnt

/-- consequently `range (cgMap₂) ⊓ range (cgMap₃) = ⊥` once `cgMap₃` exists:
this is the pattern, stated for the two existing summands on the weight-`j+k-2`
and weight-`j+k-4` tops. -/
theorem ker_tensorE_range_cgMap_top_two [CharZero K] (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    ∀ z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K),
      z ∈ LinearMap.range (cgMap K j k) →
        z ∈ LinearMap.range (cgMap₂ K j k (by omega) (by omega)) → z = 0 := by
  intro z h1 h2
  have hdisj := disjoint_range_cgMap_cgMap₂ (K := K) j k
    (by omega : 1 ≤ j) (by omega : 1 ≤ k)
  have hinf : z ∈ LinearMap.range (cgMap K j k) ⊓
      LinearMap.range (cgMap₂ K j k (by omega : 1 ≤ j) (by omega : 1 ≤ k)) :=
    Submodule.mem_inf.mpr ⟨h1, h2⟩
  rw [hdisj, Submodule.mem_bot] at hinf
  exact hinf

end YangMills
