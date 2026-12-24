import YangMills.Basic

/-!
# YangMills.Toggle

The sign of a plaquette toggle and the diagonal sign gauge that makes the
toggle matrix a nonnegative one.

For a set `v` of four links (the boundary of a plaquette) the function
`m ↦ (-1)^{|m|.choose 2}` is a sign gauge for the toggle `m ↦ m ∆ v`, with
toggle sign `(-1)^{|m ∩ v|}`.
-/

namespace YangMills

open scoped symmDiff

variable {Lx Ly : ℕ}

/-! ### Arithmetic -/

lemma add_choose_two (a c : ℕ) : (a + c).choose 2 = a.choose 2 + c.choose 2 + a * c := by
  rw [Nat.add_choose_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * c.choose j) 2]
  simp [Finset.sum_range_succ, Nat.choose_one_right]
  ring

lemma choose_two_parity (r : ℕ) (hr : r ≤ 4) :
    Even ((4 - r).choose 2 + r.choose 2 + r) := by
  interval_cases r <;> decide

lemma even_add_even {a b : ℕ} (ha : Even a) (hb : Even b) : Even (a + b) :=
  ha.add hb

/-! ### Cardinality identities for symmetric differences -/

lemma card_symmDiff_eq (s t : Finset α) [DecidableEq α] :
    (s ∆ t).card = (s \ t).card + (t \ s).card := by
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_sdiff] at ha hb
    exact ha.2 hb.1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]

lemma even_choose_sum (m v : Finset α) [DecidableEq α] (hv : v.card = 4) :
    Even ((m ∆ v).card.choose 2 + m.card.choose 2 + (m ∩ v).card) := by
  set a := (m \ v).card
  set r := (m ∩ v).card
  set c := (v \ m).card
  have hm : m.card = a + r := by
    rw [← Finset.card_sdiff_add_card_inter m v]
  have hmv : (m ∆ v).card = a + c := card_symmDiff_eq m v
  have hv' : v.card = c + r := by
    have h1 := Finset.card_sdiff_add_card_inter v m
    rw [Finset.inter_comm] at h1
    rw [← h1]
  have hcr : c + r = 4 := by rw [← hv']; exact hv
  have hsum : (m ∆ v).card.choose 2 + m.card.choose 2 + (m ∩ v).card
      = 2 * a.choose 2 + 4 * a + (c.choose 2 + r.choose 2 + r) := by
    rw [hmv, hm]
    rw [add_choose_two a c, add_choose_two a r]
    rw [← hcr]
    ring
  rw [hsum]
  have hrest : Even (c.choose 2 + r.choose 2 + r) := by
    have hc : c = 4 - r := by omega
    rw [hc]
    exact choose_two_parity r (by omega)
  have hmain : Even (2 * a.choose 2 + 4 * a) := by
    refine ⟨a.choose 2 + 2 * a, ?_⟩
    ring
  exact hmain.add hrest

/-! ### The sign gauge -/

/-- The diagonal sign gauge exponent `|m|(|m|-1)/2`. -/
def signGauge (m : Finset (Link Lx Ly)) : ℤ := (-1) ^ (m.card.choose 2)

lemma neg_one_pow_eq_of_even_add {p q : ℕ} (h : Even (p + q)) :
    (-1 : ℤ) ^ p = (-1) ^ q := by
  obtain ⟨k, hk⟩ := h
  have hprod : (-1 : ℤ) ^ p * (-1) ^ q = 1 := by
    rw [← pow_add, hk, ← two_mul, pow_mul]
    norm_num
  have hsq : ((-1 : ℤ) ^ q) * ((-1) ^ q) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : ℤ) ^ p = (-1) ^ p * 1 := by ring
    _ = (-1) ^ p * ((-1) ^ q * (-1) ^ q) := by rw [hsq]
    _ = ((-1) ^ p * (-1) ^ q) * (-1) ^ q := by ring
    _ = 1 * (-1) ^ q := by rw [hprod]
    _ = (-1) ^ q := by ring

/--
A set `v` of four links admits the sign gauge `(-1)^{|m|.choose 2}` for the
toggle by `v`.
-/
theorem signGauge_toggle {α : Type*} [DecidableEq α] (m v : Finset α)
    (hv : v.card = 4) :
    (-1 : ℤ) ^ ((m ∆ v).card.choose 2)
      = (-1 : ℤ) ^ (m.card.choose 2) * (-1 : ℤ) ^ (m ∩ v).card := by
  have h := even_choose_sum m v hv
  have h' : Even ((m ∆ v).card.choose 2 + (m.card.choose 2 + (m ∩ v).card)) := by
    simpa [add_assoc] using h
  rw [neg_one_pow_eq_of_even_add h', pow_add]

/-! ### Plaquette boundaries have four links -/

lemma plaqLinks_card [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (p : Plaquette Lx Ly) : (plaqLinks p).card = 4 := by
  have hx1 : p.1 + 1 ≠ p.1 := zmod_add_one_ne Lx hLx p.1
  have hy1 : p.2 + 1 ≠ p.2 := zmod_add_one_ne Ly hLy p.2
  have hx2 : p.1 ≠ p.1 + 1 := hx1.symm
  have hy2 : p.2 ≠ p.2 + 1 := hy1.symm
  have h1x : (1 : ZMod Lx) ≠ 0 := zmod_one_ne_zero Lx hLx
  have h1y : (1 : ZMod Ly) ≠ 0 := zmod_one_ne_zero Ly hLy
  simp [plaqLinks, Prod.ext_iff, hx1, hx2, hy1, hy2, h1x, h1y]

/-- The sign gauge for a lattice plaquette. -/
theorem signGauge_plaq_toggle [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (p : Plaquette Lx Ly) (m : Finset (Link Lx Ly)) :
    signGauge (m ∆ plaqLinks p)
      = signGauge m * (-1 : ℤ) ^ (m ∩ plaqLinks p).card := by
  unfold signGauge
  exact signGauge_toggle m (plaqLinks p) (plaqLinks_card hLx hLy p)


/-- The sign with which the plaquette toggle acts on a mask. -/
def toggleSign (p : Plaquette Lx Ly) (m : Finset (Link Lx Ly)) : ℤ :=
  (-1 : ℤ) ^ (m ∩ plaqLinks p).card

/-- The sign-gauge identity in terms of the toggle sign. -/
theorem signGauge_plaq_toggleSign [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx)
    (hLy : 2 ≤ Ly) (p : Plaquette Lx Ly) (m : Finset (Link Lx Ly)) :
    signGauge (toggle p m) = signGauge m * toggleSign p m := by
  unfold toggleSign signGauge toggle
  exact signGauge_toggle m (plaqLinks p) (plaqLinks_card hLx hLy p)

end YangMills
