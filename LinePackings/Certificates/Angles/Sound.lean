module

public import LinePackings.Certificates.Angles.Cos
public import LinePackings.Certificates.Angles.Kernel
public import LinePackings.Certificates.Angles.Statement
public import Mathlib.Data.Rat.Cast.Order

/-!
# The constants of the angle systems: the soundness of the tests

* `cos_pi_le`, `le_cos_pi`: bounds of `cos (π y)` by a partial sum of the series of the cosine at a point `q`
  next to `π y`, with the bounds of `π` of Mathlib and the monotonicity of the cosine on `[0, π]`.
* `cosH_sum`: the form of Horner of the tests is the partial sum of the series.
* `cosUB_sound`, `cosLB_sound`: the tests of the bounds of a cosine.
* `secB_sound`: the test of a secant, with bounds of its five cosines, gives `SecOk`.
* `parB_sound`: the test of a set of parameters, with bounds of its three cosines and with its secants, gives
  `ParOk`.
* `ParOk.angle`: the bounds of the angle of a triangle of the angle systems, for a coherence of the range.

-/

public section

namespace LinePackings.Certificates.Angles

open Real Finset LinePackings.Certificates.Map

/-! ## Bounds of the cosine at multiples of `π` -/

/-- An upper bound of `cos (π y)` for `0 ≤ y ≤ 1` from a point `q ≤ π y`. -/
theorem cos_pi_le {y q U : ℝ} (m : ℕ) (hq0 : 0 ≤ q) (hq : q ≤ 3.14159265358979323846 * y) (hy1 : y ≤ 1)
    (hU : 1 - ∑ i ∈ range (2 * m), (-1 : ℝ) ^ i * cosTerm q i ≤ U) : cos (π * y) ≤ U := by
  have hpi := Real.pi_gt_d20
  have hpi2 := Real.pi_lt_d2
  have hy0 : 0 ≤ y := by
    by_contra h
    have : (3.14159265358979323846 : ℝ) * y < 0 := mul_neg_of_pos_of_neg (by norm_num) (not_le.mp h)
    linarith
  have h1 : q ≤ π * y := hq.trans (mul_le_mul_of_nonneg_right hpi.le hy0)
  have h2 : π * y ≤ π := by
    have := mul_le_mul_of_nonneg_left hy1 Real.pi_pos.le
    linarith
  have h3 : q ^ 2 ≤ 12 := by
    have hq1 : q ≤ 3.15 := (h1.trans h2).trans hpi2.le
    have := mul_le_mul hq1 hq1 hq0 (by norm_num)
    rw [sq]
    norm_num at this ⊢
    linarith
  exact (Real.cos_le_cos_of_nonneg_of_le_pi hq0 h2 h1).trans ((cos_bracket h3 m).2.trans hU)

/-- A lower bound of `cos (π y)` for `0 ≤ y` from a point `q ≥ π y` with `q ≤ 3`. -/
theorem le_cos_pi {y q L : ℝ} (m : ℕ) (hy0 : 0 ≤ y) (hq : 3.14159265358979323847 * y ≤ q) (hq3 : q ≤ 3)
    (hL : L ≤ 1 - ∑ i ∈ range (2 * m + 1), (-1 : ℝ) ^ i * cosTerm q i) : L ≤ cos (π * y) := by
  have hpi := Real.pi_lt_d20
  have h1 : π * y ≤ q := (mul_le_mul_of_nonneg_right hpi.le hy0).trans hq
  have h0 : 0 ≤ π * y := mul_nonneg Real.pi_pos.le hy0
  have h2 : q ≤ π := hq3.trans Real.pi_gt_three.le
  have h3 : q ^ 2 ≤ 12 := by
    have := mul_le_mul hq3 hq3 (h0.trans h1) (by norm_num)
    rw [sq]
    norm_num at this ⊢
    linarith
  exact hL.trans ((cos_bracket h3 m).1.trans (Real.cos_le_cos_of_nonneg_of_le_pi h0 h2 h1))

/-- The inequality of a secant at a point, from bounds of the three cosines. -/
theorem sec_point {k : ℕ} (hk : 2 ≤ k) {x y Uy Uk Lx : ℝ} (hy : cos (π * y) ≤ Uy) (hkU : cos (π / (k : ℝ)) ≤ Uk)
    (hx : Lx ≤ cos (π * x)) (h : Uy < 1 - 4 * Uk ^ 2 * (1 - Lx)) :
    cos (π * y) < 1 - 4 * cos (π / (k : ℝ)) ^ 2 * (1 - cos (π * x)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 ≤ cos (π / (k : ℝ)) := by
    refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
    · have : 0 ≤ π / (k : ℝ) := div_nonneg Real.pi_pos.le (by linarith)
      linarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk2
  have h1 : cos (π / (k : ℝ)) ^ 2 ≤ Uk ^ 2 := pow_le_pow_left₀ hk0 hkU 2
  have h2 : 0 ≤ 1 - cos (π * x) := by linarith [Real.cos_le_one (π * x)]
  have h3 : 1 - cos (π * x) ≤ 1 - Lx := by linarith
  have h4 := mul_le_mul h1 h3 h2 (sq_nonneg Uk)
  linarith

/-- `c / (1 + c)` is less than `L` if `c ≤ r` and `r < L (1 + r)`. -/
theorem frac_lt {c r L : ℝ} (h0 : -1 < c) (hc : c ≤ r) (h : r < L * (1 + r)) : c / (1 + c) < L := by
  have h1 : 0 < 1 + c := by linarith
  have h2 : 0 < 1 + r := by linarith
  have h3 : c / (1 + c) ≤ r / (1 + r) := by
    rw [div_le_div_iff₀ h1 h2]
    nlinarith
  exact h3.trans_lt ((div_lt_iff₀ h2).mpr h)

/-- `L` is less than `c / (1 + c)` if `r ≤ c` and `L (1 + r) < r`. -/
theorem lt_frac {c r L : ℝ} (h0 : -1 < r) (hc : r ≤ c) (h : L * (1 + r) < r) : L < c / (1 + c) := by
  have h1 : 0 < 1 + c := by linarith
  have h2 : 0 < 1 + r := by linarith
  have h3 : r / (1 + r) ≤ c / (1 + c) := by
    rw [div_le_div_iff₀ h2 h1]
    nlinarith
  exact ((lt_div_iff₀ h2).mpr h).trans_le h3

/-! ## The form of Horner -/

/-- The term `i` of the sum that `cosH z j n` computes. -/
noncomputable def hTerm (z : ℝ) (j i : ℕ) : ℝ :=
  (-1) ^ i * z ^ (i + 1) * ((2 * j).factorial : ℝ) / ((2 * j + 2 * i + 2).factorial : ℝ)

theorem hTerm_zero (z : ℝ) (j : ℕ) : hTerm z j 0 = z / (((2 * j + 1) * (2 * j + 2) : ℕ) : ℝ) := by
  unfold hTerm
  have e : (2 * j + 2 * 0 + 2).factorial = (2 * j + 2) * ((2 * j + 1) * (2 * j).factorial) := by
    rw [show 2 * j + 2 * 0 + 2 = (2 * j + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  rw [e]
  have h : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem hTerm_succ (z : ℝ) (j i : ℕ) :
    hTerm z j (i + 1) = -(z / (((2 * j + 1) * (2 * j + 2) : ℕ) : ℝ)) * hTerm z (j + 1) i := by
  unfold hTerm
  have e1 : 2 * j + 2 * (i + 1) + 2 = 2 * (j + 1) + 2 * i + 2 := by ring
  have e2 : (2 * (j + 1)).factorial = (2 * j + 2) * ((2 * j + 1) * (2 * j).factorial) := by
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  rw [e1, e2]
  have h : ((2 * (j + 1) + 2 * i + 2).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem cosH_cast (z : ℚ) (n j : ℕ) : ((cosH z j n : ℚ) : ℝ) = ∑ i ∈ range n, hTerm (z : ℝ) j i := by
  induction n generalizing j with
  | zero => simp [cosH]
  | succ n ih =>
    rw [Finset.sum_range_succ', hTerm_zero]
    simp only [hTerm_succ]
    rw [← Finset.mul_sum, ← ih (j + 1)]
    simp only [cosH]
    push_cast
    ring

theorem hTerm_cos (q : ℝ) (i : ℕ) : hTerm (q ^ 2) 0 i = (-1) ^ i * cosTerm q i := by
  unfold hTerm cosTerm
  rw [← pow_mul, show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * 0 + 2 * i + 2 = 2 * i + 2 by ring,
    Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one, mul_div_assoc]

/-- The form of Horner of the tests is the partial sum of the series of `1 - cos q`. -/
theorem cosH_sum (q : ℚ) (n : ℕ) :
    ((cosH (q * q) 0 n : ℚ) : ℝ) = ∑ i ∈ range n, (-1 : ℝ) ^ i * cosTerm (q : ℝ) i := by
  rw [cosH_cast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hTerm_cos]
  congr 1
  push_cast
  ring

/-! ## The tests of the bounds of a cosine -/

theorem piLo_eq : (3.14159265358979323846 : ℝ) = (piLo : ℝ) / 10 ^ 20 := by
  unfold piLo
  norm_num

theorem piHi_eq : (3.14159265358979323847 : ℝ) = (piHi : ℝ) / 10 ^ 20 := by
  unfold piHi
  norm_num

/-- The test of an upper bound of `cos (π p / d)`. -/
theorem cosUB_sound {p d : ℕ} {q U : ℚ} {m : ℕ} (h : cosUB p d q U m = true) :
    cos (π * ((p : ℝ) / (d : ℝ))) ≤ (U : ℝ) := by
  simp only [cosUB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd, hpd⟩, hq0⟩, hq⟩, hU⟩ := h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
  have hq' : (q : ℝ) * ((d : ℝ) * 10 ^ 20) ≤ (piLo : ℝ) * p := by exact_mod_cast hq
  have hU' : 1 - ∑ i ∈ range (2 * m), (-1 : ℝ) ^ i * cosTerm (q : ℝ) i ≤ (U : ℝ) := by
    rw [← cosH_sum]
    exact_mod_cast hU
  refine cos_pi_le m hq0' ?_ ?_ hU'
  · rw [piLo_eq, div_mul_div_comm, le_div_iff₀ (by positivity)]
    have e : (q : ℝ) * (10 ^ 20 * (d : ℝ)) = (q : ℝ) * ((d : ℝ) * 10 ^ 20) := by ring
    rw [e]
    exact hq'
  · rw [div_le_one hd']
    exact_mod_cast hpd

/-- The test of an upper bound of `cos (π / k)`. -/
theorem cosUB_div_sound {k : ℕ} {q U : ℚ} {m : ℕ} (h : cosUB 1 k q U m = true) :
    cos (π / (k : ℝ)) ≤ (U : ℝ) := by
  have := cosUB_sound h
  rw [Nat.cast_one, ← div_eq_mul_one_div] at this
  exact this

/-- The test of a lower bound of `cos (π p / d)`. -/
theorem cosLB_sound {p d : ℕ} {q L : ℚ} {m : ℕ} (h : cosLB p d q L m = true) :
    (L : ℝ) ≤ cos (π * ((p : ℝ) / (d : ℝ))) := by
  simp only [cosLB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, hq⟩, hq3⟩, hL⟩ := h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq' : (piHi : ℝ) * p ≤ (q : ℝ) * ((d : ℝ) * 10 ^ 20) := by exact_mod_cast hq
  have hq3' : (q : ℝ) ≤ 3 := by exact_mod_cast hq3
  have hL' : (L : ℝ) ≤ 1 - ∑ i ∈ range (2 * m + 1), (-1 : ℝ) ^ i * cosTerm (q : ℝ) i := by
    rw [← cosH_sum]
    exact_mod_cast hL
  refine le_cos_pi m (by positivity) ?_ hq3' hL'
  rw [piHi_eq, div_mul_div_comm, div_le_iff₀ (by positivity)]
  have e : (q : ℝ) * (10 ^ 20 * (d : ℝ)) = (q : ℝ) * ((d : ℝ) * 10 ^ 20) := by ring
  rw [e]
  exact hq'

/-! ## The tests of a secant and of a set of parameters -/

/-- The test of a secant, with bounds of its five cosines, gives `SecOk`. -/
theorem secB_sound {ln ld hn hd : ℕ} {e : Sec} {an ad bn bd xn xd : ℕ} {Uyl Uyr Uk Llo Lx : ℚ}
    (h : secB ln ld hn hd e an ad bn bd xn xd Uyl Uyr Uk Llo Lx = true)
    (hyl : cos (π * ((an : ℝ) / (ad : ℝ))) ≤ (Uyl : ℝ)) (hyr : cos (π * ((bn : ℝ) / (bd : ℝ))) ≤ (Uyr : ℝ))
    (hk : cos (π / (e.k : ℝ)) ≤ (Uk : ℝ)) (hlo : (Llo : ℝ) ≤ cos (π * ((ln : ℝ) / (ld : ℝ))))
    (hx : (Lx : ℝ) ≤ cos (π * ((xn : ℝ) / (xd : ℝ)))) :
    SecOk ((ln : ℝ) / (ld : ℝ)) ((hn : ℝ) / (hd : ℝ)) e ((an : ℝ) / (ad : ℝ)) ((bn : ℝ) / (bd : ℝ))
      ((xn : ℝ) / (xd : ℝ)) := by
  simp only [secB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have g3 := (Rat.cast_lt (K := ℝ)).mpr h3
  have g4 := (Rat.cast_le (K := ℝ)).mpr h4
  have g5 := (Rat.cast_lt (K := ℝ)).mpr h5
  have g6 := (Rat.cast_lt (K := ℝ)).mpr h6
  have g7 := (Rat.cast_le (K := ℝ)).mpr h7
  have g8 := congrArg (Rat.cast : ℚ → ℝ) h8
  have g9 := congrArg (Rat.cast : ℚ → ℝ) h9
  have g10 := (Rat.cast_lt (K := ℝ)).mpr h10
  have g11 := (Rat.cast_lt (K := ℝ)).mpr h11
  push_cast at g3 g4 g5 g6 g7 g8 g9 g10 g11
  rw [← sq] at g10 g11
  have g9' : (e.Ip : ℝ) - (e.In : ℝ) = (e.L : ℝ) * ((an : ℝ) / ad) - (e.S : ℝ) * ((ln : ℝ) / ld) := by
    linarith
  exact ⟨h1, ⟨g3, g4⟩, ⟨g5, g6, g7⟩, g8, g9', sec_point h2 hyl hk hlo g10, sec_point h2 hyr hk hx g11⟩

/-- The test of a set of parameters, with bounds of its three cosines and with its secants, gives `ParOk` for
every upper end `cHi ≤ r` of the range of the coherence. -/
theorem parB_sound {P : Par} {cLo r Llo Uhi Uhi2 : ℚ} (h : parB P cLo r Llo Uhi Uhi2 = true) {cLo' cHi : ℝ}
    (hcl : (cLo : ℝ) = cLo') (h0 : -1 < cHi) (hr : cHi ≤ (r : ℝ))
    (hlo : (Llo : ℝ) ≤ cos (π * ((P.loN : ℝ) / (P.loD : ℝ))))
    (hhi : cos (π * ((P.hiN : ℝ) / (P.hiD : ℝ))) ≤ (Uhi : ℝ))
    (hhi2 : cos (π * ((P.hi2N : ℝ) / (P.hi2D : ℝ))) ≤ (Uhi2 : ℝ))
    (hs : ∀ e ∈ P.secs, ∃ yl yr x1 : ℝ, SecOk ((P.loN : ℝ) / (P.loD : ℝ)) ((P.hiN : ℝ) / (P.hiD : ℝ)) e yl yr x1 ∧
      3 ≤ e.k ∧ ((P.hi2N / P.hi2D : ℝ) ≤ x1 ∨ yr = 1)) :
    ParOk P cLo' cHi := by
  subst hcl
  simp only [parB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  have g5 := (Rat.cast_lt (K := ℝ)).mpr h5
  have g6 := (Rat.cast_lt (K := ℝ)).mpr h6
  have g7 := (Rat.cast_le (K := ℝ)).mpr h7
  have g8 := (Rat.cast_lt (K := ℝ)).mpr h8
  have g9 := (Rat.cast_lt (K := ℝ)).mpr h9
  have g10 := (Rat.cast_lt (K := ℝ)).mpr h10
  have g11 := (Rat.cast_lt (K := ℝ)).mpr h11
  have g12 := (Rat.cast_lt (K := ℝ)).mpr h12
  have g13 := (Rat.cast_lt (K := ℝ)).mpr h13
  have g14 : (P.D : ℝ) < P.C := by exact_mod_cast h14
  have g15 := (Rat.cast_lt (K := ℝ)).mpr h15
  push_cast at g5 g6 g7 g8 g9 g10 g11 g12 g13 g15
  have c1 : (0 : ℝ) < 1 + cLo := by linarith
  refine ⟨⟨h1, h2, h3, h4⟩, ⟨g5, g6, g7, g8⟩, (frac_lt h0 hr g11).trans_le hlo,
    hhi.trans_lt ((lt_div_iff₀ c1).mpr g12), hhi2.trans_lt ((lt_div_iff₀ c1).mpr g13), ⟨g14, ?_⟩, hs⟩
  have hC : (0 : ℝ) ≤ (P.C : ℝ) * P.C := mul_self_nonneg _
  have := mul_le_mul_of_nonneg_left (by linarith : 1 + cHi ≤ 1 + (r : ℝ)) hC
  rw [sq, sq]
  linarith

/-! ## The bounds of the angle of a triangle -/

/-- If the angle `π a` of a triangle belongs to a coherence `c` of the range, `cos (π a) = c / (1 + c)`, then `a`
satisfies the three bounds of the angle system with the parameters `P`, strictly. -/
theorem ParOk.angle {P : Par} {cLo cHi : ℝ} (h : ParOk P cLo cHi) (h0 : -1 < cLo) {c a : ℝ} (hc : cLo ≤ c)
    (hc' : c ≤ cHi) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hcos : cos (π * a) = c / (1 + c)) (s : Bool) :
    Le s (P.loN : ℝ) (P.loD * a) ∧ Le s (P.hiD * a) (P.hiN : ℝ) ∧ Le s (P.hi2D * a) (P.hi2N : ℝ) := by
  obtain ⟨p1, p2, p3, -⟩ := h.pos
  obtain ⟨r1, r2, r3, r4⟩ := h.rng
  have hl : (0 : ℝ) < P.loD := by exact_mod_cast p1
  have hh : (0 : ℝ) < P.hiD := by exact_mod_cast p2
  have hh2 : (0 : ℝ) < P.hi2D := by exact_mod_cast p3
  have hpi := Real.pi_pos
  have c1 : 0 < 1 + c := by linarith
  have c2 : 0 < 1 + cHi := by linarith
  have c3 : 0 < 1 + cLo := by linarith
  -- the cosine of `π a` lies strictly between the cosines at the bounds
  have e1 : cos (π * a) < cos (π * (P.loN / P.loD)) := by
    rw [hcos]
    refine lt_of_le_of_lt ?_ h.lo
    rw [div_le_div_iff₀ c1 c2]
    nlinarith
  have e2 : cos (π * (P.hiN / P.hiD)) < cos (π * a) := by
    rw [hcos]
    refine lt_of_lt_of_le h.hi ?_
    rw [div_le_div_iff₀ c3 c1]
    nlinarith
  have e3 : cos (π * (P.hi2N / P.hi2D)) < cos (π * a) := by
    rw [hcos]
    refine lt_of_lt_of_le h.hi2 ?_
    rw [div_le_div_iff₀ c3 c1]
    nlinarith
  have a1 : (P.loN / P.loD : ℝ) < a := by
    by_contra hn
    have hle : π * a ≤ π * (P.loN / P.loD) := mul_le_mul_of_nonneg_left (not_lt.mp hn) hpi.le
    have hpl : π * (P.loN / P.loD : ℝ) ≤ π := by
      have : (P.loN / P.loD : ℝ) ≤ 1 := by linarith
      have := mul_le_mul_of_nonneg_left this hpi.le
      linarith
    have := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hpi.le ha0) hpl hle
    linarith
  have upper : ∀ b : ℝ, 0 ≤ b → cos (π * b) < cos (π * a) → a < b := by
    intro b hb hlt
    by_contra hn
    have hle : π * b ≤ π * a := mul_le_mul_of_nonneg_left (not_lt.mp hn) hpi.le
    have hpa : π * a ≤ π := by
      have := mul_le_mul_of_nonneg_left ha1 hpi.le
      linarith
    have := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hpi.le hb) hpa hle
    linarith
  have a2 : a < (P.hiN / P.hiD : ℝ) := upper _ (by linarith) e2
  have a3 : a < (P.hi2N / P.hi2D : ℝ) := upper _ (by linarith) e3
  have b1 : (P.loN : ℝ) < P.loD * a := by
    have := (div_lt_iff₀ hl).mp a1
    linarith
  have b2 : (P.hiD : ℝ) * a < P.hiN := by
    have := (lt_div_iff₀ hh).mp a2
    linarith
  have b3 : (P.hi2D : ℝ) * a < P.hi2N := by
    have := (lt_div_iff₀ hh2).mp a3
    linarith
  exact ⟨⟨b1.le, fun _ => b1⟩, ⟨b2.le, fun _ => b2⟩, ⟨b3.le, fun _ => b3⟩⟩

end LinePackings.Certificates.Angles
