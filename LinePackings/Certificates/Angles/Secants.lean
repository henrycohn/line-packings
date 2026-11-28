module

public import LinePackings.Certificates.Angles.RegularPolygon
public import LinePackings.Certificates.Angles.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interpolation and continuation of the angle-table chords -/

public section
namespace LinePackings.Certificates.Angles
open Set Real LinePackings LinePackings.Certificates.Map

private theorem convex_lt_line {f : ℝ → ℝ} {l r x m b : ℝ}
    (hx : x ∈ Icc l r) (hf : ConvexOn ℝ (Icc l r) f)
    (hm : 0 ≤ m) (hl : f l < m*l+b) (hr : f r < m*r+b) : f x < m*x+b := by
  let line (t : ℝ) := m*t+b
  have hc : ConcaveOn ℝ (Icc l r) line :=
    ((concaveOn_id (convex_Icc l r)).smul hm).add_const b
  have h := (hf.sub hc).le_on_segment (left_mem_Icc.mpr (hx.1.trans hx.2))
    (right_mem_Icc.mpr (hx.1.trans hx.2)) (Icc_subset_segment hx)
  exact sub_neg.mp (h.trans_lt (max_lt (sub_neg.mpr hl) (sub_neg.mpr hr)))

private theorem angle_lt_of_endpoint {A x y : ℝ} (hA : 0 ≤ A)
    (hy : 0 ≤ y) (hyπ : y ≤ π) (hc : cos y < regularAngleCos A x) :
    regularAngle A x < y := by
  have hu : regularAngleCos A x ≤ 1 := sub_le_self _ (mul_nonneg hA (sub_nonneg.mpr (cos_le_one x)))
  calc
    _ < arccos (cos y) := arccos_lt_arccos (neg_one_le_cos _) hc hu
    _ = _ := arccos_cos hy hyπ

/-- The secant bounds the regular polygon angle at every allowed triangle
angle, even if its last interpolation point precedes the allowed upper bound. -/
theorem ParOk.regularAngle_lt {P : Par} {cLo cHi a : ℝ} (hp : ParOk P cLo cHi)
    {e : Sec} (he : e ∈ P.secs) (ha : (P.loN : ℝ) / P.loD ≤ a)
    (ha' : a ≤ (P.hi2N : ℝ) / P.hi2D) :
    (e.L : ℝ) * (regularAngle (4*cos (π/(e.k : ℝ))^2) (π*a) / π) + e.In <
      e.S*a + e.Ip := by
  obtain ⟨yl,yr,u,h,hk,cover⟩ := hp.secs e he
  let l : ℝ := P.loN / P.loD
  let A := 4*cos (π/(e.k : ℝ))^2
  let m : ℝ := e.S / e.L
  let b : ℝ := π*((e.Ip : ℝ)-e.In)/e.L
  have hL : (0 : ℝ) < e.L := by exact_mod_cast h.pos
  have hm : 0 ≤ m := div_nonneg (Nat.cast_nonneg _) hL.le
  have lower : 0 < l := lt_trans (by norm_num) hp.rng.1
  have upper : u ≤ 1 := h.dom.2.trans (hp.rng.2.2.2.le.trans (by norm_num))
  have a_le (t : ℝ) (ht : t ≤ 1) : π*t ≤ π := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht pi_pos.le
  have hpi_pos := Real.pi_pos
  have hA : 1 ≤ A := by
    have hden : (3 : ℝ) ≤ e.k := by exact_mod_cast hk
    have hs : 0 ≤ π/(e.k : ℝ) := by positivity
    have hc := cos_le_cos_of_nonneg_of_le_pi hs (show π/3 ≤ π by linarith)
      (div_le_div_of_nonneg_left hpi_pos.le (by norm_num : 0 < (3:ℝ)) hden)
    rw [cos_pi_div_three] at hc
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hc 2
    dsimp only [A]
    linarith only [hsq]
  have leftLine : m*(π*l)+b = π*yl := by
    dsimp only [m,b]
    field_simp [hL.ne']
    linear_combination h.inter
  have rightLine : m*(π*u)+b = π*yr := by
    dsimp only [m,b]
    field_simp [hL.ne']
    linear_combination h.inter + h.slope
  have hbound : regularAngle A (π*a) < m*(π*a)+b := by
    rcases le_or_gt a u with hau | hua
    · have hdom : -1 < regularAngleCos A (π*u) := (neg_one_le_cos _).trans_lt h.right
      refine convex_lt_line ⟨mul_le_mul_of_nonneg_left ha hpi_pos.le,
        mul_le_mul_of_nonneg_left hau hpi_pos.le⟩
        (convexOn_regularAngle hA (mul_pos hpi_pos lower) (a_le u upper) hdom) hm ?_ ?_
      · rw [leftLine]
        exact angle_lt_of_endpoint (zero_le_one.trans hA) (mul_nonneg hpi_pos.le h.rng.1.le)
          (a_le _ (h.rng.2.1.le.trans h.rng.2.2)) h.left
      · rw [rightLine]
        exact angle_lt_of_endpoint (zero_le_one.trans hA)
          (mul_nonneg hpi_pos.le (h.rng.1.trans h.rng.2.1).le) (a_le _ h.rng.2.2) h.right
    · obtain hovershoot | hyr := cover
      · exact False.elim (hua.not_ge (ha'.trans hovershoot))
      · have hS : (0 : ℝ) < e.S := by
          apply pos_of_mul_pos_left (b := u-l) _ (sub_nonneg.mpr h.dom.1.le)
          rw [h.slope]
          exact mul_pos hL (sub_pos.mpr h.rng.2.1)
        have hinc := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hua hpi_pos) (div_pos hS hL)
        have hh : π < m*(π*a)+b := by
          rw [hyr,mul_one] at rightLine
          linarith only [rightLine,hinc]
        exact (arccos_le_pi _).trans_lt hh
  have heq : (e.L : ℝ)*(m*(π*a)+b) = (e.S*a+e.Ip-e.In)*π := by
    dsimp only [m,b]
    field_simp [hL.ne']
    ring
  have hprod := mul_lt_mul_of_pos_left hbound hL
  rw [heq] at hprod
  have hs : (e.L : ℝ)*(regularAngle A (π*a)/π) < e.S*a+e.Ip-e.In := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hpi_pos).mpr hprod
  linarith only [hs]

end LinePackings.Certificates.Angles
