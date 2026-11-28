module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Literal half-open horizontal-ray crossings

An edge contributes when the height lies between its endpoint heights,
including the lower endpoint and excluding the upper endpoint, and its
intersection with that horizontal line lies strictly to the right.
Horizontal edges contribute zero. The formulas are defined on the whole
plane; no separation, filled region or triangulation is an input.
-/

public section

namespace LinePackings

/-- The affine interpolation formula for the abscissa at height `y`. -/
@[expose] noncomputable def rayAbscissa (a b : ℂ) (y : ℝ) : ℝ :=
  a.re+(y-a.im)*((b.re-a.re)/(b.im-a.im))

/-- The endpoint lies strictly above the horizontal line through `z`. -/
@[expose] noncomputable def rayAbove (a z : ℂ) : ZMod 2 :=
  if z.im < a.im then 1 else 0

/-- Strict comparison with the algebraic abscissa formula. Crossing counts
use this comparison only when the endpoint heights straddle the query height. -/
@[expose] noncomputable def rayRight (a b z : ℂ) : ZMod 2 :=
  if z.re < rayAbscissa a b z.im then 1 else 0

/-- The half-open crossing indicator, with values in `ZMod 2`. -/
@[expose] noncomputable def edgeRayParity (a b z : ℂ) : ZMod 2 :=
  (rayAbove a z+rayAbove b z)*rayRight a b z

theorem zmod_two_add_self (x : ZMod 2) : x+x = 0 := by
  calc
    x+x = -x+x := congrArg (fun y => y+x) (ZMod.neg_eq_self_mod_two x).symm
    _ = 0 := neg_add_cancel x

theorem rayAbscissa_left (a b : ℂ) : rayAbscissa a b a.im = a.re := by
  rw [rayAbscissa,sub_self,zero_mul,add_zero]

theorem rayAbscissa_right (a b : ℂ) (h : a.im ≠ b.im) :
    rayAbscissa a b b.im = b.re := by
  unfold rayAbscissa
  field_simp [sub_ne_zero.mpr h.symm]
  ring

theorem rayAbscissa_symm (a b : ℂ) (h : a.im ≠ b.im) (y : ℝ) :
    rayAbscissa a b y = rayAbscissa b a y := by
  unfold rayAbscissa
  field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr h.symm]
  ring

theorem rayAbove_add (a b z : ℂ) :
    rayAbove a z+rayAbove b z =
      if (a.im ≤ z.im ∧ z.im < b.im) ∨ (b.im ≤ z.im ∧ z.im < a.im)
      then 1 else 0 := by
  by_cases ha : z.im < a.im <;> by_cases hb : z.im < b.im
  · rw [rayAbove,rayAbove,ite_eq_left ha,ite_eq_left hb]
    simp only [not_le.mpr ha,not_le.mpr hb,false_and,false_or,ite_false]
    exact zmod_two_add_self 1
  · rw [rayAbove,rayAbove,ite_eq_left ha,ite_eq_right hb,
      ite_eq_left (Or.inr ⟨le_of_not_gt hb,ha⟩),add_zero]
  · rw [rayAbove,rayAbove,ite_eq_right ha,ite_eq_left hb,
      ite_eq_left (Or.inl ⟨le_of_not_gt ha,hb⟩),zero_add]
  · rw [rayAbove,rayAbove,ite_eq_right ha,ite_eq_right hb]
    simp only [ha,hb,and_false,false_or,ite_false,add_zero]

theorem edgeRayParity_eq_ite (a b z : ℂ) :
    edgeRayParity a b z =
      if ((a.im ≤ z.im ∧ z.im < b.im) ∨ (b.im ≤ z.im ∧ z.im < a.im)) ∧
        z.re < rayAbscissa a b z.im then 1 else 0 := by
  rw [edgeRayParity,rayAbove_add,rayRight]
  by_cases hh : (a.im ≤ z.im ∧ z.im < b.im) ∨ (b.im ≤ z.im ∧ z.im < a.im)
  · rw [ite_eq_left hh,one_mul]
    by_cases hr : z.re < rayAbscissa a b z.im
    · rw [ite_eq_left hr,ite_eq_left ⟨hh,hr⟩]
    · rw [ite_eq_right hr,ite_eq_right (fun h => hr h.2)]
  · rw [ite_eq_right hh,zero_mul,ite_eq_right (fun h => hh h.1)]

theorem edgeRayParity_horizontal (a b z : ℂ) (h : a.im = b.im) :
    edgeRayParity a b z = 0 := by
  unfold edgeRayParity rayAbove
  rw [h]
  rw [zmod_two_add_self,zero_mul]

theorem edgeRayParity_symm (a b z : ℂ) :
    edgeRayParity a b z = edgeRayParity b a z := by
  by_cases h : a.im = b.im
  · rw [edgeRayParity_horizontal a b z h,edgeRayParity_horizontal b a z h.symm]
  · rw [edgeRayParity,edgeRayParity,add_comm (rayAbove a z),rayRight,
      rayAbscissa_symm a b h,rayRight]

theorem rayAbscissa_lineMap (a b : ℂ) (h : a.im ≠ b.im) (t : ℝ) :
    rayAbscissa a b (AffineMap.lineMap a b t).im = (AffineMap.lineMap a b t).re := by
  simp only [rayAbscissa,AffineMap.lineMap_apply_module,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  field_simp [sub_ne_zero.mpr h.symm]
  ring

theorem mem_segment_of_rayAbscissa_eq {a b z : ℂ} (h : a.im ≠ b.im)
    (hy : min a.im b.im ≤ z.im ∧ z.im ≤ max a.im b.im)
    (hx : rayAbscissa a b z.im = z.re) : z ∈ segment ℝ a b := by
  let t := (z.im-a.im)/(b.im-a.im)
  have ht : 0 ≤ t ∧ t ≤ 1 := by
    rcases lt_or_gt_of_ne h with hab | hba
    · rw [min_eq_left hab.le,max_eq_right hab.le] at hy
      exact ⟨div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hab).le,
        (div_le_one (sub_pos.mpr hab)).mpr (by linarith only [hy.2])⟩
    · rw [min_eq_right hba.le,max_eq_left hba.le] at hy
      exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hy.2) (sub_neg.mpr hba).le,
        (div_le_one_of_neg (sub_neg.mpr hba)).mpr (by linarith only [hy.1])⟩
  have hval : AffineMap.lineMap a b t = z := by
    apply Complex.ext
    · rw [← rayAbscissa_lineMap a b h t]
      have him : (AffineMap.lineMap a b t).im = z.im := by
        simp only [AffineMap.lineMap_apply_module,Complex.add_im,Complex.smul_im,smul_eq_mul]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h.symm]
        ring
      rw [him,hx]
    · simp only [AffineMap.lineMap_apply_module,Complex.add_im,Complex.smul_im,smul_eq_mul]
      dsimp [t]
      field_simp [sub_ne_zero.mpr h.symm]
      ring
  exact hval ▸ lineMap_mem_segment ℝ a b ht


theorem rayAbscissa_eq_re_of_mem_segment {a b z : ℂ} (h : a.im ≠ b.im)
    (hz : z ∈ segment ℝ a b) : rayAbscissa a b z.im = z.re := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t,_,rfl⟩ := hz
  exact rayAbscissa_lineMap a b h t

theorem edgeRayParity_eq_one_iff (a b z : ℂ) :
    edgeRayParity a b z = 1 ↔
      ((a.im ≤ z.im ∧ z.im < b.im) ∨ (b.im ≤ z.im ∧ z.im < a.im)) ∧
      ∃ w ∈ segment ℝ a b, z.re < w.re ∧ w.im = z.im := by
  rw [edgeRayParity_eq_ite]
  have hheight : ((a.im ≤ z.im ∧ z.im < b.im) ∨
      (b.im ≤ z.im ∧ z.im < a.im)) → a.im ≠ b.im := by
    rintro (hh | hh) heq
    · exact (not_lt_of_ge hh.1) (hh.2.trans_eq heq.symm)
    · exact (not_lt_of_ge hh.1) (hh.2.trans_eq heq)
  constructor
  · intro hval
    have hh : ((a.im ≤ z.im ∧ z.im < b.im) ∨
        (b.im ≤ z.im ∧ z.im < a.im)) ∧ z.re < rayAbscissa a b z.im := by
      by_contra hnot
      rw [ite_eq_right hnot] at hval
      exact zero_ne_one hval
    refine ⟨hh.1,⟨⟨rayAbscissa a b z.im,z.im⟩,?_,hh.2,rfl⟩⟩
    apply mem_segment_of_rayAbscissa_eq (hheight hh.1) _ rfl
    rcases hh.1 with hs | hs
    · exact ⟨(min_le_left _ _).trans hs.1,hs.2.le.trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans hs.1,hs.2.le.trans (le_max_left _ _)⟩
  · rintro ⟨hh,w,hw,hr,hy⟩
    have hx := rayAbscissa_eq_re_of_mem_segment (hheight hh) hw
    rw [hy] at hx
    exact ite_eq_left ⟨hh,hr.trans_eq hx.symm⟩


theorem rayAbscissa_bounds {a b : ℂ} (h : a.im ≠ b.im) {y : ℝ}
    (hy : min a.im b.im ≤ y ∧ y ≤ max a.im b.im) :
    min a.re b.re ≤ rayAbscissa a b y ∧ rayAbscissa a b y ≤ max a.re b.re := by
  have hw : (⟨rayAbscissa a b y,y⟩ : ℂ) ∈ segment ℝ a b :=
    mem_segment_of_rayAbscissa_eq h hy rfl
  have hm := ((mem_segment_iff_wbtw.mp hw).map Complex.reLm.toAffineMap).mem_segment
  exact segment_subset_uIcc (𝕜 := ℝ) a.re b.re hm

theorem ray_height_bounds {a b z : ℂ}
    (h : rayAbove a z+rayAbove b z ≠ 0) :
    a.im ≠ b.im ∧ min a.im b.im ≤ z.im ∧ z.im ≤ max a.im b.im := by
  have hh : (a.im ≤ z.im ∧ z.im < b.im) ∨ (b.im ≤ z.im ∧ z.im < a.im) := by
    by_contra hnot
    exact h ((rayAbove_add a b z).trans (ite_eq_right hnot))
  have hab : a.im ≠ b.im := by
    intro heq
    exact h (by rw [rayAbove,rayAbove,heq,zmod_two_add_self])
  refine ⟨hab,?_⟩
  rcases hh with hs | hs
  · exact ⟨(min_le_left _ _).trans hs.1,hs.2.le.trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans hs.1,hs.2.le.trans (le_max_left _ _)⟩

theorem edgeRayParity_eq_zero_of_re_ge (a b z : ℂ)
    (ha : a.re ≤ z.re) (hb : b.re ≤ z.re) : edgeRayParity a b z = 0 := by
  by_cases hc : rayAbove a z+rayAbove b z = 0
  · rw [edgeRayParity,hc,zero_mul]
  · obtain ⟨hab,hy⟩ := ray_height_bounds hc
    have hx := (rayAbscissa_bounds hab hy).2.trans (max_le ha hb)
    rw [edgeRayParity,rayRight,ite_eq_right (not_lt.mpr hx),mul_zero]

theorem edgeRayParity_eq_height_of_re_lt (a b z : ℂ)
    (ha : z.re < a.re) (hb : z.re < b.re) :
    edgeRayParity a b z = rayAbove a z+rayAbove b z := by
  by_cases hc : rayAbove a z+rayAbove b z = 0
  · rw [edgeRayParity,hc,zero_mul]
  · obtain ⟨hab,hy⟩ := ray_height_bounds hc
    have hx := (lt_min ha hb).trans_le (rayAbscissa_bounds hab hy).1
    rw [edgeRayParity,rayRight,ite_eq_left hx,mul_one]

end LinePackings
