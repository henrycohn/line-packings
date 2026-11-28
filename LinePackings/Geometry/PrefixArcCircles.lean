module

public import LinePackings.Geometry.Circles.TwoIntervalCircles
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-! # Closing an original circle interval by an entire embedded arc

Both closed parameter intervals, their join, and the original closing seam
are retained. The new arc meets the old curve only at its prescribed ends.
The standard clamped extension is used only to apply the interval-gluing
theorem; every value on the resulting circle has its exact original clock.
-/

public section

namespace LinePackings

theorem existsUnique_prefix_arc_circle {E : Type*} [TopologicalSpace E] [T2Space E]
    {p m l : ℝ} (hm : 0 < m) (hmp : m < p) (hl : 0 < l)
    (c : AddCircle p → E) (hc : Topology.IsClosedEmbedding c) (a : AddCircle p)
    (B : unitInterval → E) (hB : Topology.IsClosedEmbedding B)
    (hB0 : B 0 = c ((m : AddCircle p)+a)) (hB1 : B 1 = c a)
    (havoid : ∀ t, t ≠ 0 → t ≠ 1 → B t ∉ Set.range c) :
    ∃! F : AddCircle (m+l) → E, Topology.IsClosedEmbedding F ∧
      (∀ x ∈ Set.Icc 0 m, F (x : AddCircle (m+l)) = c ((x : AddCircle p)+a)) ∧
      (∀ t : unitInterval, F ((m+l*(t : ℝ) : ℝ) : AddCircle (m+l)) = B t) ∧
      Set.range F = (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc 0 m ∪ Set.range B := by
  let : Fact (0 < p) := ⟨hm.trans hmp⟩
  let f (x : ℝ) := c ((x : AddCircle p)+a)
  let g (x : ℝ) := B (Set.projIcc 0 1 zero_le_one ((x-m)/l))
  have hfc : Continuous f := hc.continuous.comp ((AddCircle.continuous_mk' p).add continuous_const)
  have hgc : Continuous g := hB.continuous.comp (continuous_projIcc.comp
    ((continuous_id.sub continuous_const).div_const l))
  have hf0 : f 0 = c a := by
    change c ((0 : AddCircle p)+a) = c a
    rw [zero_add]
  have hfi : Set.InjOn f (Set.Icc 0 m) := by
    intro x hx y hy hxy
    have harg : (x : AddCircle p) = (y : AddCircle p) := add_right_cancel (hc.injective hxy)
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := p) (a := 0)
      ⟨hx.1,by simpa only [zero_add] using hx.2.trans_lt hmp⟩
      ⟨hy.1,by simpa only [zero_add] using hy.2.trans_lt hmp⟩).mp harg
  have hparam (t : unitInterval) : g (m+l*(t : ℝ)) = B t := by
    change B (Set.projIcc 0 1 zero_le_one ((m+l*(t : ℝ)-m)/l)) = B t
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hl.ne',Set.projIcc_val]
  have ht (x : ℝ) (hx : x ∈ Set.Icc m (m+l)) : (x-m)/l ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hl.le,(div_le_one hl).mpr (by linarith only [hx.2])⟩
  have hgy (x : ℝ) (hx : x ∈ Set.Icc m (m+l)) : g x = B ⟨(x-m)/l,ht x hx⟩ := by
    change B (Set.projIcc 0 1 zero_le_one ((x-m)/l)) = _
    rw [Set.projIcc_of_mem zero_le_one (ht x hx)]
  have hgm : g m = B 0 := by
    have h := hparam 0
    change g (m+l*0) = B 0 at h
    simpa only [mul_zero,add_zero] using h
  have hgend : g (m+l) = B 1 := by
    have h := hparam 1
    change g (m+l*1) = B 1 at h
    simpa only [mul_one] using h
  have hjoin : f m = g m := hB0.symm.trans hgm.symm
  have hend : f 0 = g (m+l) := hf0.trans (hB1.symm.trans hgend.symm)
  have hgi : Set.InjOn g (Set.Icc m (m+l)) := by
    intro x hx y hy hxy
    have h := congrArg Subtype.val (hB.injective ((hgy x hx).symm.trans (hxy.trans (hgy y hy))))
    have heq : x-m = y-m := (div_left_inj₀ hl.ne').mp h
    linarith only [heq]
  have hcross : ∀ x ∈ Set.Icc 0 m, ∀ y ∈ Set.Icc m (m+l), f x = g y →
      (x = m ∧ y = m) ∨ (x = 0 ∧ y = m+l) := by
    intro x hx y hy hxy
    let t : unitInterval := ⟨(y-m)/l,ht y hy⟩
    have hyt : g y = B t := hgy y hy
    by_cases ht0 : t = 0
    · have heq : f x = f m := hxy.trans (hyt.trans ((congrArg B ht0).trans hB0))
      have hz : (y-m)/l = 0 := congrArg Subtype.val ht0
      have hnum : y-m = 0 := (div_eq_zero_iff.mp hz).resolve_right hl.ne'
      exact Or.inl ⟨hfi hx ⟨hm.le,le_rfl⟩ heq,sub_eq_zero.mp hnum⟩
    · by_cases ht1 : t = 1
      · have heq : f x = f 0 := hxy.trans (hyt.trans ((congrArg B ht1).trans (hB1.trans hf0.symm)))
        have hz : (y-m)/l = 1 := congrArg Subtype.val ht1
        have hnum : y-m = l := (div_eq_one_iff_eq hl.ne').mp hz
        exact Or.inr ⟨hfi hx ⟨le_rfl,hm.le⟩ heq,by linarith only [hnum]⟩
      · exact False.elim (havoid t ht0 ht1 ((hxy.trans hyt) ▸ Set.mem_range_self ((x : AddCircle p)+a)))
  have hml : m < m+l := lt_add_of_pos_right m hl
  obtain ⟨F,⟨hF,hleft,hright⟩,hunique⟩ := existsUnique_twoInterval_circle_embedding
    hm hml f g hfc hgc hjoin hend hfi hgi hcross
  have hclose (t : unitInterval) : F ((m+l*(t : ℝ) : ℝ) : AddCircle (m+l)) = B t :=
    (hright _ ⟨le_add_of_nonneg_right (mul_nonneg hl.le t.property.1),by
      have h := mul_le_mul_of_nonneg_left t.property.2 hl.le
      linarith only [h]⟩).trans (hparam t)
  have hgrange : g '' Set.Icc m (m+l) = Set.range B := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨(x-m)/l,ht x hx⟩,(hgy x hx).symm⟩
    · rintro ⟨t,rfl⟩
      refine ⟨m+l*(t : ℝ),⟨le_add_of_nonneg_right (mul_nonneg hl.le t.property.1),?_⟩,hparam t⟩
      have h := mul_le_mul_of_nonneg_left t.property.2 hl.le
      linarith only [h]
  have hrange := range_twoInterval_circle_values hm hml f g F hleft hright
  rw [hgrange] at hrange
  refine ⟨F,⟨hF,hleft,hclose,hrange⟩,?_⟩
  intro G hG
  apply hunique G
  refine ⟨hG.1,hG.2.1,?_⟩
  intro x hx
  let t : unitInterval := ⟨(x-m)/l,ht x hx⟩
  have hxarg : m+l*((x-m)/l) = x := by
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hl.ne',add_sub_cancel]
  have h := hG.2.2.1 t
  change G ((m+l*((x-m)/l) : ℝ) : AddCircle (m+l)) = B t at h
  rw [hxarg] at h
  exact h.trans (hgy x hx).symm

end LinePackings
