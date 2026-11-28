module

public import LinePackings.Geometry.Circles.TwoIntervalCircles
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Between
import Mathlib.Topology.Algebra.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closing an original circle arc by its noncrossing straight chord

The original arc keeps its full real coordinate interval. The new closing
interval is the literal affine chord. Its open interior avoids the entire old
curve, which supplies every cross-piece fiber and the unique embedded circle.
-/

public section

namespace LinePackings

theorem existsUnique_prefix_chord_circle {p m : ℝ} (hm : 0 < m) (hmp : m < p)
    (c : AddCircle p → ℂ) (hc : Topology.IsClosedEmbedding c) (a : AddCircle p)
    (havoid : Disjoint (openSegment ℝ (c a) (c ((m : AddCircle p)+a))) (Set.range c)) :
    ∃! F : AddCircle (m+1) → ℂ, Topology.IsClosedEmbedding F ∧
      (∀ x ∈ Set.Icc 0 m, F (x : AddCircle (m+1)) = c ((x : AddCircle p)+a)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, F ((m+t : ℝ) : AddCircle (m+1)) =
        AffineMap.lineMap (c ((m : AddCircle p)+a)) (c a) t) ∧
      Set.range F = (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc 0 m ∪
        segment ℝ (c a) (c ((m : AddCircle p)+a)) := by
  have hp : 0 < p := hm.trans hmp
  let : Fact (0 < p) := ⟨hp⟩
  let f (x : ℝ) := c ((x : AddCircle p)+a)
  let g (x : ℝ) := AffineMap.lineMap (c ((m : AddCircle p)+a)) (c a) (x-m)
  have hfc : Continuous f := hc.continuous.comp ((AddCircle.continuous_mk' p).add continuous_const)
  have hgc : Continuous g := AffineMap.lineMap_continuous.comp (continuous_id.sub continuous_const)
  have hf0 : f 0 = c a := by
    change c ((0 : AddCircle p)+a) = c a
    rw [zero_add]
  have hfi : Set.InjOn f (Set.Icc 0 m) := by
    intro x hx y hy hxy
    have harg : (x : AddCircle p) = (y : AddCircle p) := add_right_cancel (hc.injective hxy)
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := p) (a := 0)
      ⟨hx.1,by simpa only [zero_add] using hx.2.trans_lt hmp⟩
      ⟨hy.1,by simpa only [zero_add] using hy.2.trans_lt hmp⟩).mp harg
  have hne : c ((m : AddCircle p)+a) ≠ c a := by
    intro h
    exact hm.ne' (hfi ⟨hm.le,le_rfl⟩ ⟨le_rfl,hm.le⟩ (h.trans hf0.symm))
  have hgi : Set.InjOn g (Set.Icc m (m+1)) := by
    intro x _ y _ hxy
    have ht : x-m = y-m := AffineMap.lineMap_injective ℝ hne hxy
    linarith only [ht]
  have hjoin : f m = g m := by
    change c ((m : AddCircle p)+a) = AffineMap.lineMap (c ((m : AddCircle p)+a)) (c a) (m-m)
    rw [sub_self,AffineMap.lineMap_apply_zero]
  have hgend : g (m+1) = c a := by
    change AffineMap.lineMap (c ((m : AddCircle p)+a)) (c a) (m+1-m) = c a
    rw [add_sub_cancel_left,AffineMap.lineMap_apply_one]
  have hend : f 0 = g (m+1) := hf0.trans hgend.symm
  have hcross : ∀ x ∈ Set.Icc 0 m, ∀ y ∈ Set.Icc m (m+1), f x = g y →
      (x = m ∧ y = m) ∨ (x = 0 ∧ y = m+1) := by
    intro x hx y hy heq
    have ht : y-m ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.1,by linarith only [hy.2]⟩
    by_cases ht0 : y-m = 0
    · have hym : y = m := sub_eq_zero.mp ht0
      have hgym : g y = f m := by
        change AffineMap.lineMap (c ((m : AddCircle p)+a)) (c a) (y-m) = c ((m : AddCircle p)+a)
        rw [ht0,AffineMap.lineMap_apply_zero]
      exact Or.inl ⟨hfi hx ⟨hm.le,le_rfl⟩ (heq.trans hgym),hym⟩
    · by_cases ht1 : y-m = 1
      · have hym : y = m+1 := by linarith only [ht1]
        have hgym : g y = f 0 := by rw [hym]; exact hend.symm
        exact Or.inr ⟨hfi hx ⟨le_rfl,hm.le⟩ (heq.trans hgym),hym⟩
      · have htopen : y-m ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩
        have hmem : g y ∈ openSegment ℝ (c a) (c ((m : AddCircle p)+a)) := by
          rw [openSegment_symm]
          exact lineMap_mem_openSegment (𝕜 := ℝ) _ _ htopen
        have hcurve : g y ∈ Set.range c := heq ▸ Set.mem_range_self ((x : AddCircle p)+a)
        exact False.elim (Set.disjoint_left.mp havoid hmem hcurve)
  obtain ⟨F,⟨hF,hleft,hright⟩,hunique⟩ := existsUnique_twoInterval_circle_embedding hm
    (lt_add_one m) f g hfc hgc hjoin hend hfi hgi hcross
  have hclose (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      F ((m+t : ℝ) : AddCircle (m+1)) =
        AffineMap.lineMap (c ((m : AddCircle p)+a)) (c a) t := by
    have h := hright (m+t) ⟨le_add_of_nonneg_right ht.1,add_le_add le_rfl ht.2⟩
    change F ((m+t : ℝ) : AddCircle (m+1)) =
      AffineMap.lineMap (c ((m : AddCircle p)+a)) (c a) (m+t-m) at h
    rw [add_sub_cancel_left] at h
    exact h
  have hgrange : g '' Set.Icc m (m+1) = segment ℝ (c a) (c ((m : AddCircle p)+a)) := by
    rw [segment_symm,segment_eq_image_lineMap]
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y-m,⟨sub_nonneg.mpr hy.1,by linarith only [hy.2]⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      refine ⟨m+t,⟨le_add_of_nonneg_right ht.1,add_le_add le_rfl ht.2⟩,?_⟩
      change AffineMap.lineMap (c ((m : AddCircle p)+a)) (c a) (m+t-m) = _
      rw [add_sub_cancel_left]
  have hrange := range_twoInterval_circle_values hm (lt_add_one m) f g F hleft hright
  rw [hgrange] at hrange
  refine ⟨F,⟨hF,hleft,hclose,hrange⟩,?_⟩
  intro G hG
  apply hunique G
  refine ⟨hG.1,hG.2.1,?_⟩
  intro x hx
  have ht : x-m ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.1,by linarith only [hx.2]⟩
  have h := hG.2.2.1 (x-m) ht
  have heq : m+(x-m) = x := by ring
  rw [heq] at h
  exact h

end LinePackings
