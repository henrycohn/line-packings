module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # The two protected sides of a polygon corner form a visibility barrier

In standard affine triangle coordinates, an edge through a point with both
coordinates positive cannot leave the quadrant towards a lower-height
endpoint without meeting one of the two corner sides. A scalar intermediate
value theorem detects the first crossing; no curve separation is assumed.
-/

public section

namespace LinePackings

theorem openSegment_subsegment_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v z : E} (hz : z ∈ openSegment ℝ u v) :
    openSegment ℝ z u ⊆ openSegment ℝ u v := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  rintro _ ⟨c,d,hc,hd,hcd,rfl⟩
  refine ⟨c*a+d,c*b,add_pos (mul_pos hc ha) hd,mul_pos hc hb,?_,?_⟩
  · calc
      c*a+d+c*b = c*(a+b)+d := by ring
      _ = 1 := by rw [hab,mul_one,hcd]
  · module

theorem mem_horizontal_corner_segment_iff (w : ℝ × ℝ) :
    w ∈ segment ℝ (0,0) (1,0) ↔ 0 ≤ w.1 ∧ w.1 ≤ 1 ∧ w.2 = 0 := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,heq⟩
    have hx : b = w.1 := by simpa only [Prod.smul_fst,Prod.fst_add,smul_eq_mul,mul_zero,mul_one,zero_add] using congrArg Prod.fst heq
    have hy : (0 : ℝ) = w.2 := by simpa only [Prod.smul_snd,Prod.snd_add,smul_eq_mul,mul_zero,zero_add] using congrArg Prod.snd heq
    exact ⟨hx ▸ hb,hx ▸ (by linarith only [ha,hab]),hy.symm⟩
  · rintro ⟨hx0,hx1,hy⟩
    refine ⟨1-w.1,w.1,sub_nonneg.mpr hx1,hx0,by ring,?_⟩
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.fst_add,smul_eq_mul,mul_zero,mul_one,zero_add]
    · simpa only [Prod.smul_snd,Prod.snd_add,smul_eq_mul,mul_zero,zero_add] using hy.symm

theorem mem_vertical_corner_segment_iff (w : ℝ × ℝ) :
    w ∈ segment ℝ (0,0) (0,1) ↔ 0 ≤ w.2 ∧ w.2 ≤ 1 ∧ w.1 = 0 := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,heq⟩
    have hy : b = w.2 := by simpa only [Prod.smul_snd,Prod.snd_add,smul_eq_mul,mul_zero,mul_one,zero_add] using congrArg Prod.snd heq
    have hx : (0 : ℝ) = w.1 := by simpa only [Prod.smul_fst,Prod.fst_add,smul_eq_mul,mul_zero,zero_add] using congrArg Prod.fst heq
    exact ⟨hy ▸ hb,hy ▸ (by linarith only [ha,hab]),hx.symm⟩
  · rintro ⟨hy0,hy1,hx⟩
    refine ⟨1-w.2,w.2,sub_nonneg.mpr hy1,hy0,by ring,?_⟩
    apply Prod.ext
    · simpa only [Prod.smul_fst,Prod.fst_add,smul_eq_mul,mul_zero,zero_add] using hx.symm
    · simp only [Prod.smul_snd,Prod.snd_add,smul_eq_mul,mul_zero,mul_one,zero_add]

theorem nonneg_endpoint_of_avoids_corner_sides {u v z : ℝ × ℝ}
    (hzx : 0 < z.1) (hzy : 0 < z.2) (hzsum : z.1+z.2 ≤ 1)
    (hz : z ∈ openSegment ℝ u v)
    (havoid : Disjoint (openSegment ℝ u v)
      (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)))
    (hu : u.1+u.2 ≤ z.1+z.2) : 0 ≤ u.1 ∧ 0 ≤ u.2 := by
  by_contra hnot
  have humin : min u.1 u.2 < 0 := lt_of_not_ge (fun h => hnot (le_min_iff.mp h))
  let l (t : ℝ) : ℝ × ℝ := (1-t) • z+t • u
  let f (t : ℝ) : ℝ := min (l t).1 (l t).2
  have hl : Continuous l := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have hf : Continuous f := hl.fst.min hl.snd
  have hf0 : 0 < f 0 := by
    simpa only [f,l,sub_zero,one_smul,zero_smul,add_zero] using lt_min hzx hzy
  have hf1 : f 1 < 0 := by
    simpa only [f,l,sub_self,zero_smul,one_smul,zero_add] using humin
  obtain ⟨t,ht,htf⟩ := intermediate_value_Ioo' (show (0 : ℝ) ≤ 1 from zero_le_one)
    hf.continuousOn ⟨hf1,hf0⟩
  let w := l t
  have hw : w ∈ openSegment ℝ z u :=
    ⟨1-t,t,sub_pos.mpr ht.2,ht.1,by ring,rfl⟩
  have hwedge : w ∈ openSegment ℝ u v := openSegment_subsegment_left hz hw
  have hwmin : min w.1 w.2 = 0 := htf
  have hwnonneg : 0 ≤ w.1 ∧ 0 ≤ w.2 := le_min_iff.mp (by rw [hwmin])
  have hwsum : w.1+w.2 ≤ 1 := by
    calc
      w.1+w.2 = (1-t)*(z.1+z.2)+t*(u.1+u.2) := by change (1-t)*z.1+t*u.1+((1-t)*z.2+t*u.2) = _; ring
      _ ≤ (1-t)*(z.1+z.2)+t*(z.1+z.2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hu ht.1.le)
      _ = z.1+z.2 := by ring
      _ ≤ 1 := hzsum
  have haxis : w.1 = 0 ∨ w.2 = 0 := by
    rcases le_total w.1 w.2 with h | h
    · exact Or.inl ((min_eq_left h).symm.trans hwmin)
    · exact Or.inr ((min_eq_right h).symm.trans hwmin)
  apply Set.disjoint_left.mp havoid hwedge
  rcases haxis with hx | hy
  · right
    exact (mem_vertical_corner_segment_iff w).mpr ⟨hwnonneg.2,by linarith only [hwsum,hx],hx⟩
  · left
    exact (mem_horizontal_corner_segment_iff w).mpr ⟨hwnonneg.1,by linarith only [hwsum,hy],hy⟩

end LinePackings
