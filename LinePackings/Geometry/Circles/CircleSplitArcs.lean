module

public import LinePackings.Geometry.Circles.ClosedCircleIntervals
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact union and endpoint intersection of the two old circle arcs

Both arcs use their entire closed real intervals. The period seam and any
starting circle point are retained, so the second interval can cross the
original integer cut without dropping a point.
-/

public section

namespace LinePackings

theorem image_closed_circle_period {E : Type*} {p : ℝ} (hp : 0 < p)
    (c : AddCircle p → E) (a : AddCircle p) :
    (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc 0 p = Set.range c := by
  let : Fact (0 < p) := ⟨hp⟩
  ext z
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨(x : AddCircle p)+a,rfl⟩
  · rintro ⟨u,rfl⟩
    let x := AddCircle.equivIco p 0 (u-a)
    have hx : x.val ∈ Set.Icc 0 p :=
      ⟨x.property.1,by simpa only [zero_add] using x.property.2.le⟩
    have hxu : (x.val : AddCircle p) = u-a := AddCircle.coe_equivIco
    refine ⟨x.val,hx,?_⟩
    change c ((x.val : AddCircle p)+a) = c u
    rw [hxu,sub_add_cancel]

theorem circle_split_arc_union {E : Type*} {p m : ℝ} (hp : 0 < p)
    (hm : 0 ≤ m) (hmp : m ≤ p) (c : AddCircle p → E) (a : AddCircle p) :
    (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc 0 m ∪
      (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc m p = Set.range c := by
  rw [← Set.image_union,Set.Icc_union_Icc_eq_Icc hm hmp]
  exact image_closed_circle_period hp c a

theorem circle_split_arc_inter {E : Type*} {p m : ℝ} (hp : 0 < p)
    (hm : 0 ≤ m) (hmp : m ≤ p) (c : AddCircle p → E) (hc : Function.Injective c)
    (a : AddCircle p) :
    ((fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc 0 m) ∩
      ((fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc m p) =
        {c a,c ((m : AddCircle p)+a)} := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨x,hx,hxz⟩ := hz.1
    obtain ⟨y,hy,hyz⟩ := hz.2
    have hxy : (x : AddCircle p) = (y : AddCircle p) :=
      add_right_cancel (hc (hxz.trans hyz.symm))
    have h := (addCircle_eq_iff_of_mem_Icc hp ⟨hx.1,hx.2.trans hmp⟩
      ⟨hm.trans hy.1,hy.2⟩).mp hxy
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    rcases h with h | ⟨hxp,hy0⟩ | ⟨hx0,_⟩
    · have hxm : x = m := by linarith only [hx.2,hy.1,h]
      exact Or.inr (hxz.symm.trans (congrArg (fun t : ℝ => c ((t : AddCircle p)+a)) hxm))
    · have hp0 : p ≤ 0 := by
        calc
          p = x := hxp.symm
          _ ≤ m := hx.2
          _ ≤ y := hy.1
          _ = 0 := hy0
      exact False.elim ((not_le_of_gt hp) hp0)
    · left
      calc
        z = c ((x : AddCircle p)+a) := hxz.symm
        _ = c a := by rw [hx0]; change c ((0 : AddCircle p)+a) = _; rw [zero_add]
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · subst z
      refine ⟨⟨0,⟨le_rfl,hm⟩,?_⟩,⟨p,⟨hmp,le_rfl⟩,?_⟩⟩
      · change c ((0 : AddCircle p)+a) = c a
        rw [zero_add]
      · change c ((p : AddCircle p)+a) = c a
        rw [AddCircle.coe_period,zero_add]
    · rw [Set.mem_singleton_iff] at h
      subst z
      exact ⟨⟨m,⟨hm,le_rfl⟩,rfl⟩,⟨m,⟨le_rfl,hmp⟩,rfl⟩⟩

theorem circle_suffix_arc_image {E : Type*} {p m : ℝ} (c : AddCircle p → E) (a : AddCircle p) :
    (fun x : ℝ => c ((x : AddCircle p)+((m : AddCircle p)+a))) '' Set.Icc 0 (p-m) =
      (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc m p := by
  have hval (t : ℝ) : c ((t : AddCircle p)+((m : AddCircle p)+a)) =
      c (((m+t : ℝ) : AddCircle p)+a) := by
    rw [AddCircle.coe_add]
    exact congrArg c (by simpa only [add_assoc] using
      (add_left_comm (t : AddCircle p) (m : AddCircle p) a))
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨m+t,⟨le_add_of_nonneg_right ht.1,?_⟩,(hval t).symm⟩
    linarith only [ht.2]
  · rintro ⟨y,hy,rfl⟩
    refine ⟨y-m,⟨sub_nonneg.mpr hy.1,sub_le_sub_right hy.2 m⟩,?_⟩
    change c (((y-m : ℝ) : AddCircle p)+((m : AddCircle p)+a)) = c ((y : AddCircle p)+a)
    rw [hval]
    have heq : m+(y-m) = y := by ring
    rw [heq]

theorem addCircle_complement_add {p m : ℝ} (a : AddCircle p) :
    (((p-m : ℝ) : AddCircle p)+((m : AddCircle p)+a)) = a := by
  rw [← add_assoc,← AddCircle.coe_add,sub_add_cancel,AddCircle.coe_period,zero_add]

end LinePackings
