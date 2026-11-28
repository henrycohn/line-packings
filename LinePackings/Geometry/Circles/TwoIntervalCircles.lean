module

public import LinePackings.Geometry.Circles.ClosedCircleIntervals
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.OrderClosed

/-! # A unique embedded circle from two complete interval pieces

The source is the standard additive circle, independently of the supplied
images. Both whole closed intervals, their join and the closing seam are
retained; no additional coincidence is permitted.
-/

public section

namespace LinePackings

theorem existsUnique_twoInterval_circle_embedding {E : Type*} [TopologicalSpace E] [T2Space E]
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f g : ℝ → E) (hf : Continuous f) (hg : Continuous g)
    (hjoin : f a = g a) (hend : f 0 = g b)
    (hfi : Set.InjOn f (Set.Icc 0 a)) (hgi : Set.InjOn g (Set.Icc a b))
    (hcross : ∀ x ∈ Set.Icc 0 a, ∀ y ∈ Set.Icc a b, f x = g y →
      (x = a ∧ y = a) ∨ (x = 0 ∧ y = b)) :
    ∃! F : AddCircle b → E, Topology.IsClosedEmbedding F ∧
      (∀ x ∈ Set.Icc 0 a, F (x : AddCircle b) = f x) ∧
      ∀ x ∈ Set.Icc a b, F (x : AddCircle b) = g x := by
  classical
  have hb : 0 < b := ha.trans hab
  let : Fact (0 < b) := ⟨hb⟩
  let h (x : ℝ) : E := if x ≤ a then f x else g x
  have hh : Continuous h := hf.if_le hg continuous_id continuous_const
    (fun x hx => by simpa only [hx] using hjoin)
  have hends : h 0 = h b :=
    (ite_eq_left ha.le).trans (hend.trans (ite_eq_right (not_le.mpr hab)).symm)
  let F := AddCircle.liftIco b 0 h
  have hFc : Continuous F := AddCircle.liftIco_zero_continuous hends hh.continuousOn
  have hraw (x : ℝ) (hx : x ∈ Set.Icc 0 b) : F (x : AddCircle b) = h x := by
    by_cases hxb : x = b
    · subst x
      rw [AddCircle.coe_period]
      change F ((0 : ℝ) : AddCircle b) = h b
      exact (AddCircle.liftIco_zero_coe_apply ⟨le_rfl,hb⟩).trans hends
    · exact AddCircle.liftIco_zero_coe_apply ⟨hx.1,lt_of_le_of_ne hx.2 hxb⟩
  have hleft (x : ℝ) (hx : x ∈ Set.Icc 0 a) : F (x : AddCircle b) = f x :=
    (hraw x ⟨hx.1,hx.2.trans hab.le⟩).trans (ite_eq_left hx.2)
  have hright (x : ℝ) (hx : x ∈ Set.Icc a b) : F (x : AddCircle b) = g x := by
    by_cases hxa : x ≤ a
    · have heq : x = a := le_antisymm hxa hx.1
      subst x
      exact (hleft a ⟨ha.le,le_rfl⟩).trans hjoin
    · exact (hraw x ⟨ha.le.trans hx.1,hx.2⟩).trans (ite_eq_right hxa)
  have hkernel (x y : ℝ) (hx : x ∈ Set.Icc 0 b) (hy : y ∈ Set.Icc 0 b)
      (hxy : F (x : AddCircle b) = F (y : AddCircle b)) :
      (x : AddCircle b) = (y : AddCircle b) := by
    by_cases hxa : x ≤ a <;> by_cases hya : y ≤ a
    · have heq : f x = f y :=
        (hleft x ⟨hx.1,hxa⟩).symm.trans (hxy.trans (hleft y ⟨hy.1,hya⟩))
      exact congrArg (fun t : ℝ => (t : AddCircle b)) (hfi ⟨hx.1,hxa⟩ ⟨hy.1,hya⟩ heq)
    · have heq : f x = g y :=
        (hleft x ⟨hx.1,hxa⟩).symm.trans (hxy.trans (hright y ⟨(lt_of_not_ge hya).le,hy.2⟩))
      rcases hcross x ⟨hx.1,hxa⟩ y ⟨(lt_of_not_ge hya).le,hy.2⟩ heq with ⟨hxa,hya⟩ | ⟨hx0,hyb⟩
      · exact congrArg (fun t : ℝ => (t : AddCircle b)) (hxa.trans hya.symm)
      · rw [hx0,hyb]
        exact (AddCircle.coe_period b).symm
    · have heq : f y = g x :=
        (hleft y ⟨hy.1,hya⟩).symm.trans (hxy.symm.trans (hright x ⟨(lt_of_not_ge hxa).le,hx.2⟩))
      rcases hcross y ⟨hy.1,hya⟩ x ⟨(lt_of_not_ge hxa).le,hx.2⟩ heq with ⟨hya,hxa⟩ | ⟨hy0,hxb⟩
      · exact congrArg (fun t : ℝ => (t : AddCircle b)) (hxa.trans hya.symm)
      · rw [hxb,hy0]
        exact AddCircle.coe_period b
    · have heq : g x = g y :=
        (hright x ⟨(lt_of_not_ge hxa).le,hx.2⟩).symm.trans
          (hxy.trans (hright y ⟨(lt_of_not_ge hya).le,hy.2⟩))
      exact congrArg (fun t : ℝ => (t : AddCircle b))
        (hgi ⟨(lt_of_not_ge hxa).le,hx.2⟩ ⟨(lt_of_not_ge hya).le,hy.2⟩ heq)
  have hFi : Function.Injective F := by
    intro u v huv
    let x := AddCircle.equivIco b 0 u
    let y := AddCircle.equivIco b 0 v
    have hx : x.val ∈ Set.Icc 0 b := ⟨x.property.1,by simpa only [zero_add] using x.property.2.le⟩
    have hy : y.val ∈ Set.Icc 0 b := ⟨y.property.1,by simpa only [zero_add] using y.property.2.le⟩
    have hxu : (x.val : AddCircle b) = u := AddCircle.coe_equivIco
    have hyv : (y.val : AddCircle b) = v := AddCircle.coe_equivIco
    exact hxu.symm.trans ((hkernel x.val y.val hx hy
      ((congrArg F hxu).trans (huv.trans (congrArg F hyv).symm))).trans hyv)
  refine ⟨F,⟨hFc.isClosedEmbedding hFi,hleft,hright⟩,?_⟩
  intro G hG
  funext u
  let x := AddCircle.equivIco b 0 u
  have hx : x.val ∈ Set.Icc 0 b := ⟨x.property.1,by simpa only [zero_add] using x.property.2.le⟩
  have hxu : (x.val : AddCircle b) = u := AddCircle.coe_equivIco
  rw [← hxu]
  by_cases hxa : x.val ≤ a
  · exact (hG.2.1 x.val ⟨hx.1,hxa⟩).trans (hleft x.val ⟨hx.1,hxa⟩).symm
  · exact (hG.2.2 x.val ⟨(lt_of_not_ge hxa).le,hx.2⟩).trans
      (hright x.val ⟨(lt_of_not_ge hxa).le,hx.2⟩).symm

theorem range_twoInterval_circle_values {E : Type*} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f g : ℝ → E) (F : AddCircle b → E)
    (hleft : ∀ x ∈ Set.Icc 0 a, F (x : AddCircle b) = f x)
    (hright : ∀ x ∈ Set.Icc a b, F (x : AddCircle b) = g x) :
    Set.range F = f '' Set.Icc 0 a ∪ g '' Set.Icc a b := by
  let : Fact (0 < b) := ⟨ha.trans hab⟩
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    let x := AddCircle.equivIco b 0 u
    have hxu : (x.val : AddCircle b) = u := AddCircle.coe_equivIco
    by_cases hxa : x.val ≤ a
    · exact Or.inl ⟨x.val,⟨x.property.1,hxa⟩,(hleft x.val ⟨x.property.1,hxa⟩).symm.trans (congrArg F hxu)⟩
    · have hxb : x.val ≤ b := by simpa only [zero_add] using x.property.2.le
      exact Or.inr ⟨x.val,⟨(lt_of_not_ge hxa).le,hxb⟩,
        (hright x.val ⟨(lt_of_not_ge hxa).le,hxb⟩).symm.trans (congrArg F hxu)⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ⟨(x : AddCircle b),hleft x hx⟩
    · exact ⟨(x : AddCircle b),hright x hx⟩

end LinePackings
