module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! # The actual unit-sphere carrier and its local topology -/

@[expose] public section

namespace LinePackings

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] :=
  {x : E // x ∈ Metric.sphere (0 : E) 1}

theorem unitSphere_norm {E : Type*} [NormedAddCommGroup E] (x : UnitSphere E) :
    ‖x.val‖ = 1 := by
  simpa only [mem_sphere_zero_iff_norm] using x.property

theorem unitSphere_ne_zero {E : Type*} [NormedAddCommGroup E] (x : UnitSphere E) :
    x.val ≠ 0 := by
  intro h
  have hn := unitSphere_norm x
  rw [h,norm_zero] at hn
  norm_num at hn

noncomputable def unitSphereAntipode {E : Type*} [NormedAddCommGroup E] :
    UnitSphere E ≃ₜ UnitSphere E where
  toFun x := ⟨-x.val,by simpa only [mem_sphere_zero_iff_norm,norm_neg] using unitSphere_norm x⟩
  invFun x := ⟨-x.val,by simpa only [mem_sphere_zero_iff_norm,norm_neg] using unitSphere_norm x⟩
  left_inv x := by apply Subtype.ext; exact neg_neg x.val
  right_inv x := by apply Subtype.ext; exact neg_neg x.val
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem unitSphereAntipode_val {E : Type*} [NormedAddCommGroup E] (x : UnitSphere E) :
    (unitSphereAntipode x).val = -x.val := rfl

theorem unitSphereAntipode_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : UnitSphere E) : unitSphereAntipode x ≠ x := by
  intro h
  have hi := congrArg (fun y : UnitSphere E => inner ℝ x.val y.val) h
  simp only [unitSphereAntipode_val,inner_neg_right,real_inner_self_eq_norm_sq,
    unitSphere_norm,one_pow] at hi
  norm_num at hi

instance unitSphere_locallyPathConnectedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : LocallyPathConnectedSpace (UnitSphere E) := by
  let : LocallyPathConnectedSpace (({0}ᶜ : Set E)) :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (UnitSphere E × Set.Ioi (0 : ℝ)) :=
    (homeomorphUnitSphereProd E).locallyPathConnectedSpace
  let : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1,by norm_num⟩⟩
  exact (isQuotientMap_fst (X := UnitSphere E) (Y := Set.Ioi (0 : ℝ))).locallyPathConnectedSpace

end LinePackings
