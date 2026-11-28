module

public import LinePackings.Geometry.Topology.SimplyConnectedRetracts
public import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! # The standard circle cannot retract continuously from a simply connected space

The full once-winding loop and the constant loop would become homotopic.
Mathlib's actual winding-number isomorphism gives the contradiction `1=0`.
No no-retraction or fixed-point theorem is supplied as a premise.
-/

public section

namespace LinePackings

theorem not_continuous_circle_retract {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (p : ℝ) (hp : 0 < p) (i : AddCircle p → X) (hi : Continuous i)
    (r : X → AddCircle p) (hr : Continuous r) : ¬ Function.LeftInverse r i := by
  intro hri
  let : Fact (0 < p) := ⟨hp⟩
  let γ := AddCircle.zsmulLoop p 0 (1 : ℤ)
  let δ : Path (0 : AddCircle p) 0 := Path.refl 0
  have hhom : γ.Homotopic δ := paths_homotopic_of_continuous_retract i hi r hr hri γ δ
  have heq : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk δ := Quotient.sound hhom
  have hγ : AddCircle.windingNumber (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 :=
    AddCircle.windingNumber_zsmulLoop 0 1
  have hδ : AddCircle.windingNumber (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) = 0 := by
    change ((AddCircle.windingNumberIso (0 : AddCircle p)) (1 : FundamentalGroup (AddCircle p) 0)).toAdd = 0
    rw [map_one]
    rfl
  have h := congrArg (fun z : Path.Homotopic.Quotient (0 : AddCircle p) 0 =>
    AddCircle.windingNumber (FundamentalGroup.fromPath z)) heq
  rw [hγ,hδ] at h
  exact one_ne_zero h

end LinePackings
