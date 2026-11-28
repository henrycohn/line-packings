module

public import LinePackings.Geometry.Spherical.UnitSphere
public import Mathlib.Analysis.Complex.Basic

/-! # Whole disk charts transported by conjugation and the sphere antipode -/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E]

theorem unitSphereAntipode_involutive :
    Function.Involutive (unitSphereAntipode (E := E)) :=
  fun z => Subtype.ext (neg_neg z.val)

theorem antipodal_disk_chart (C : Set (UnitSphere E)) (g : ℂ → UnitSphere E)
    (hg : Topology.IsOpenEmbedding g)
    (hball : g '' Metric.ball (0 : ℂ) 1 = C)
    (hbody : g '' Metric.closedBall (0 : ℂ) 1 = closure C)
    (hfront : g '' Metric.sphere (0 : ℂ) 1 = frontier C) :
    Topology.IsOpenEmbedding (fun z => unitSphereAntipode (g (star z))) ∧
      (fun z => unitSphereAntipode (g (star z))) '' Metric.ball (0 : ℂ) 1 =
        unitSphereAntipode '' C ∧
      (fun z => unitSphereAntipode (g (star z))) '' Metric.closedBall (0 : ℂ) 1 =
        closure (unitSphereAntipode '' C) ∧
      (fun z => unitSphereAntipode (g (star z))) '' Metric.sphere (0 : ℂ) 1 =
        frontier (unitSphereAntipode '' C) := by
  have hcball : (star : ℂ → ℂ) '' Metric.ball (0 : ℂ) 1 = Metric.ball 0 1 := by
    simpa only [show (Complex.conjLIE : ℂ → ℂ) = star from funext Complex.conjLIE_apply,
      map_zero] using Complex.conjLIE.image_ball (0 : ℂ) 1
  have hcbody : (star : ℂ → ℂ) '' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall 0 1 := by
    simpa only [show (Complex.conjLIE : ℂ → ℂ) = star from funext Complex.conjLIE_apply,
      map_zero] using Complex.conjLIE.image_closedBall (0 : ℂ) 1
  have hcfront : (star : ℂ → ℂ) '' Metric.sphere (0 : ℂ) 1 = Metric.sphere 0 1 := by
    simpa only [show (Complex.conjLIE : ℂ → ℂ) = star from funext Complex.conjLIE_apply,
      map_zero] using Complex.conjLIE.image_sphere (0 : ℂ) 1
  refine ⟨unitSphereAntipode.isOpenEmbedding.comp
    (hg.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding),?_,?_,?_⟩
  · calc
      _ = unitSphereAntipode '' (g '' ((star : ℂ → ℂ) '' Metric.ball 0 1)) := by
        rw [Set.image_image,Set.image_image]
      _ = _ := by rw [hcball,hball]
  · calc
      _ = unitSphereAntipode '' (g '' ((star : ℂ → ℂ) '' Metric.closedBall 0 1)) := by
        rw [Set.image_image,Set.image_image]
      _ = _ := by rw [hcbody,hbody,unitSphereAntipode.image_closure]
  · calc
      _ = unitSphereAntipode '' (g '' ((star : ℂ → ℂ) '' Metric.sphere 0 1)) := by
        rw [Set.image_image,Set.image_image]
      _ = _ := by rw [hcfront,hfront,unitSphereAntipode.image_frontier]

end LinePackings
