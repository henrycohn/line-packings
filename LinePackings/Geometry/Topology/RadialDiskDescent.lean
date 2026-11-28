module

public import LinePackings.Geometry.Topology.RadialDiskCoordinates
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! # Unique continuous radial descent of a whole circle map to the closed disk

The compact product of unit directions and closed radii descends through
the actual radial projection. Its full fiber identity, including radius
zero, discharges every factorization condition. No extension or continuity
certificate is supplied by the caller.
-/

public section

namespace LinePackings

theorem existsUnique_continuous_radial_disk_extension
    (h : UnitSphere ℂ → UnitSphere ℂ) (hc : Continuous h) :
    ∃! F : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1,
      Continuous F ∧ ∀ (u : UnitSphere ℂ) (r : unitInterval),
        F (closedBallRadialPoint u r) = closedBallRadialPoint (h u) r := by
  let : CompactSpace (UnitSphere ℂ) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let q : C(UnitSphere ℂ × unitInterval,Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun p => closedBallRadialPoint p.1 p.2,continuous_closedBallRadialPoint⟩
  let f : C(UnitSphere ℂ × unitInterval,Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun p => closedBallRadialPoint (h p.1) p.2,
      continuous_closedBallRadialPoint.comp ((hc.comp continuous_fst).prodMk continuous_snd)⟩
  have hq : Topology.IsQuotientMap q :=
    Topology.IsQuotientMap.of_surjective_continuous closedBallRadialPoint_surjective q.continuous
  have hfac : Function.FactorsThrough f q := by
    rintro ⟨u,r⟩ ⟨v,s⟩ heq
    obtain ⟨hrs,hrest⟩ := (closedBallRadialPoint_eq_iff u v r s).mp heq
    apply (closedBallRadialPoint_eq_iff (h u) (h v) r s).mpr
    exact ⟨hrs,hrest.elim Or.inl (fun hUV => Or.inr (congrArg h hUV))⟩
  let F := hq.lift f hfac
  have heq : F.comp q = f := hq.lift_comp f hfac
  have hvalues (u : UnitSphere ℂ) (r : unitInterval) :
      F (closedBallRadialPoint u r) = closedBallRadialPoint (h u) r :=
    congrArg (fun g : C(UnitSphere ℂ × unitInterval,Metric.closedBall (0 : ℂ) 1) => g (u,r)) heq
  refine ⟨F,⟨F.continuous,hvalues⟩,?_⟩
  intro G hG
  funext z
  obtain ⟨⟨u,r⟩,rfl⟩ := closedBallRadialPoint_surjective z
  exact (hG.2 u r).trans (hvalues u r).symm

end LinePackings
