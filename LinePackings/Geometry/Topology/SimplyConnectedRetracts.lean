module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Whole path homotopies descend through an actual continuous retraction

Both endpoint casts are explicit. No homotopy or simply-connectedness of
the retract is assumed; it follows from the supplied actual left inverse.
-/

public section

namespace LinePackings

theorem paths_homotopic_of_continuous_retract {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]
    (i : Y → X) (hi : Continuous i) (r : X → Y) (hr : Continuous r)
    (hri : Function.LeftInverse r i) {x y : Y} (p q : Path x y) : p.Homotopic q := by
  have h := (SimplyConnectedSpace.paths_homotopic (p.map hi) (q.map hi)).map ⟨r,hr⟩
  have h' := h.pathCast (hri x).symm (hri y).symm
  have hp : ((p.map hi).map hr).cast (hri x).symm (hri y).symm = p := by
    apply Path.ext
    funext t
    change r (i (p t)) = p t
    exact hri (p t)
  have hq : ((q.map hi).map hr).cast (hri x).symm (hri y).symm = q := by
    apply Path.ext
    funext t
    change r (i (q t)) = q t
    exact hri (q t)
  rwa [hp,hq] at h'

end LinePackings
