module

public import LinePackings.Geometry.Convex.ExteriorHalfspaces
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! # The actual bounded region lies in every closed convex container of its curve

A strict separating half-plane at an exterior point is connected, unbounded
and misses the whole curve. The actual component characterization puts that
entire half-plane in the exterior, excluding the point from the bounded side.
-/

public section

namespace LinePackings

theorem closure_bounded_region_subset_closed_convex {Γ U V C : Set ℂ}
    (hΓ : Γ.Nonempty) (hcover : U ∪ V = Γᶜ) (hd : Disjoint U V)
    (hbounded : Bornology.IsBounded U)
    (hcomponent : ∀ x ∈ U, connectedComponentIn Γᶜ x = U)
    (hC : IsClosed C) (hconv : Convex ℝ C) (hΓC : Γ ⊆ C) : closure U ⊆ C := by
  apply closure_minimal ?_ hC
  intro x hxU
  by_contra hxC
  obtain ⟨f,a,hxa,haC⟩ := geometric_hahn_banach_point_closed hconv hC hxC
  obtain ⟨y,hy⟩ := hΓ
  have hw : 0 < f (y-x) := by
    rw [map_sub]
    linarith only [hxa,haC y (hΓC hy)]
  have hunbounded : ¬ Bornology.IsBounded {z : ℂ | f z < a} :=
    not_isBounded_linearMap_preimage_Iio f.toLinearMap (y-x) hw a
  have hpre : IsPreconnected {z : ℂ | f z < a} :=
    ((convex_Iio a).linear_preimage f.toLinearMap).isPreconnected
  have havoid : {z : ℂ | f z < a} ⊆ Γᶜ := by
    intro z hz hzΓ
    exact (not_lt_of_ge (haC z (hΓC hzΓ)).le) hz
  have hsub := preconnected_unbounded_subset_exterior hcover hbounded hcomponent hpre havoid hunbounded
  exact Set.disjoint_left.mp hd hxU (hsub hxa)

theorem bounded_region_subset_interior_closed_convex {Γ U V C : Set ℂ}
    (hΓ : Γ.Nonempty) (hcover : U ∪ V = Γᶜ) (hd : Disjoint U V)
    (hbounded : Bornology.IsBounded U)
    (hcomponent : ∀ x ∈ U, connectedComponentIn Γᶜ x = U)
    (ho : IsOpen U) (hC : IsClosed C) (hconv : Convex ℝ C) (hΓC : Γ ⊆ C) :
    U ⊆ interior C := by
  apply interior_maximal ?_ ho
  exact subset_closure.trans (closure_bounded_region_subset_closed_convex
    hΓ hcover hd hbounded hcomponent hC hconv hΓC)

end LinePackings
