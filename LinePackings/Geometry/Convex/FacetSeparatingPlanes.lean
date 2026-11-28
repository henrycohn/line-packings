module

public import LinePackings.Geometry.Contact.ContactFacetArcIncidence
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Opposite closed sides of the actual shared-edge plane

The difference of the two normalized facet supports vanishes on their
common endpoint span. Its kernel has dimension two, so it is exactly
that plane. The two whole facet cones lie on its opposite closed sides.
-/

public section

namespace LinePackings

theorem linear_nonneg_on_coneHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) {S : Set E} (hS : ∀ x ∈ S, 0 ≤ f x) :
    ∀ x ∈ PointedCone.hull ℝ S, 0 ≤ f x := by
  have hle : PointedCone.hull ℝ S ≤ PointedCone.comap f (PointedCone.positive ℝ ℝ) :=
    Submodule.span_le.mpr hS
  exact fun _ hx => hle hx

theorem exists_contactCoreFacet_separating_plane {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hne : F ≠ G) {p q : Space 3} (hpq : p ≠ q)
    (hpF : p ∈ F) (hqF : q ∈ F) (hpG : p ∈ G) (hqG : q ∈ G) :
    ∃ h : Space 3 →L[ℝ] ℝ, h ≠ 0 ∧
      LinearMap.ker h.toLinearMap = Submodule.span ℝ ({p,q} : Set (Space 3)) ∧
      (∀ x ∈ PointedCone.hull ℝ F, 0 ≤ h x) ∧ ∀ x ∈ PointedCone.hull ℝ G, h x ≤ 0 := by
  obtain ⟨f,_,hfbound,hfaceF⟩ := contactCoreFacet_support P hc hstar hF
  obtain ⟨g,_,hgbound,hfaceG⟩ := contactCoreFacet_support P hc hstar hG
  have hf (x : Space 3) (hx : x ∈ F) : f x = 1 := by rw [hfaceF] at hx; exact hx.2
  have hg (x : Space 3) (hx : x ∈ G) : g x = 1 := by rw [hfaceG] at hx; exact hx.2
  have hneq : f-g ≠ 0 := by
    intro h
    have heq : f = g := sub_eq_zero.mp h
    apply hne
    rw [hfaceF,hfaceG,heq]
  have hp : (f-g) p = 0 := by change f p-g p = 0; rw [hf p hpF,hg p hpG,sub_self]
  have hq : (f-g) q = 0 := by change f q-g q = 0; rw [hf q hqF,hg q hqG,sub_self]
  have hsub : Submodule.span ℝ ({p,q} : Set (Space 3)) ≤ LinearMap.ker (f-g).toLinearMap := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases hx with hx | hx
    · change (f-g) x = 0
      rw [hx]
      exact hp
    · have hxq : x = q := hx
      change (f-g) x = 0
      rw [hxq]
      exact hq
  have hlinear : (f-g).toLinearMap ≠ 0 := by
    intro h
    apply hneq
    ext x
    exact congrArg (fun k : Space 3 →ₗ[ℝ] ℝ => k x) h
  have hkerdim := Module.Dual.finrank_ker_add_one_of_ne_zero hlinear
  norm_num only [Space,finrank_euclideanSpace,Fintype.card_fin] at hkerdim
  have hspandim := finrank_span_pair_of_common_height hpq f.toLinearMap (hf p hpF) (hf q hqF)
  have hker : LinearMap.ker (f-g).toLinearMap = Submodule.span ℝ ({p,q} : Set (Space 3)) :=
    (Submodule.eq_of_le_of_finrank_eq hsub (by omega)).symm
  refine ⟨f-g,hneq,hker,?_,?_⟩
  · apply linear_nonneg_on_coneHull (f-g).toLinearMap
    intro x hx
    change 0 ≤ f x-g x
    rw [hf x hx]
    exact sub_nonneg.mpr (hgbound x (hF.1.subset hx))
  · intro x hx
    have hpos : 0 ≤ (-(f-g).toLinearMap) x := linear_nonneg_on_coneHull
      (-(f-g).toLinearMap) (fun y hy => by
        change 0 ≤ -(f y-g y)
        rw [hg y hy]
        have h := hfbound y (hG.1.subset hy)
        linarith only [h]) x hx
    change 0 ≤ -((f-g) x) at hpos
    exact neg_nonneg.mp hpos

end LinePackings
