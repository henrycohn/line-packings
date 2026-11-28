module

public import LinePackings.Geometry.Contact.ContactCoreHull
public import LinePackings.Geometry.Convex.SupportingGeometry
public import Mathlib.Order.Preorder.Finite
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith

/-! # The finite exposed faces of the actual contact-core hull

Facets are defined as the nonempty inclusion-maximal proper exposed faces.
No dimension or cellulation property is assumed in their definition. The
entire core-point set is retained, including coplanar facet vertices.
-/

@[expose] public section

namespace LinePackings

variable {N : ℕ}

noncomputable def contactCoreExposedFaces (P : LinePacking 3 N) : Set (Set (Space 3)) :=
  {F | IsExposed ℝ (contactCoreHull P) F}

noncomputable def contactCoreFacets (P : LinePacking 3 N) : Set (Set (Space 3)) :=
  {F | IsExposed ℝ (contactCoreHull P) F ∧ F.Nonempty ∧ F ≠ contactCoreHull P ∧
    ∀ G, IsExposed ℝ (contactCoreHull P) G → G ≠ contactCoreHull P → F ⊆ G → G = F}

theorem contactCoreExposedFaces_finite (P : LinePacking 3 N) : (contactCoreExposedFaces P).Finite :=
  finite_exposedFaces_of_finite (contactCorePoints_finite P)

theorem contactCoreFacets_finite (P : LinePacking 3 N) : (contactCoreFacets P).Finite :=
  (contactCoreExposedFaces_finite P).subset (fun _ h => h.1)

theorem contactCoreFace_eq_convexHull (P : LinePacking 3 N) {F : Set (Space 3)}
    (hF : F ∈ contactCoreExposedFaces P) : F = convexHull ℝ (contactCorePoints P ∩ F) :=
  exposed_eq_convexHull_inter hF

theorem contactCorePoint_isExposed (P : LinePacking 3 N) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support) :
    IsExposed ℝ (contactCoreHull P) {liftedPoint P.val u} := by
  let f : Space 3 →L[ℝ] ℝ := innerSL ℝ (liftedPoint P.val u)
  have hself : f (liftedPoint P.val u) = 1 := by
    change inner ℝ (liftedPoint P.val u) (liftedPoint P.val u) = 1
    rw [real_inner_self_eq_norm_sq,norm_liftedPoint P.property.1,one_pow]
  have hbound : ∀ x ∈ contactCorePoints P, f x ≤ 1 := by
    rintro x ⟨v,hv,rfl⟩
    by_cases h : v = u
    · subst v
      exact hself.le
    · exact (liftedPoint_inner_le_coherence P.property.1 (Ne.symm h)).trans P.property.coherence_lt_one.le
  have hactive : {x ∈ contactCorePoints P | f x = 1} = {liftedPoint P.val u} := by
    ext x
    constructor
    · rintro ⟨⟨v,_,rfl⟩,hfx⟩
      apply Set.mem_singleton_iff.mpr
      by_cases h : v = u
      · exact congrArg (liftedPoint P.val) h
      · have hle := liftedPoint_inner_le_coherence P.property.1 (Ne.symm h)
        change inner ℝ (liftedPoint P.val u) (liftedPoint P.val v) = 1 at hfx
        linarith only [hle,hfx,P.property.coherence_lt_one]
    · rintro rfl
      exact ⟨⟨u,hu,rfl⟩,hself⟩
  have hsection : {x ∈ contactCoreHull P | f x = 1} = {liftedPoint P.val u} := by
    rw [contactCoreHull,supporting_section_eq_convexHull f hbound,hactive,convexHull_singleton]
  rw [← hsection]
  exact isExposed_supporting_section f (linear_le_on_convexHull f hbound)

theorem contactCoreHull_extremePoints (P : LinePacking 3 N) :
    (contactCoreHull P).extremePoints ℝ = contactCorePoints P := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  rintro x ⟨u,hu,rfl⟩
  apply exposedPoints_subset_extremePoints
  exact mem_exposedPoints_iff_exposed_singleton.mpr (contactCorePoint_isExposed P u hu)

theorem contactCoreFacet_convex (P : LinePacking 3 N) {F : Set (Space 3)}
    (hF : F ∈ contactCoreFacets P) : Convex ℝ F :=
  hF.1.convex (convex_contactCoreHull P)

theorem contactCoreFacet_isCompact (P : LinePacking 3 N) {F : Set (Space 3)}
    (hF : F ∈ contactCoreFacets P) : IsCompact F :=
  hF.1.isCompact (isCompact_contactCoreHull P)

theorem contactCoreFacet_subset_frontier (P : LinePacking 3 N) {F : Set (Space 3)}
    (hF : F ∈ contactCoreFacets P) : F ⊆ frontier (contactCoreHull P) :=
  exposed_proper_subset_frontier hF.1 hF.2.2.1

theorem exists_contactCoreFacet_superset (P : LinePacking 3 N) {F : Set (Space 3)}
    (hF : IsExposed ℝ (contactCoreHull P) F) (hne : F.Nonempty) (hproper : F ≠ contactCoreHull P) :
    ∃ G ∈ contactCoreFacets P, F ⊆ G := by
  let A : Set (Set (Space 3)) :=
    {G | IsExposed ℝ (contactCoreHull P) G ∧ G ≠ contactCoreHull P ∧ F ⊆ G}
  have hfinite : A.Finite := (contactCoreExposedFaces_finite P).subset (fun _ h => h.1)
  obtain ⟨G,hG,hmax⟩ := hfinite.exists_maximal ⟨F,hF,hproper,Set.Subset.rfl⟩
  refine ⟨G,⟨hG.1,hne.mono hG.2.2,hG.2.1,?_⟩,hG.2.2⟩
  intro B hB hBproper hGB
  exact Set.Subset.antisymm (hmax ⟨hB,hBproper,hG.2.2.trans hGB⟩ hGB) hGB

theorem exists_contactCoreFacet_mem (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {x : Space 3} (hx : x ∈ frontier (contactCoreHull P)) :
    ∃ F ∈ contactCoreFacets P, x ∈ F := by
  obtain ⟨f,_,hfx,hbound,_⟩ := exists_unit_height_support_at_frontier
    (convex_contactCoreHull P) (zero_mem_interior_contactCoreHull P hc hstar) hx
  have hxH : x ∈ contactCoreHull P := (isCompact_contactCoreHull P).isClosed.closure_subset hx.1
  let F := {y ∈ contactCoreHull P | f y = 1}
  have hproper : F ≠ contactCoreHull P := by
    intro h
    have hz : (0 : Space 3) ∈ F := by rw [h]; exact zero_mem_contactCoreHull P hc
    have heq := hz.2
    simp only [map_zero,zero_ne_one] at heq
  obtain ⟨G,hG,hFG⟩ := exists_contactCoreFacet_superset P (isExposed_supporting_section f hbound)
    ⟨x,hxH,hfx⟩ hproper
  exact ⟨G,hG,hFG ⟨hxH,hfx⟩⟩

theorem frontier_contactCoreHull_eq_union_facets (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) :
    frontier (contactCoreHull P) = ⋃ F ∈ contactCoreFacets P, F := by
  ext x
  constructor
  · intro hx
    obtain ⟨F,hF,hxF⟩ := exists_contactCoreFacet_mem P hc hstar hx
    exact Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨hF,hxF⟩⟩
  · intro hx
    obtain ⟨F,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hF,hxF⟩ := Set.mem_iUnion.mp hx
    exact contactCoreFacet_subset_frontier P hF hxF

theorem contactCoreFacet_support (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ f : Space 3 →L[ℝ] ℝ, f ≠ 0 ∧ (∀ y ∈ contactCoreHull P, f y ≤ 1) ∧
      F = {y ∈ contactCoreHull P | f y = 1} :=
  exists_unit_height_exposer (zero_mem_interior_contactCoreHull P hc hstar)
    hF.1 hF.2.1 hF.2.2.1

end LinePackings
