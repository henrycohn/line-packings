module

public import LinePackings.Geometry.Contact.ContactPlanarEdgeParameters
public import LinePackings.Geometry.SuppliedSchlegelSegments
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Every complete contact edge in the same supplied whole-sphere coordinates

The original patch chart and whole-sphere map are not reselected. The entire
closed edge retains its pointwise parameter, exact kernel and reverse clock,
and the supplied Schlegel projection proves its whole straight image.
-/

public section

namespace LinePackings

theorem closure_pullback_finite_image_eq {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ OnePoint ℂ) (U : Set ℂ) (hcompact : IsCompact (closure U)) :
    closure (T ⁻¹' ((↑) '' U)) = T ⁻¹' ((↑) '' closure U) := by
  have hclosed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closure U) :=
    (hcompact.image OnePoint.continuous_coe).isClosed
  have hcl : closure (((↑) : ℂ → OnePoint ℂ) '' U) = (↑) '' closure U := by
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.image_mono subset_closure) hclosed
    · exact image_closure_subset_closure_image OnePoint.continuous_coe
  rw [← T.preimage_closure,hcl]

theorem supplied_sphereMap_contactPlanarEdgeParam {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ)
    (J : contactFacetPatch P F₀ ≃ₜ C) (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (hT : ∀ x : contactFacetPatch P F₀,
      (T.symm ((J x).val : OnePoint ℂ)).val = NormedSpace.normalize x.val)
    (e : ContactDart P) (t : unitInterval) :
    T (contactArcParam P e t) = (contactPlanarEdgeParam P hc hstar F₀ C J e t : OnePoint ℂ) := by
  apply T.symm.injective
  rw [T.symm_apply_apply]
  apply Subtype.ext
  let x : contactFacetPatch P F₀ :=
    ⟨contactChordParam P e t,contactChordParam_mem_facetPatch P hc hstar F₀ e t⟩
  change (contactArcParam P e t).val = (T.symm ((J x).val : OnePoint ℂ)).val
  exact (normalize_contactChordParam P e t).symm.trans (hT x).symm

theorem contactPlanarEdgeParam_eq_iff {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ)
    (J : contactFacetPatch P F₀ ≃ₜ C) (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (hT : ∀ x : contactFacetPatch P F₀,
      (T.symm ((J x).val : OnePoint ℂ)).val = NormedSpace.normalize x.val)
    (e d : ContactDart P) (s t : unitInterval) :
    contactPlanarEdgeParam P hc hstar F₀ C J e s = contactPlanarEdgeParam P hc hstar F₀ C J d t ↔
      contactArcParam P e s = contactArcParam P d t := by
  have hf := supplied_sphereMap_contactPlanarEdgeParam P hc hstar F₀ C J T hT
  constructor
  · intro h
    exact T.injective ((hf e s).trans ((congrArg ((↑) : ℂ → OnePoint ℂ) h).trans (hf d t).symm))
  · intro h
    exact OnePoint.coe_injective ((hf e s).symm.trans ((congrArg T h).trans (hf d t)))

theorem isClosedEmbedding_contactPlanarEdgeParam {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ)
    (J : contactFacetPatch P F₀ ≃ₜ C) (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (hT : ∀ x : contactFacetPatch P F₀,
      (T.symm ((J x).val : OnePoint ℂ)).val = NormedSpace.normalize x.val)
    (e : ContactDart P) : Topology.IsClosedEmbedding (contactPlanarEdgeParam P hc hstar F₀ C J e) := by
  apply (continuous_contactPlanarEdgeParam P hc hstar F₀ C J e).isClosedEmbedding
  intro s t h
  exact contactArcParam_injective P e ((contactPlanarEdgeParam_eq_iff P hc hstar F₀ C J T hT e e s t).mp h)

theorem contactPlanarEdgeParam_symm {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ)
    (J : contactFacetPatch P F₀ ≃ₜ C) (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (hT : ∀ x : contactFacetPatch P F₀,
      (T.symm ((J x).val : OnePoint ℂ)).val = NormedSpace.normalize x.val)
    (e : ContactDart P) (t : unitInterval) :
    contactPlanarEdgeParam P hc hstar F₀ C J e.symm t =
      contactPlanarEdgeParam P hc hstar F₀ C J e (unitInterval.symm t) := by
  apply (contactPlanarEdgeParam_eq_iff P hc hstar F₀ C J T hT _ _ _ _).mpr
  have h := contactArcParam_symm P e (unitInterval.symm t)
  rwa [unitInterval.symm_symm] at h

theorem contactPlanarEdgeParam_mem_pullback_iff {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ)
    (J : contactFacetPatch P F₀ ≃ₜ C) (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (hT : ∀ x : contactFacetPatch P F₀,
      (T.symm ((J x).val : OnePoint ℂ)).val = NormedSpace.normalize x.val)
    (U : Set ℂ) (e : ContactDart P) (t : unitInterval) :
    contactArcParam P e t ∈ T ⁻¹' ((↑) '' U) ↔ contactPlanarEdgeParam P hc hstar F₀ C J e t ∈ U := by
  change T (contactArcParam P e t) ∈ (↑) '' U ↔ _
  rw [supplied_sphereMap_contactPlanarEdgeParam P hc hstar F₀ C J T hT]
  constructor
  · rintro ⟨z,hz,heq⟩
    exact OnePoint.coe_injective heq ▸ hz
  · intro h
    exact Set.mem_image_of_mem ((↑) : ℂ → OnePoint ℂ) h

theorem range_contactPlanarEdgeParam {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ)
    (φ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (f : Space 3 →L[ℝ] ℝ) (v : Space 3) (hv : 1 < f v)
    (hbound : ∀ x ∈ contactCoreHull P, f x ≤ 1)
    (hJ : ∀ x : contactFacetPatch P F₀,
      φ (J x).val = v+((f v-1)/(f v-f x.val)) • (x.val-v))
    (e : ContactDart P) :
    Set.range (contactPlanarEdgeParam P hc hstar F₀ C J e) =
      segment ℝ (contactPlanarEdgeParam P hc hstar F₀ C J e 0)
        (contactPlanarEdgeParam P hc hstar F₀ C J e 1) := by
  let D (t : unitInterval) : contactFacetPatch P F₀ :=
    ⟨contactChordParam P e t,contactChordParam_mem_facetPatch P hc hstar F₀ e t⟩
  have hD0 : (D 0).val = liftedPoint P.val e.fst := contactChordParam_zero P e
  have hD1 : (D 1).val = liftedPoint P.val e.snd := contactChordParam_one P e
  have hDseg : segment ℝ (D 0).val (D 1).val ⊆ contactFacetPatch P F₀ := by
    rw [hD0,hD1]
    exact contactChord_subset_facetPatch P hc hstar F₀ e
  have hDrange : Set.range D = {z : contactFacetPatch P F₀ | z.val ∈ segment ℝ (D 0).val (D 1).val} := by
    ext z
    rw [hD0,hD1]
    constructor
    · rintro ⟨t,rfl⟩; exact contactChordParam_mem P e t
    · intro hz
      obtain ⟨t,ht⟩ := (range_contactChordParam P e).symm ▸ hz
      exact ⟨t,Subtype.ext ht⟩
  have hpatchBound : ∀ x ∈ contactFacetPatch P F₀, f x ≤ 1 := by
    intro x hx
    exact hbound x ((isCompact_contactCoreHull P).isClosed.closure_subset
      (frontier_subset_closure (contactFacetPatch_subset_frontier P F₀ hx)))
  have hg : contactPlanarEdgeParam P hc hstar F₀ C J e = (fun z : contactFacetPatch P F₀ => (J z).val) ∘ D := rfl
  rw [hg,Set.range_comp,hDrange]
  exact supplied_schlegel_chart_image_segment (contactFacetPatch P F₀) C φ J f v hv hpatchBound hJ (D 0) (D 1) hDseg

end LinePackings
