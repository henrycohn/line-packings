module

public import LinePackings.Geometry.Contact.ContactCyclicChordMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homeomorph.Defs

/-! # Whole planar edge parameters in the same supplied patch chart

Every contact chord lies in the original closed patch. The literal parameter
below applies the supplied chart to that same chord at every closed-unit-
interval point. Its carrier is fixed before taking any geometric image.
-/

public section

namespace LinePackings

/-- The supplied patch chart of the literal whole contact chord. -/
@[expose] noncomputable def contactPlanarEdgeParam {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ)
    (J : contactFacetPatch P F₀ ≃ₜ C) (e : ContactDart P) (t : unitInterval) : ℂ :=
  (J ⟨contactChordParam P e t,contactChordParam_mem_facetPatch P hc hstar F₀ e t⟩).val

theorem contactPlanarEdgeParam_apply {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ)
    (J : contactFacetPatch P F₀ ≃ₜ C) (e : ContactDart P) (t : unitInterval) :
    contactPlanarEdgeParam P hc hstar F₀ C J e t =
      (J ⟨contactChordParam P e t,contactChordParam_mem_facetPatch P hc hstar F₀ e t⟩).val := rfl

theorem contactPlanarEdgeParam_mem {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ)
    (J : contactFacetPatch P F₀ ≃ₜ C) (e : ContactDart P) (t : unitInterval) :
    contactPlanarEdgeParam P hc hstar F₀ C J e t ∈ C := (J _).property

theorem continuous_contactChordParam {N : ℕ} (P : LinePacking 3 N) (e : ContactDart P) :
    Continuous (contactChordParam P e) := by
  change Continuous (fun t : unitInterval =>
    (1-(t : ℝ)) • liftedPoint P.val e.fst+(t : ℝ) • liftedPoint P.val e.snd)
  exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)

theorem continuous_contactPlanarEdgeParam {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ)
    (J : contactFacetPatch P F₀ ≃ₜ C) (e : ContactDart P) :
    Continuous (contactPlanarEdgeParam P hc hstar F₀ C J e) :=
  continuous_subtype_val.comp (J.continuous.comp ((continuous_contactChordParam P e).subtype_mk _))

end LinePackings
