module

public import LinePackings.Geometry.Contact.ContactCapExtension

/-! # The whole-sphere cap extension preserves every point of the supplied curve -/

public section

namespace LinePackings

theorem contact_cap_extension_curve {N : ℕ} {A : Type*} [TopologicalSpace A] (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P})
    (J : contactFacetPatch P F₀ ≃ₜ A) (a : A → ℂ)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (hT : ∀ x : contactFacetPatch P F₀,
      T (contactCoreBoundaryProjection P hc hstar
        ⟨x.val,contactFacetPatch_subset_frontier P F₀ x.property⟩) = (a (J x) : OnePoint ℂ))
    {D : Type*} (F : D → UnitSphere (Space 3)) (Q : D → contactFacetPatch P F₀)
    (hQ : ∀ z, NormedSpace.normalize (Q z).val = (F z).val) :
    ∀ z, T (F z) = (a (J (Q z)) : OnePoint ℂ) := by
  intro z
  have hz : contactCoreBoundaryProjection P hc hstar
      ⟨(Q z).val,contactFacetPatch_subset_frontier P F₀ (Q z).property⟩ = F z :=
    Subtype.ext (hQ z)
  exact hz ▸ hT (Q z)

end LinePackings
