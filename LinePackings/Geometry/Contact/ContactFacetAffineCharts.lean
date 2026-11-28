module

public import LinePackings.Geometry.Contact.ContactFacetCircle
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # The whole actual facet as its original affine polygon in the complex plane

The existing affine isometry, all facet generators and their whole convex
hull are retained. The homeomorphism acts by that same affine isometry on
every point, not by a nonlinear disk chart.
-/

public section

namespace LinePackings

theorem exists_contactCoreFacet_affine_homeomorph {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ (φ : ℂ →ᵃⁱ[ℝ] Space 3) (r : ℝ) (K : Set ℂ), 0 < r ∧ K.Finite ∧ 3 ≤ K.ncard ∧
      (∀ z ∈ K, ‖z‖ = r) ∧ Set.range φ = (affineSpan ℝ F : Set (Space 3)) ∧
      φ '' K = contactCorePoints P ∩ F ∧ φ '' convexHull ℝ K = F ∧
      ∃ e : convexHull ℝ K ≃ₜ F,
        (∀ z, (e z).val = φ z.val) ∧ ∀ y, φ (e.symm y).val = y.val := by
  obtain ⟨φ,r,K,hr,hK,hcard,hnorm,hrange,hgenerators,himage⟩ :=
    exists_contactCoreFacet_circle_chart P hc hstar hF
  let e : convexHull ℝ K ≃ₜ F :=
    (φ.isometry.isEmbedding.homeomorphImage (convexHull ℝ K)).trans (Homeomorph.setCongr himage)
  have hvalue (z : convexHull ℝ K) : (e z).val = φ z.val := rfl
  refine ⟨φ,r,K,hr,hK,hcard,hnorm,hrange,hgenerators,himage,e,hvalue,?_⟩
  intro y
  have h := hvalue (e.symm y)
  rw [e.apply_symm_apply] at h
  exact h.symm

end LinePackings
