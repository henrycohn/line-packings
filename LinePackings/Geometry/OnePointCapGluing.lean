module

public import LinePackings.Geometry.CompactCoverHomeomorph
public import LinePackings.Geometry.OnePointConvexCap

/-! # Extending the supplied planar patch across its whole convex cap

The cap map is supplied with its complete exterior image and fixed boundary.
The resulting whole-space homeomorphism agrees with the original planar
coordinates at every point of the original patch.
-/

public section

namespace LinePackings

theorem cap_mem_finite_closed_iff_frontier {C : Set ℂ} (hC : IsClosed C)
    (R : C → OnePoint ℂ)
    (hinterior : R '' {z : C | z.val ∈ interior C} = ((↑) '' C)ᶜ)
    (hfix : ∀ z : C, z.val ∈ frontier C → R z = (z.val : OnePoint ℂ)) (z : C) :
    R z ∈ ((↑) '' C : Set (OnePoint ℂ)) ↔ z.val ∈ frontier C := by
  constructor
  · intro hz
    by_contra hnot
    have hint : z.val ∈ interior C := by
      by_contra hnint
      apply hnot
      rw [frontier,hC.closure_eq]
      exact ⟨z.property,hnint⟩
    have hout : R z ∈ ((↑) '' C : Set (OnePoint ℂ))ᶜ :=
      hinterior ▸ Set.mem_image_of_mem R hint
    exact hout hz
  · intro hz
    rw [hfix z hz]
    exact Set.mem_image_of_mem _ z.property

theorem exists_onePoint_compactCover_extension {X : Type*}
    [TopologicalSpace X] [T2Space X]
    (s t : Set X) (hs : IsCompact s) (ht : IsCompact t) (hcover : s ∪ t = Set.univ)
    {C : Set ℂ} (hC : IsCompact C) (J : s ≃ₜ C) (H : t ≃ₜ C)
    (hmatch : ∀ (x : s) (y : t), x.val = y.val → J x = H y)
    (hboundary : ∀ y : t, y.val ∈ s ↔ (H y).val ∈ frontier C)
    (R : C → OnePoint ℂ) (hR : Topology.IsClosedEmbedding R)
    (hrange : Set.range R = ((↑) '' interior C)ᶜ)
    (hinterior : R '' {z : C | z.val ∈ interior C} = ((↑) '' C)ᶜ)
    (hfix : ∀ z : C, z.val ∈ frontier C → R z = (z.val : OnePoint ℂ)) :
    ∃ e : X ≃ₜ OnePoint ℂ,
      (∀ x : s, e x.val = ((J x).val : OnePoint ℂ)) ∧
      ∀ y : t, e y.val = R (H y) := by
  let f (x : s) : OnePoint ℂ := ↑(J x).val
  let g : t → OnePoint ℂ := R ∘ H
  have hfrange : Set.range f = (↑) '' C := by
    change Set.range (((↑) : ℂ → OnePoint ℂ) ∘ (Subtype.val : C → ℂ) ∘ J) = _
    rw [Set.range_comp,Set.range_comp,Set.range_eq_univ.mpr J.surjective,
      Set.image_univ,Subtype.range_coe_subtype]
    rfl
  have hgrange : Set.range g = Set.range R := by
    change Set.range (R ∘ H) = _
    rw [Set.range_comp,Set.range_eq_univ.mpr H.surjective,Set.image_univ]
  have hfg (x : s) (y : t) (hxy : x.val = y.val) : f x = g y := by
    have hy : y.val ∈ s := hxy ▸ x.property
    change ((J x).val : OnePoint ℂ) = R (H y)
    rw [hmatch x y hxy,hfix _ ((hboundary y).mp hy)]
  have hcross (y : t) : g y ∈ Set.range f ↔ y.val ∈ s := by
    rw [hfrange]
    exact (cap_mem_finite_closed_iff_frontier hC.isClosed R hinterior hfix (H y)).trans
      (hboundary y).symm
  have hcoverage : Set.range f ∪ Set.range g = Set.univ := by
    rw [hfrange,hgrange,hrange]
    ext z
    constructor
    · intro _
      exact Set.mem_univ z
    · intro _
      by_cases hz : z ∈ ((↑) '' interior C : Set (OnePoint ℂ))
      · exact Or.inl (Set.image_mono interior_subset hz)
      · exact Or.inr hz
  exact exists_homeomorph_compactCover s t hs ht hcover f g
    (OnePoint.continuous_coe.comp (continuous_subtype_val.comp J.continuous))
    (hR.continuous.comp H.continuous)
    (OnePoint.coe_injective.comp (Subtype.val_injective.comp J.injective))
    (hR.injective.comp H.injective) hfg hcross hcoverage

end LinePackings
