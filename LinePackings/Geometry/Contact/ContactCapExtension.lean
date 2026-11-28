module

public import LinePackings.Geometry.OnePointCapGluing
public import LinePackings.Geometry.Contact.ContactPlanarCurves

/-! # Extending the same actual affine Schlegel patch over the omitted cap

The original planar patch coordinates are preserved pointwise. The entire
other cap fills exactly their compactified exterior, and all common-boundary
points have their original finite coordinates. The full sphere is retained.
-/

public section

namespace LinePackings

theorem exists_contact_cap_extension {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P})
    (φ : ℂ →ᵃⁱ[ℝ] Space 3) (K : Set ℂ) (hK : K.Finite) (hcard : 3 ≤ K.ncard)
    (r : ℝ) (hnorm : ∀ z ∈ K, ‖z‖ = r) (himage : φ '' convexHull ℝ K = F₀.val)
    (J : contactFacetPatch P F₀ ≃ₜ convexHull ℝ K)
    (hJfix : ∀ x : contactFacetPatch P F₀, x.val ∈ F₀.val → φ (J x).val = x.val) :
    ∃ H : F₀.val ≃ₜ convexHull ℝ K,
      (∀ y, φ (H y).val = y.val) ∧
    ∃ R : convexHull ℝ K → OnePoint ℂ,
      Topology.IsClosedEmbedding R ∧
      Set.range R = ((↑) '' interior (convexHull ℝ K))ᶜ ∧
      R '' {z : convexHull ℝ K | z.val ∈ interior (convexHull ℝ K)} = ((↑) '' convexHull ℝ K)ᶜ ∧
      (∀ z : convexHull ℝ K, z.val ∈ frontier (convexHull ℝ K) → R z = (z.val : OnePoint ℂ)) ∧
    ∃ E : {x : Space 3 // x ∈ frontier (contactCoreHull P)} ≃ₜ OnePoint ℂ,
      (∀ x : contactFacetPatch P F₀,
        E ⟨x.val,contactFacetPatch_subset_frontier P F₀ x.property⟩ = ((J x).val : OnePoint ℂ)) ∧
      (∀ y : F₀.val, E ⟨y.val,contactCoreFacet_subset_frontier P F₀.property y.property⟩ = R (H y)) ∧
    ∃ T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ,
      (∀ x, T (contactCoreBoundaryProjection P hc hstar x) = E x) ∧
      ∀ x : contactFacetPatch P F₀,
        T (contactCoreBoundaryProjection P hc hstar
          ⟨x.val,contactFacetPatch_subset_frontier P F₀ x.property⟩) = ((J x).val : OnePoint ℂ) := by
  let C := convexHull ℝ K
  have hC : IsCompact C := hK.isCompact_convexHull ℝ
  let H : F₀.val ≃ₜ C :=
    ((φ.isometry.isEmbedding.homeomorphImage C).trans (Homeomorph.setCongr himage)).symm
  have hH (y : F₀.val) : φ (H y).val = y.val := by
    have heq := H.symm_apply_apply y
    exact congrArg Subtype.val heq
  have hspan : affineSpan ℝ C = ⊤ := by
    rw [affineSpan_convexHull]
    exact affineSpan_circle_generators_eq_top hK hcard hnorm
  have hfront : intrinsicFrontier ℝ F₀.val = φ '' frontier C := by
    rw [← himage,φ.intrinsicFrontier_image,intrinsicFrontier_eq_frontier_of_affineSpan_eq_top hspan]
  obtain ⟨_,_,_,_,_,_,_,_,_,R,hR,_,hRrange,hRint,hRfix⟩ :=
    exists_convex_onePoint_cap hC (convex_convexHull ℝ K) (circleHull_interior_nonempty hK hcard hnorm)
  let X := {x : Space 3 // x ∈ frontier (contactCoreHull P)}
  have hX : IsCompact (frontier (contactCoreHull P)) :=
    (isCompact_contactCoreHull P).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (isCompact_contactCoreHull P).isClosed.closure_subset)
  let : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let s : Set X := {x | x.val ∈ contactFacetPatch P F₀}
  let t : Set X := {x | x.val ∈ F₀.val}
  have hs : IsCompact s := ((isCompact_contactFacetPatch P F₀).isClosed.preimage continuous_subtype_val).isCompact
  have ht : IsCompact t := ((contactCoreFacet_isCompact P F₀.property).isClosed.preimage continuous_subtype_val).isCompact
  have hcover : s ∪ t = Set.univ := by
    ext x
    constructor
    · intro _
      exact Set.mem_univ x
    · intro _
      exact (Set.ext_iff.mp (contactFacetPatch_union_facet P hc hstar F₀) x.val).mpr x.property
  have hinc : Topology.IsEmbedding (Subtype.val : X → Space 3) := .subtypeVal
  let b : s ≃ₜ contactFacetPatch P F₀ := hinc.homeomorphOfSubsetRange
    (fun x hx => ⟨⟨x,contactFacetPatch_subset_frontier P F₀ hx⟩,rfl⟩)
  let d : t ≃ₜ F₀.val := hinc.homeomorphOfSubsetRange
    (fun x hx => ⟨⟨x,contactCoreFacet_subset_frontier P F₀.property hx⟩,rfl⟩)
  have hboundary (y : t) : y.val ∈ s ↔ (H (d y)).val ∈ frontier C := by
    have hmem : y.val.val ∈ intrinsicFrontier ℝ F₀.val ↔ (H (d y)).val ∈ frontier C := by
      rw [hfront]
      constructor
      · rintro ⟨z,hz,heq⟩
        have hzval : z = (H (d y)).val := φ.injective (heq.trans (hH (d y)).symm)
        exact hzval ▸ hz
      · intro hz
        exact ⟨(H (d y)).val,hz,hH (d y)⟩
    rw [← hmem]
    change y.val.val ∈ contactFacetPatch P F₀ ↔ y.val.val ∈ intrinsicFrontier ℝ F₀.val
    rw [← contactFacetPatch_inter_facet P hc hstar F₀]
    exact ⟨fun h => ⟨h,y.property⟩,fun h => h.1⟩
  have hmatch (x : s) (y : t) (hxy : x.val = y.val) : J (b x) = H (d y) := by
    apply Subtype.ext
    apply φ.injective
    have hval : x.val.val = y.val.val := congrArg Subtype.val hxy
    have hxcap : (b x).val ∈ F₀.val := by change x.val.val ∈ F₀.val; rw [hval]; exact y.property
    exact (hJfix (b x) hxcap).trans (hval.trans (hH (d y)).symm)
  obtain ⟨E,hEs,hEt⟩ := exists_onePoint_compactCover_extension s t hs ht hcover hC
    (b.trans J) (d.trans H) hmatch hboundary R hR hRrange hRint hRfix
  have hEB (x : contactFacetPatch P F₀) :
      E ⟨x.val,contactFacetPatch_subset_frontier P F₀ x.property⟩ = ((J x).val : OnePoint ℂ) := by
    let x' : s := ⟨⟨x.val,contactFacetPatch_subset_frontier P F₀ x.property⟩,x.property⟩
    have heq : b x' = x := Subtype.ext rfl
    have h := hEs x'
    change E x'.val = ((J (b x')).val : OnePoint ℂ) at h
    rw [heq] at h
    exact h
  have hED (y : F₀.val) : E ⟨y.val,contactCoreFacet_subset_frontier P F₀.property y.property⟩ = R (H y) :=
    by
      let y' : t := ⟨⟨y.val,contactCoreFacet_subset_frontier P F₀.property y.property⟩,y.property⟩
      have heq : d y' = y := Subtype.ext rfl
      have h := hEt y'
      change E y'.val = R (H (d y')) at h
      rw [heq] at h
      exact h
  let A := IsHomeomorph.homeomorph (contactCoreBoundaryProjection P hc hstar)
    (isHomeomorph_contactCoreBoundaryProjection P hc hstar)
  let T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ := A.symm.trans E
  have hT (x : X) : T (contactCoreBoundaryProjection P hc hstar x) = E x := by
    change E (A.symm (A x)) = E x
    rw [A.symm_apply_apply]
  exact ⟨H,hH,R,hR,hRrange,hRint,hRfix,E,hEB,hED,T,hT,fun x => (hT _).trans (hEB x)⟩

end LinePackings
