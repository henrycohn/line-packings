module

public import LinePackings.Geometry.Topology.CyclicCornerDiagonals
public import LinePackings.Geometry.CornerInteriorPropagation

/-! # An actual proper diagonal inside the original bounded component

The entire connected parity-region payload and extreme-corner/diagonal data
are retained. Both actual construction cases prove interior containment;
no inside-diagonal, bounded-side or filled-child witness is a new input.
-/

public section

namespace LinePackings

theorem exists_cyclicPolygon_interior_diagonal {n : ℕ} (hn : 4 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0))) :
    ∃ α : ℂ, α ≠ 0 ∧ Function.Injective (fun i : Fin n => (α*cyclicPolygon c i).im) ∧
    ∃ U V : Set ℂ,
      U = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 1} ∧
      V = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 0} ∧
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧
      U ∪ V = (Set.range c)ᶜ ∧ frontier U = Set.range c ∧ frontier V = Set.range c ∧
      IsCompact (closure U) ∧ closure U = Vᶜ ∧ closure V = Uᶜ ∧
      closure U ∩ closure V = Set.range c ∧ closure U ∪ closure V = Set.univ ∧
      interior (closure U) = U ∧ interior (closure V) = V ∧
      IsLocallyConstant (fun z : {z : ℂ // z ∉ Set.range c} =>
        polygonRayParity (fun i => α*cyclicPolygon c i) (α*z.val)) ∧
      IsConnected U ∧ IsConnected V ∧ IsPathConnected U ∧ IsPathConnected V ∧ U ≠ V ∧
      ¬ Bornology.IsBounded V ∧
      (∀ z ∈ Set.range c, ∀ N : Set ℂ, IsOpen N → z ∈ N →
        ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ N ∧
          IsPathConnected (U ∩ W) ∧ IsPathConnected (V ∩ W)) ∧
      (∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U) ∧
      (∀ x ∈ V, connectedComponentIn (Set.range c)ᶜ x = V) ∧
      (∀ x, x ∉ Set.range c →
        (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U)) ∧
      Set.range (fun x : {z : ℂ // z ∉ Set.range c} => connectedComponentIn (Set.range c)ᶜ x.val) =
        {U,V} ∧
    ∃ f : ℂ →ₗ[ℝ] ℝ, ∃ i : Fin n,
      Function.Injective (fun j => f (cyclicPolygon c j)) ∧
      (∀ j, j ≠ i → f (cyclicPolygon c i) < f (cyclicPolygon c j)) ∧
      AffineIndependent ℝ ![cyclicPolygon c ((finRotate n).symm i),
        cyclicPolygon c i,cyclicPolygon c (finRotate n i)] ∧
    ∃ A : ℂ ≃ᵃ[ℝ] ℝ × ℝ,
      A (cyclicPolygon c i) = (0,0) ∧
      A (cyclicPolygon c ((finRotate n).symm i)) = (1,0) ∧
      A (cyclicPolygon c (finRotate n i)) = (0,1) ∧
    ∃ j k : Fin n, j ≠ k ∧ finRotate n j ≠ k ∧ finRotate n k ≠ j ∧
      Disjoint (openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k))
        ((cyclicPolygon c).boundary ℝ) ∧
      segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ⊆
        convexHull ℝ {cyclicPolygon c ((finRotate n).symm i),
          cyclicPolygon c i,cyclicPolygon c (finRotate n i)} ∧
      (∀ z ∈ openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k),
        0 < (A z).1 ∧ 0 < (A z).2) ∧
      Disjoint (openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k)) (Set.range c) ∧
      (j = i ∨ Disjoint {z : ℂ | 0 < (A z).1 ∧ 0 < (A z).2 ∧ (A z).1+(A z).2 < 1}
        (Set.range c)) ∧
      openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ⊆ U := by
  obtain ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,hcompact,
    hcompU,hcompV,hinter,hunion,hintU,hintV,hconstant,hCU,hCV,hPU,hPV,hne,hVunbounded,
    hgerms,hcomponentU,hcomponentV,hcharacterization,hcomponentRange⟩ :=
    exists_cyclicPolygon_connected_parity_regions (by omega : 3 ≤ n) c hc hseg
  obtain ⟨f,i,hfgeneric,hmin,hi,A,hAo,hAa,hAb,j,k,hjk,hnextjk,hnextkj,hdis,hsub,hpos,havoid,hkind⟩ :=
    exists_cyclicPolygon_corner_diagonal hn c hc.injective hseg
  have hbounded : Bornology.IsBounded U := hcompact.isBounded.subset subset_closure
  obtain ⟨_,r,hr,_,hside,_⟩ := exists_extreme_corner_region_square (by omega : 3 ≤ n)
    c hseg U V ho he hd hu hfU hfV hbounded hcomponentU f i hmin A hAo hAa hAb
  have hinside : openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ⊆ U := by
    rcases hkind with hradial | hempty
    · subst j
      exact radial_diagonal_subset_of_corner_square hcomponentU A (cyclicPolygon c i)
        (cyclicPolygon c k) hAo hr hside havoid hpos
    · have hHull : A '' convexHull ℝ {cyclicPolygon c ((finRotate n).symm i),cyclicPolygon c i,
          cyclicPolygon c (finRotate n i)} = convexHull ℝ {(1,0),(0,0),(0,1)} := by
        change A.toAffineMap '' _ = _
        rw [A.toAffineMap.image_convexHull]
        simp only [Set.image_insert_eq,Set.image_singleton]
        change convexHull ℝ {A (cyclicPolygon c ((finRotate n).symm i)),A (cyclicPolygon c i),
          A (cyclicPolygon c (finRotate n i))} = _
        rw [hAa,hAo,hAb]
      intro z hz
      have hzpos := hpos z hz
      have hzHull := Set.mem_image_of_mem A (hsub (openSegment_subset_segment ℝ _ _ hz))
      rw [hHull,← corner_triangle_eq_convexHull] at hzHull
      have hzcl := positive_corner_triangle_subset_closure_region hcomponentU A (cyclicPolygon c i)
        hAo hr hside hempty z hzpos.1 hzpos.2 hzHull.2.2
      rw [closure_eq_self_union_frontier,hfU] at hzcl
      exact hzcl.resolve_right (fun hzC => Set.disjoint_left.mp havoid hz hzC)
  exact ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,hcompact,
    hcompU,hcompV,hinter,hunion,hintU,hintV,hconstant,hCU,hCV,hPU,hPV,hne,hVunbounded,
    hgerms,hcomponentU,hcomponentV,hcharacterization,hcomponentRange,
    f,i,hfgeneric,hmin,hi,A,hAo,hAa,hAb,j,k,hjk,hnextjk,hnextkj,hdis,hsub,hpos,havoid,hkind,hinside⟩

end LinePackings
