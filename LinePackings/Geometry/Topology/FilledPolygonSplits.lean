module

public import LinePackings.Geometry.InteriorPolygonDiagonals
public import LinePackings.Geometry.SplitBoundaryWitnesses
public import LinePackings.Geometry.Topology.FilledRegionUnions
import Mathlib.Analysis.Convex.Topology

/-! # The actual bounded marked polygon splits into its two filled children

All original clocks, marks, region/component identities and diagonal data
are retained. The same constructed interior chord produces both smaller
boundaries. Their actual bounded regions have disjoint interiors, share
exactly the whole chord in closure, and fill the complete parent closure.
Disk charts remain a separate induction step.
-/

public section

namespace LinePackings

theorem exists_filled_marked_polygon_split {n : ℕ} (hn : 4 ≤ n)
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
      openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ⊆ U ∧
    ∃ m q : ℕ, m = cyclicIndexDistance j k ∧ m+q = n ∧
      3 ≤ m+1 ∧ m+1 < n ∧ 3 ≤ q+1 ∧ q+1 < n ∧
    ∃ c₁ : AddCircle ((m+1 : ℕ) : ℝ) → ℂ, ∃ c₂ : AddCircle ((q+1 : ℕ) : ℝ) → ℂ,
      Topology.IsClosedEmbedding c₁ ∧ Topology.IsClosedEmbedding c₂ ∧
      (∀ x ∈ Set.Icc 0 (m : ℝ), c₁ (x : AddCircle ((m+1 : ℕ) : ℝ)) =
        c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ∧
      (∀ x ∈ Set.Icc 0 (q : ℝ), c₂ (x : AddCircle ((q+1 : ℕ) : ℝ)) =
        c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint k 0)) ∧
      (∀ t : unitInterval, c₁ (cyclicIntervalPoint (Fin.last m) t) =
        AffineMap.lineMap (cyclicPolygon c k) (cyclicPolygon c j) (t : ℝ)) ∧
      (∀ t : unitInterval, c₂ (cyclicIntervalPoint (Fin.last q) t) =
        AffineMap.lineMap (cyclicPolygon c j) (cyclicPolygon c k) (t : ℝ)) ∧
      (∀ i, Set.range (fun t : unitInterval => c₁ (cyclicIntervalPoint i t)) =
        segment ℝ (c₁ (cyclicIntervalPoint i 0)) (c₁ (cyclicIntervalPoint (finRotate (m+1) i) 0))) ∧
      (∀ i, Set.range (fun t : unitInterval => c₂ (cyclicIntervalPoint i t)) =
        segment ℝ (c₂ (cyclicIntervalPoint i 0)) (c₂ (cyclicIntervalPoint (finRotate (q+1) i) 0))) ∧
      (∀ i : Fin (m+1), c₁ (cyclicIntervalPoint i 0) =
        c ((((i.val : ℕ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ∧
      (∀ i : Fin (q+1), c₂ (cyclicIntervalPoint i 0) =
        c ((((i.val : ℕ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint k 0)) ∧
      Set.range c₁ = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
        Set.Icc 0 (m : ℝ) ∪ segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∧
      Set.range c₂ = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
        Set.Icc (m : ℝ) (n : ℝ) ∪ segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∧
      Set.range c₁ ∩ Set.range c₂ = segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∧
      Set.range c₁ ∪ Set.range c₂ = Set.range c ∪ segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∧
      Set.range (cyclicPolygon c₁) ∩ Set.range (cyclicPolygon c₂) = {cyclicPolygon c j,cyclicPolygon c k} ∧
      Set.range (cyclicPolygon c₁) ∪ Set.range (cyclicPolygon c₂) = Set.range (cyclicPolygon c) ∧
      (∀ t : unitInterval, c₁ (cyclicIntervalPoint (Fin.last m) t) =
        c₂ (cyclicIntervalPoint (Fin.last q) (unitInterval.symm t))) ∧
      segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∩ Set.range c =
        {cyclicPolygon c j,cyclicPolygon c k} ∧
    ∃ α₁ : ℂ, α₁ ≠ 0 ∧ Function.Injective (fun i : Fin (m+1) => (α₁*cyclicPolygon c₁ i).im) ∧
    ∃ U₁ V₁ : Set ℂ,
      U₁ = {z | z ∉ Set.range c₁ ∧ polygonRayParity (fun i => α₁*cyclicPolygon c₁ i) (α₁*z) = 1} ∧
      V₁ = {z | z ∉ Set.range c₁ ∧ polygonRayParity (fun i => α₁*cyclicPolygon c₁ i) (α₁*z) = 0} ∧
      IsOpen U₁ ∧ IsOpen V₁ ∧ U₁.Nonempty ∧ V₁.Nonempty ∧ Disjoint U₁ V₁ ∧
      U₁ ∪ V₁ = (Set.range c₁)ᶜ ∧ frontier U₁ = Set.range c₁ ∧ frontier V₁ = Set.range c₁ ∧
      IsCompact (closure U₁) ∧ closure U₁ = V₁ᶜ ∧ closure V₁ = U₁ᶜ ∧
      closure U₁ ∩ closure V₁ = Set.range c₁ ∧ closure U₁ ∪ closure V₁ = Set.univ ∧
      interior (closure U₁) = U₁ ∧ interior (closure V₁) = V₁ ∧
      IsLocallyConstant (fun z : {z : ℂ // z ∉ Set.range c₁} =>
        polygonRayParity (fun i => α₁*cyclicPolygon c₁ i) (α₁*z.val)) ∧
      IsConnected U₁ ∧ IsConnected V₁ ∧ IsPathConnected U₁ ∧ IsPathConnected V₁ ∧ U₁ ≠ V₁ ∧
      ¬ Bornology.IsBounded V₁ ∧
      (∀ z ∈ Set.range c₁, ∀ N : Set ℂ, IsOpen N → z ∈ N →
        ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ N ∧
          IsPathConnected (U₁ ∩ W) ∧ IsPathConnected (V₁ ∩ W)) ∧
      (∀ x ∈ U₁, connectedComponentIn (Set.range c₁)ᶜ x = U₁) ∧
      (∀ x ∈ V₁, connectedComponentIn (Set.range c₁)ᶜ x = V₁) ∧
      (∀ x, x ∉ Set.range c₁ →
        (Bornology.IsBounded (connectedComponentIn (Set.range c₁)ᶜ x) ↔ x ∈ U₁)) ∧
      Set.range (fun x : {z : ℂ // z ∉ Set.range c₁} => connectedComponentIn (Set.range c₁)ᶜ x.val) =
        {U₁,V₁} ∧
    ∃ α₂ : ℂ, α₂ ≠ 0 ∧ Function.Injective (fun i : Fin (q+1) => (α₂*cyclicPolygon c₂ i).im) ∧
    ∃ U₂ V₂ : Set ℂ,
      U₂ = {z | z ∉ Set.range c₂ ∧ polygonRayParity (fun i => α₂*cyclicPolygon c₂ i) (α₂*z) = 1} ∧
      V₂ = {z | z ∉ Set.range c₂ ∧ polygonRayParity (fun i => α₂*cyclicPolygon c₂ i) (α₂*z) = 0} ∧
      IsOpen U₂ ∧ IsOpen V₂ ∧ U₂.Nonempty ∧ V₂.Nonempty ∧ Disjoint U₂ V₂ ∧
      U₂ ∪ V₂ = (Set.range c₂)ᶜ ∧ frontier U₂ = Set.range c₂ ∧ frontier V₂ = Set.range c₂ ∧
      IsCompact (closure U₂) ∧ closure U₂ = V₂ᶜ ∧ closure V₂ = U₂ᶜ ∧
      closure U₂ ∩ closure V₂ = Set.range c₂ ∧ closure U₂ ∪ closure V₂ = Set.univ ∧
      interior (closure U₂) = U₂ ∧ interior (closure V₂) = V₂ ∧
      IsLocallyConstant (fun z : {z : ℂ // z ∉ Set.range c₂} =>
        polygonRayParity (fun i => α₂*cyclicPolygon c₂ i) (α₂*z.val)) ∧
      IsConnected U₂ ∧ IsConnected V₂ ∧ IsPathConnected U₂ ∧ IsPathConnected V₂ ∧ U₂ ≠ V₂ ∧
      ¬ Bornology.IsBounded V₂ ∧
      (∀ z ∈ Set.range c₂, ∀ N : Set ℂ, IsOpen N → z ∈ N →
        ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ N ∧
          IsPathConnected (U₂ ∩ W) ∧ IsPathConnected (V₂ ∩ W)) ∧
      (∀ x ∈ U₂, connectedComponentIn (Set.range c₂)ᶜ x = U₂) ∧
      (∀ x ∈ V₂, connectedComponentIn (Set.range c₂)ᶜ x = V₂) ∧
      (∀ x, x ∉ Set.range c₂ →
        (Bornology.IsBounded (connectedComponentIn (Set.range c₂)ᶜ x) ↔ x ∈ U₂)) ∧
      Set.range (fun x : {z : ℂ // z ∉ Set.range c₂} => connectedComponentIn (Set.range c₂)ᶜ x.val) =
        {U₂,V₂} ∧
      V ⊆ V₁ ∩ V₂ ∧ U₁ ⊆ U ∧ U₂ ⊆ U ∧
      closure U₁ ⊆ closure U ∧ closure U₂ ⊆ closure U ∧ Disjoint U₁ U₂ ∧
      closure U₁ ∩ closure U₂ = segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∧
      closure U₁ ∪ closure U₂ = closure U ∧
      interior (closure U₁ ∪ closure U₂) = U ∧
      U = U₁ ∪ U₂ ∪ openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k) := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  obtain ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,hcompact,hcompU,hcompV,
    hinter,hunion,hintU,hintV,hconstant,hCU,hCV,hPU,hPV,hne,hVunbounded,hgerms,hcomponentU,
    hcomponentV,hcharacterization,hcomponentRange,f,i,hfgeneric,hmin,hi,A,hAo,hAa,hAb,j,k,hjk,
    hnextjk,hnextkj,hdis,hsub,hpos,havoid,hkind,hinside⟩ := exists_cyclicPolygon_interior_diagonal hn c hc hseg
  obtain ⟨m,q,hmdist,hsum,hmlo,hmlt,hqlo,hqlt,c₁,c₂,hc₁,hc₂,hC₁old,hC₂old,hC₁close,hC₂close,
    hC₁seg,hC₂seg,hC₁vertex,hC₂vertex,hC₁range,hC₂range,hCinter,hCunion,hVinter,hVunion,
    hreverse,hDinter⟩ := exists_marked_polygon_split hn c hc hseg j k hjk hnextjk hnextkj havoid
  obtain ⟨α₁,ha₁,hg₁,U₁,V₁,hUF₁,hVF₁,ho₁,he₁,hu₁,hv₁,hd₁,hcover₁,hf₁,hgfront₁,hcompact₁,hclU₁,
    hclV₁,hinter₁,hunion₁,hintU₁,hintV₁,hconstant₁,hCU₁,hCV₁,hPU₁,hPV₁,hne₁,hVU₁,hgerms₁,
    hcomponentU₁,hcomponentV₁,hchar₁,hcompRange₁⟩ := exists_cyclicPolygon_connected_parity_regions hmlo c₁ hc₁ hC₁seg
  obtain ⟨α₂,ha₂,hg₂,U₂,V₂,hUF₂,hVF₂,ho₂,he₂,hu₂,hv₂,hd₂,hcover₂,hf₂,hgfront₂,hcompact₂,hclU₂,
    hclV₂,hinter₂,hunion₂,hintU₂,hintV₂,hconstant₂,hCU₂,hCV₂,hPU₂,hPV₂,hne₂,hVU₂,hgerms₂,
    hcomponentU₂,hcomponentV₂,hchar₂,hcompRange₂⟩ := exists_cyclicPolygon_connected_parity_regions hqlo c₂ hc₂ hC₂seg
  let D := segment ℝ (cyclicPolygon c j) (cyclicPolygon c k)
  have hDcl : D ⊆ closure U := segment_subset_closure_openSegment.trans (closure_mono hinside)
  have hcurve₁ : Set.range c₁ ⊆ Set.range c ∪ D := fun _ h => hCunion ▸ Or.inl h
  have hcurve₂ : Set.range c₂ ⊆ Set.range c ∪ D := fun _ h => hCunion ▸ Or.inr h
  obtain ⟨hVV₁,hU₁U,hcl₁⟩ := child_region_inside_parent hu hcompU hcompV hCV.isPreconnected
    hVunbounded hcurve₁ hDcl hcover₁ hclV₁ (hcompact₁.isBounded.subset subset_closure) hcomponentU₁
  obtain ⟨hVV₂,hU₂U,hcl₂⟩ := child_region_inside_parent hu hcompU hcompV hCV.isPreconnected
    hVunbounded hcurve₂ hDcl hcover₂ hclV₂ (hcompact₂.isBounded.subset subset_closure) hcomponentU₂
  have hwitness := exists_prefix_boundary_point_off_chord (by omega : 2 ≤ n)
    (by omega : 1 ≤ m) c hc.injective j k hnextjk c₁ hC₁old hDinter
  have hchildDis := bounded_child_regions_disjoint hu hU₁U hU₂U hCunion hCinter hcover₁ hcover₂
    ho₂ he₂ hd₂ hCU₁.isPreconnected hf₁ hf₂ hwitness
  have hclosedInter := closure_inter_of_disjoint_open_frontiers ho₁ ho₂ hchildDis hf₁ hf₂ hCinter
  have hshared := shared_boundary_interior_closed_union hmlo c₁ hc₁.injective hC₁seg ho hu hfU hDcl
    hCunion hCinter ho₁ he₁ hd₁ hcover₁ hf₁ hgfront₁ ho₂ he₂ hd₂ hcover₂ hf₂ hgfront₂ hchildDis
  have hclosedUnion := closed_child_union_fills_parent ho hCU.isPreconnected hfU ho₁ hu₁ hU₁U hU₂U
    hf₁ hf₂ hCunion hshared
  have hfilledInterior : interior (closure U₁ ∪ closure U₂) = U := by rw [hclosedUnion,hintU]
  have hopenFill : U = U₁ ∪ U₂ ∪ (D \ Set.range c) := by
    ext x
    constructor
    · intro hx
      have hnot : x ∉ Set.range c := by
        have hm : x ∈ U ∪ V := Or.inl hx
        rw [hu] at hm
        exact hm
      have hm := subset_closure hx
      rw [← hclosedUnion,closure_eq_self_union_frontier U₁,closure_eq_self_union_frontier U₂,hf₁,hf₂] at hm
      rcases hm with (hx₁ | hxB₁) | (hx₂ | hxB₂)
      · exact Or.inl (Or.inl hx₁)
      · have hxBD : x ∈ Set.range c ∪ D := hCunion ▸ Or.inl hxB₁
        exact Or.inr ⟨hxBD.resolve_left hnot,hnot⟩
      · exact Or.inl (Or.inr hx₂)
      · have hxBD : x ∈ Set.range c ∪ D := hCunion ▸ Or.inr hxB₂
        exact Or.inr ⟨hxBD.resolve_left hnot,hnot⟩
    · rintro ((hx₁ | hx₂) | ⟨hxD,hxnot⟩)
      · exact hU₁U hx₁
      · exact hU₂U hx₂
      · have hm := hDcl hxD
        rw [closure_eq_self_union_frontier,hfU] at hm
        exact hm.resolve_right hxnot
  have hDdiff : D \ Set.range c = openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k) :=
    segment_sdiff_eq_openSegment_of_avoids _ _ _
      ⟨cyclicIntervalPoint j 0,rfl⟩ ⟨cyclicIntervalPoint k 0,rfl⟩ havoid
  rw [hDdiff] at hopenFill
  exact ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,hcompact,hcompU,hcompV,
    hinter,hunion,hintU,hintV,hconstant,hCU,hCV,hPU,hPV,hne,hVunbounded,hgerms,hcomponentU,
    hcomponentV,hcharacterization,hcomponentRange,f,i,hfgeneric,hmin,hi,A,hAo,hAa,hAb,j,k,hjk,
    hnextjk,hnextkj,hdis,hsub,hpos,havoid,hkind,hinside,m,q,hmdist,hsum,hmlo,hmlt,hqlo,hqlt,c₁,
    c₂,hc₁,hc₂,hC₁old,hC₂old,hC₁close,hC₂close,hC₁seg,hC₂seg,hC₁vertex,hC₂vertex,hC₁range,
    hC₂range,hCinter,hCunion,hVinter,hVunion,hreverse,hDinter,α₁,ha₁,hg₁,U₁,V₁,hUF₁,hVF₁,ho₁,
    he₁,hu₁,hv₁,hd₁,hcover₁,hf₁,hgfront₁,hcompact₁,hclU₁,hclV₁,hinter₁,hunion₁,hintU₁,hintV₁,
    hconstant₁,hCU₁,hCV₁,hPU₁,hPV₁,hne₁,hVU₁,hgerms₁,hcomponentU₁,hcomponentV₁,hchar₁,
    hcompRange₁,α₂,ha₂,hg₂,U₂,V₂,hUF₂,hVF₂,ho₂,he₂,hu₂,hv₂,hd₂,hcover₂,hf₂,hgfront₂,hcompact₂,
    hclU₂,hclV₂,hinter₂,hunion₂,hintU₂,hintV₂,hconstant₂,hCU₂,hCV₂,hPU₂,hPV₂,hne₂,hVU₂,hgerms₂,
    hcomponentU₂,hcomponentV₂,hchar₂,hcompRange₂,
    (fun _ h => ⟨hVV₁ h,hVV₂ h⟩),hU₁U,hU₂U,hcl₁,hcl₂,hchildDis,hclosedInter,hclosedUnion,
    hfilledInterior,hopenFill⟩

end LinePackings
