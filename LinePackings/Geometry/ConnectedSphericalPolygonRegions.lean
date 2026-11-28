module

public import LinePackings.Geometry.Spherical.SphericalPolygonRegions
public import LinePackings.Geometry.ConnectedPolygonRegions
public import LinePackings.Geometry.Topology.OpenEmbeddingBoundaries
public import LinePackings.Geometry.Spherical.UnitSphere
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # The two actual complementary components of the same spherical curve

The bounded planar closure embeds into the one-point compactification.
Its open complement contains infinity and has the same entire frontier.
The given whole-sphere map transports the regions and every boundary point.
Both regions are proved connected and are exactly the two complementary
components. Disk charts and antipodal exchange remain separate obligations.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem infty_mem_closure_coe_iff_not_isBounded (V : Set ℂ) :
    (∞ : OnePoint ℂ) ∈ closure (((↑) : ℂ → OnePoint ℂ) '' V) ↔ ¬ Bornology.IsBounded V := by
  constructor
  · intro hInfinity hbounded
    have hclosed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closure V) :=
      (hbounded.isCompact_closure.image OnePoint.continuous_coe).isClosed
    have hsub : closure (((↑) : ℂ → OnePoint ℂ) '' V) ⊆ (↑) '' closure V :=
      closure_minimal (Set.image_mono subset_closure) hclosed
    exact OnePoint.infty_notMem_image_coe (hsub hInfinity)
  · intro hunbounded
    by_contra hnot
    have hcompact : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹'
        closure (((↑) : ℂ → OnePoint ℂ) '' V)) :=
      ((OnePoint.isClosed_iff_of_notMem hnot).mp isClosed_closure).2
    exact hunbounded (hcompact.isBounded.subset (fun z hz =>
      subset_closure (Set.mem_image_of_mem _ hz)))

theorem exists_sphericalPolygon_connected_parity_regions {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (hn : 3 ≤ n) (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0)))
    (F : AddCircle (n : ℝ) → UnitSphere E) (T : UnitSphere E ≃ₜ OnePoint ℂ)
    (hTF : ∀ z, T (F z) = (c z : OnePoint ℂ)) :
    ∃ α : ℂ, α ≠ 0 ∧ Function.Injective (fun i : Fin n => (α*cyclicPolygon c i).im) ∧
    ∃ U V : Set ℂ, ∃ S₁ S₂ : Set (UnitSphere E),
      U = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 1} ∧
      V = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 0} ∧
      IsOpen U ∧ IsOpen V ∧ frontier U = Set.range c ∧ frontier V = Set.range c ∧
      IsCompact (closure U) ∧
      S₁ = T ⁻¹' ((↑) '' U) ∧ S₂ = (T ⁻¹' ((↑) '' closure U))ᶜ ∧
      T '' S₁ = (↑) '' U ∧ T '' S₂ = ((↑) '' closure U)ᶜ ∧
      ((↑) : ℂ → OnePoint ℂ) ⁻¹' (T '' S₂) = V ∧
      IsOpen S₁ ∧ IsOpen S₂ ∧ S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧
      S₁ ∪ S₂ = (Set.range F)ᶜ ∧ frontier S₁ = Set.range F ∧ frontier S₂ = Set.range F ∧
      IsCompact (closure S₁) ∧ IsCompact (closure S₂) ∧
      closure S₁ ∩ closure S₂ = Set.range F ∧ closure S₁ ∪ closure S₂ = Set.univ ∧
      interior (closure S₁) = S₁ ∧ interior (closure S₂) = S₂ ∧
      T.symm ∞ ∈ S₂ ∧ T.symm ∞ ∉ closure S₁ ∧
      IsConnected U ∧ IsConnected V ∧ IsPathConnected U ∧ IsPathConnected V ∧
      ¬ Bornology.IsBounded V ∧ IsConnected S₁ ∧ IsConnected S₂ ∧ S₁ ≠ S₂ ∧
      (∀ x ∈ S₁, connectedComponentIn (Set.range F)ᶜ x = S₁) ∧
      (∀ x ∈ S₂, connectedComponentIn (Set.range F)ᶜ x = S₂) ∧
      Set.range (fun x : {z : UnitSphere E // z ∉ Set.range F} =>
        connectedComponentIn (Set.range F)ᶜ x.val) = {S₁,S₂} := by
  obtain ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,
    hcompact,hcompU,hcompV,_,_,hintU,_,_,hCU,hCV,hPU,hPV,_,hVunbounded,_,_,_,_,_⟩ :=
    exists_cyclicPolygon_connected_parity_regions hn c hc hseg
  let K : Set (OnePoint ℂ) := (↑) '' closure U
  let O : Set (OnePoint ℂ) := (↑) '' U
  have hKcompact : IsCompact K := hcompact.image OnePoint.continuous_coe
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hOopen : IsOpen O := OnePoint.isOpen_image_coe.mpr ho
  have hKO : interior K = O := by
    rw [← image_interior_of_isOpenEmbedding OnePoint.isOpenEmbedding_coe, hintU]
  have hclO : closure O = K := by
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.image_mono subset_closure) hKclosed
    · exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hfclU : frontier (closure U) = Set.range c := by
    rw [isClosed_closure.frontier_eq,hintU,← ho.frontier_eq,hfU]
  have hfK : frontier K = (↑) '' Set.range c := by
    rw [← hfclU]
    exact (image_frontier_of_isOpenEmbedding OnePoint.isOpenEmbedding_coe hKclosed).symm
  have hfO : frontier O = (↑) '' Set.range c := by
    rw [hOopen.frontier_eq,hclO,← hKO,← hKclosed.frontier_eq,hfK]
  have hdis : Disjoint O Kᶜ := by
    apply Set.disjoint_left.mpr
    rintro z ⟨u,hu,rfl⟩ hnot
    exact hnot (Set.mem_image_of_mem _ (subset_closure hu))
  have hcov : O ∪ Kᶜ = ((↑) '' Set.range c)ᶜ := by
    rw [← hfK,hKclosed.frontier_eq,hKO]
    ext z
    simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_sdiff]
    tauto
  have hclP : closure Kᶜ = Oᶜ := by rw [closure_compl,hKO]
  have hinter : closure O ∩ closure Kᶜ = (↑) '' Set.range c := by
    rw [hclO,hclP,← Set.sdiff_eq,← hKO,← hKclosed.frontier_eq,hfK]
  have hcover : closure O ∪ closure Kᶜ = Set.univ := by
    ext z
    constructor
    · intro _; exact Set.mem_univ z
    · intro _
      by_cases hzO : z ∈ O
      · exact Or.inl (subset_closure hzO)
      · right; rw [hclP]; exact hzO
  have hintO : interior (closure O) = O := by rw [hclO,hKO]
  have hintP : interior (closure Kᶜ) = Kᶜ := by rw [hclP,interior_compl,hclO]
  have hTO : T ⁻¹' ((↑) '' Set.range c) = Set.range F := by
    ext x
    constructor
    · rintro ⟨z,⟨t,rfl⟩,heq⟩
      exact ⟨t,T.injective ((hTF t).trans heq)⟩
    · rintro ⟨t,rfl⟩
      exact ⟨c t,Set.mem_range_self t,(hTF t).symm⟩
  let S₁ := T ⁻¹' O
  let S₂ := T ⁻¹' Kᶜ
  have hS₁ : IsOpen S₁ := hOopen.preimage T.continuous
  have hS₂ : IsOpen S₂ := hKclosed.isOpen_compl.preimage T.continuous
  have hScl₁ : closure S₁ = T ⁻¹' K := by rw [← T.preimage_closure,hclO]
  have hScl₂ : closure S₂ = T ⁻¹' Oᶜ := by rw [← T.preimage_closure,hclP]
  have hcomp (A : Set (OnePoint ℂ)) (hA : IsCompact A) : IsCompact (T ⁻¹' A) := by
    have himg : T ⁻¹' A = T.symm '' A := by
      rw [T.symm.image_eq_preimage_symm,Homeomorph.symm_symm]
    rw [himg]
    exact hA.image T.symm.continuous
  have himage₁ : T '' S₁ = O := T.surjective.image_preimage O
  have himage₂ : T '' S₂ = Kᶜ := T.surjective.image_preimage Kᶜ
  have hfinite : ((↑) : ℂ → OnePoint ℂ) ⁻¹' Kᶜ = V := by
    rw [Set.preimage_compl,Set.preimage_image_eq _ OnePoint.coe_injective,hcompU,compl_compl]
  have hInfinity : (∞ : OnePoint ℂ) ∉ K := OnePoint.infty_notMem_image_coe
  have hpre (D : Set (OnePoint ℂ)) : T ⁻¹' D = T.symm '' D := by
    rw [T.symm.image_eq_preimage_symm,Homeomorph.symm_symm]
  have hSC₁ : IsConnected S₁ := by
    change IsConnected (T ⁻¹' O)
    rw [hpre]
    exact (hCU.image ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe.continuousOn).image
      T.symm T.symm.continuous.continuousOn
  have hKV : Kᶜ = (↑) '' V ∪ {∞} := by
    change ((↑) '' closure U : Set (OnePoint ℂ))ᶜ = _
    rw [OnePoint.compl_image_coe,hcompU,compl_compl]
  have hPconn : IsConnected Kᶜ := by
    apply (hCV.image ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe.continuousOn).subset_closure
    · rw [hKV]; exact Set.subset_union_left
    · rw [hKV]
      rintro x (hx | hx)
      · exact subset_closure hx
      · rw [Set.mem_singleton_iff.mp hx]
        exact (infty_mem_closure_coe_iff_not_isBounded V).mpr hVunbounded
  have hSC₂ : IsConnected S₂ := by
    change IsConnected (T ⁻¹' Kᶜ)
    rw [hpre]
    exact hPconn.image T.symm T.symm.continuous.continuousOn
  have hSdis : Disjoint S₁ S₂ := hdis.preimage T
  have hScover : S₁ ∪ S₂ = (Set.range F)ᶜ := by
    change T ⁻¹' O ∪ T ⁻¹' Kᶜ = _
    rw [← Set.preimage_union,hcov,Set.preimage_compl,hTO]
  have hSneq : S₁ ≠ S₂ := by
    intro hbad
    obtain ⟨x,hx⟩ := hSC₁.nonempty
    exact Set.disjoint_left.mp hSdis hx (hbad ▸ hx)
  have hcomponent₁ (x : UnitSphere E) (hx : x ∈ S₁) :
      connectedComponentIn (Set.range F)ᶜ x = S₁ := by
    rw [← hScover]
    exact connectedComponentIn_union_eq_of_isOpen_disjoint hS₁ hS₂ hSdis hSC₁.isPreconnected hx
  have hcomponent₂ (x : UnitSphere E) (hx : x ∈ S₂) :
      connectedComponentIn (Set.range F)ᶜ x = S₂ := by
    rw [← hScover,Set.union_comm S₁ S₂]
    exact connectedComponentIn_union_eq_of_isOpen_disjoint hS₂ hS₁ hSdis.symm hSC₂.isPreconnected hx
  refine ⟨α,hα,hgeneric,U,V,S₁,S₂,hUform,hVform,ho,he,hfU,hfV,hcompact,
    rfl,rfl,himage₁,himage₂,?_,hS₁,hS₂,hSC₁.nonempty,hSC₂.nonempty,hSdis,hScover,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hCU,hCV,hPU,hPV,hVunbounded,hSC₁,hSC₂,hSneq,
    hcomponent₁,hcomponent₂,?_⟩
  · rw [himage₂]; exact hfinite
  · change frontier (T ⁻¹' O) = _
    rw [← T.preimage_frontier,hfO,hTO]
  · change frontier (T ⁻¹' Kᶜ) = _
    rw [← T.preimage_frontier,frontier_compl,hfK,hTO]
  · rw [hScl₁]; exact hcomp K hKcompact
  · rw [hScl₂]; exact hcomp Oᶜ hOopen.isClosed_compl.isCompact
  · change closure (T ⁻¹' O) ∩ closure (T ⁻¹' Kᶜ) = _
    rw [← T.preimage_closure,← T.preimage_closure,← Set.preimage_inter,hinter,hTO]
  · change closure (T ⁻¹' O) ∪ closure (T ⁻¹' Kᶜ) = _
    rw [← T.preimage_closure,← T.preimage_closure,← Set.preimage_union,hcover,Set.preimage_univ]
  · rw [← T.preimage_closure,← T.preimage_interior,hintO]
  · rw [← T.preimage_closure,← T.preimage_interior,hintP]
  · change T (T.symm ∞) ∉ K; rw [T.apply_symm_apply]; exact hInfinity
  · rw [hScl₁]
    change T (T.symm ∞) ∉ K; rw [T.apply_symm_apply]; exact hInfinity
  · ext D
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨x,rfl⟩
      have hx : x.val ∈ S₁ ∪ S₂ := by rw [hScover]; exact x.property
      exact hx.elim (fun h => Or.inl (hcomponent₁ _ h)) (fun h => Or.inr (hcomponent₂ _ h))
    · rintro (hD | hD)
      · subst D
        obtain ⟨x,hx⟩ := hSC₁.nonempty
        have hxB : x ∉ Set.range F := by
          have hm : x ∈ S₁ ∪ S₂ := Or.inl hx
          rw [hScover] at hm
          exact hm
        exact ⟨⟨x,hxB⟩,hcomponent₁ _ hx⟩
      · subst D
        obtain ⟨x,hx⟩ := hSC₂.nonempty
        have hxB : x ∉ Set.range F := by
          have hm : x ∈ S₁ ∪ S₂ := Or.inr hx
          rw [hScover] at hm
          exact hm
        exact ⟨⟨x,hxB⟩,hcomponent₂ _ hx⟩

end LinePackings
