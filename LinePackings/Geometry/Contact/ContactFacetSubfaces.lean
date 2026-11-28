module

public import LinePackings.Geometry.Convex.SupportingTilt
public import LinePackings.Geometry.Contact.ContactFacetIncidence

/-! # Exposed subfaces of actual facets are exposed in the whole finite hull

The strict finite tilt preserves the complete subface, not merely selected
vertices. Generic transitivity of exposedness is not used. Empty subfaces
are handled before choosing an exposing functional or a point.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactCoreFacet_subface_eq_convexHull (P : LinePacking 3 N)
    {F T : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hT : IsExposed ℝ F T) :
    T = convexHull ℝ (contactCorePoints P ∩ T) := by
  have hFrec := contactCoreFace_eq_convexHull P hF.1
  have hT' : IsExposed ℝ (convexHull ℝ (contactCorePoints P ∩ F)) T := by rwa [← hFrec]
  have hrec := exposed_eq_convexHull_inter hT'
  have hsets : (contactCorePoints P ∩ F) ∩ T = contactCorePoints P ∩ T := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hT.subset h.2⟩,h.2⟩⟩
  rwa [hsets] at hrec

theorem exists_contactCoreFacet_subface_exposer (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F T : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hT : IsExposed ℝ F T) (hne : T.Nonempty) :
    ∃ k : Space 3 →L[ℝ] ℝ, k ≠ 0 ∧ (∀ x ∈ contactCoreHull P, k x ≤ 1) ∧
      T = {x ∈ contactCoreHull P | k x = 1} := by
  obtain ⟨f,_,hf,hface⟩ := contactCoreFacet_support P hc hstar hF
  obtain ⟨g,hdef⟩ := hT hne
  obtain ⟨x₀,hx₀⟩ := hne
  have hx₀' := hx₀
  rw [hdef] at hx₀'
  have hsection : T = {x ∈ F | g x = g x₀} := by
    rw [hdef]
    ext x
    constructor
    · rintro ⟨hx,hmax⟩
      exact ⟨hx,le_antisymm (hx₀'.2 x hx) (hmax x₀ hx₀'.1)⟩
    · rintro ⟨hx,heq⟩
      refine ⟨hx,?_⟩
      intro y hy
      rw [heq]
      exact hx₀'.2 y hy
  have hfS : ∀ x ∈ contactCorePoints P, f x ≤ 1 :=
    fun x hx => hf x (subset_convexHull ℝ _ hx)
  have hgS : ∀ x ∈ contactCorePoints P, f x = 1 → g x ≤ g x₀ := by
    intro x hx hfx
    apply hx₀'.2
    rw [hface]
    exact ⟨subset_convexHull ℝ _ hx,hfx⟩
  obtain ⟨ε,hε,htilt⟩ := exists_strict_supporting_tilt (contactCorePoints_finite P) f g (g x₀) hfS hgS
  let k : Space 3 →L[ℝ] ℝ := f+ε • (g-(g x₀) • f)
  have hkS : ∀ x ∈ contactCorePoints P, k x ≤ 1 := fun x hx => (htilt x hx).1
  have hactive : {x ∈ contactCorePoints P | k x = 1} = contactCorePoints P ∩ T := by
    ext x
    constructor
    · rintro ⟨hx,hkx⟩
      obtain ⟨hfx,hgx⟩ := (htilt x hx).2.mp hkx
      refine ⟨hx,?_⟩
      rw [hsection]
      refine ⟨?_,hgx⟩
      rw [hface]
      exact ⟨subset_convexHull ℝ _ hx,hfx⟩
    · rintro ⟨hx,hxT⟩
      have hxF := hT.subset hxT
      rw [hface] at hxF
      rw [hsection] at hxT
      exact ⟨hx,(htilt x hx).2.mpr ⟨hxF.2,hxT.2⟩⟩
  have hwhole : T = {x ∈ contactCoreHull P | k x = 1} := by
    rw [contactCoreHull,supporting_section_eq_convexHull k hkS,hactive]
    exact contactCoreFacet_subface_eq_convexHull P hF hT
  have hk : k ≠ 0 := by
    intro hz
    rw [hwhole] at hx₀
    have h := hx₀.2
    simp only [hz,zero_apply,zero_ne_one] at h
  exact ⟨k,hk,linear_le_on_convexHull k hkS,hwhole⟩

theorem isExposed_contactCoreFacet_subface (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F T : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hT : IsExposed ℝ F T) :
    IsExposed ℝ (contactCoreHull P) T := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact isExposed_empty
  · obtain ⟨k,_,hbound,heq⟩ := exists_contactCoreFacet_subface_exposer P hc hstar hF hT hne
    rw [heq]
    exact isExposed_supporting_section k hbound

theorem contactCorePoints_inter_segment (P : LinePacking 3 N) {p q : Space 3}
    (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P) :
    contactCorePoints P ∩ segment ℝ p q = {p,q} := by
  ext x
  constructor
  · rintro ⟨hx,hxseg⟩
    by_cases hxp : x = p
    · exact Or.inl hxp
    by_cases hxq : x = q
    · exact Or.inr hxq
    have hext : x ∈ (contactCoreHull P).extremePoints ℝ := by rwa [contactCoreHull_extremePoints]
    have hopen := mem_openSegment_of_ne_left_right (Ne.symm hxp) (Ne.symm hxq) hxseg
    have h := hext.2 (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq) hopen
    exact False.elim (hxp h.symm)
  · rintro (hx | hx)
    · rw [hx]
      exact ⟨hp,left_mem_segment ℝ p q⟩
    · have hxq : x = q := hx
      rw [hxq]
      exact ⟨hq,right_mem_segment ℝ p q⟩

theorem existsUnique_other_facet_of_exposed_chord (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) {p q : Space 3}
    (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P) (hpq : p ≠ q)
    (hchord : IsExposed ℝ F (segment ℝ p q)) :
    ∃! G : Set (Space 3), G ∈ contactCoreFacets P ∧ G ≠ F ∧ segment ℝ p q ⊆ G := by
  obtain ⟨k,_,hbound,hsection⟩ := exists_contactCoreFacet_subface_exposer P hc hstar hF hchord
    ⟨p,left_mem_segment ℝ p q⟩
  have hactive : {x ∈ contactCorePoints P | k x = 1} = {p,q} := by
    rw [← contactCorePoints_inter_segment P hp hq]
    ext x
    constructor
    · rintro ⟨hx,hkx⟩
      refine ⟨hx,?_⟩
      rw [hsection]
      exact ⟨subset_convexHull ℝ _ hx,hkx⟩
    · rintro ⟨hx,hxseg⟩
      rw [hsection] at hxseg
      exact ⟨hx,hxseg.2⟩
  obtain ⟨A,B,hA,hB,hne,hclass⟩ := exists_two_contactCoreFacets_of_active_pair P hc hstar hpq k
    (fun x hx => hbound x (subset_convexHull ℝ _ hx)) hactive
  have hFclass := (hclass F hF).mp hchord.subset
  rcases hFclass with hFA | hFB
  · refine ⟨B,⟨hB,?_,(hclass B hB).mpr (Or.inr rfl)⟩,?_⟩
    · rw [hFA]
      exact Ne.symm hne
    · rintro G ⟨hG,hGF,hCG⟩
      rcases (hclass G hG).mp hCG with hGA | hGB
      · exact False.elim (hGF (hGA.trans hFA.symm))
      · exact hGB
  · refine ⟨A,⟨hA,?_,(hclass A hA).mpr (Or.inl rfl)⟩,?_⟩
    · rw [hFB]
      exact hne
    · rintro G ⟨hG,hGF,hCG⟩
      rcases (hclass G hG).mp hCG with hGA | hGB
      · exact hGA
      · exact False.elim (hGF (hGB.trans hFB.symm))

end LinePackings
