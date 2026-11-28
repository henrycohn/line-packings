module

public import LinePackings.Geometry.Contact.ContactCoreFacets
public import LinePackings.Geometry.Convex.AffineExposedPullback

/-! # The actual facet family is preserved by the antipodal involution

Negation transports the complete exposed-face predicate and maximality,
not just points or chosen vertices. A normalized support becomes its
negative. Positive support height separates each facet from its antipode.
-/

public section

namespace LinePackings

open scoped Pointwise

variable {N : ℕ}

theorem isExposed_neg_contactCoreHull_iff (P : LinePacking 3 N) {F : Set (Space 3)} :
    IsExposed ℝ (contactCoreHull P) (-F) ↔ IsExposed ℝ (contactCoreHull P) F := by
  let ν : Space 3 →ᵃⁱ[ℝ] Space 3 :=
    (LinearIsometryEquiv.neg ℝ : Space 3 ≃ₗᵢ[ℝ] Space 3).toAffineIsometryEquiv.toAffineIsometry
  have h := isExposed_affineIsometry_image_iff ν (C := contactCoreHull P) (T := F)
  change IsExposed ℝ (Neg.neg '' contactCoreHull P) (Neg.neg '' F) ↔
    IsExposed ℝ (contactCoreHull P) F at h
  simpa only [Set.image_neg_eq_neg,contactCoreHull_neg P] using h

theorem contactCoreFacet_neg (P : LinePacking 3 N) {F : Set (Space 3)}
    (hF : F ∈ contactCoreFacets P) : -F ∈ contactCoreFacets P := by
  refine ⟨(isExposed_neg_contactCoreHull_iff P).mpr hF.1,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := hF.2.1
    refine ⟨-x,?_⟩
    change -(-x) ∈ F
    simpa only [neg_neg] using hx
  · intro heq
    apply hF.2.2.1
    have h := congrArg (Neg.neg : Set (Space 3) → Set (Space 3)) heq
    simpa only [neg_neg,contactCoreHull_neg P] using h
  · intro G hG hproper hsub
    have hGneg := (isExposed_neg_contactCoreHull_iff P).mpr hG
    have hGproper : -G ≠ contactCoreHull P := by
      intro heq
      apply hproper
      have h := congrArg (Neg.neg : Set (Space 3) → Set (Space 3)) heq
      simpa only [neg_neg,contactCoreHull_neg P] using h
    have hFsub : F ⊆ -G := by
      intro x hx
      change -x ∈ G
      apply hsub
      change -(-x) ∈ F
      simpa only [neg_neg] using hx
    have heq := hF.2.2.2 (-G) hGneg hGproper hFsub
    have h := congrArg (Neg.neg : Set (Space 3) → Set (Space 3)) heq
    simpa only [neg_neg] using h

theorem contactCoreFacet_neg_iff (P : LinePacking 3 N) {F : Set (Space 3)} :
    -F ∈ contactCoreFacets P ↔ F ∈ contactCoreFacets P := by
  constructor
  · intro h
    simpa only [neg_neg] using contactCoreFacet_neg P h
  · exact contactCoreFacet_neg P

theorem contactCorePoints_inter_neg (P : LinePacking 3 N) (F : Set (Space 3)) :
    contactCorePoints P ∩ (-F) = -(contactCorePoints P ∩ F) := by
  ext x
  have hcore : -x ∈ contactCorePoints P ↔ x ∈ contactCorePoints P := by
    change x ∈ -contactCorePoints P ↔ x ∈ contactCorePoints P
    rw [contactCorePoints_neg P]
  change (x ∈ contactCorePoints P ∧ -x ∈ F) ↔ (-x ∈ contactCorePoints P ∧ -x ∈ F)
  rw [hcore]

theorem contactCoreFacet_disjoint_neg (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) : Disjoint F (-F) := by
  obtain ⟨f,_,_,hface⟩ := contactCoreFacet_support P hc hstar hF
  apply Set.disjoint_left.mpr
  intro x hx hxneg
  have hmx : -x ∈ F := hxneg
  rw [hface] at hx hmx
  have h := hmx.2
  rw [map_neg,hx.2] at h
  norm_num at h

theorem contactCoreFacet_ne_neg (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) : F ≠ -F := by
  intro heq
  obtain ⟨x,hx⟩ := hF.2.1
  exact (Set.disjoint_left.mp (contactCoreFacet_disjoint_neg P hc hstar hF)) hx (heq ▸ hx)

theorem contactCoreFacet_neg_support (P : LinePacking 3 N)
    {F : Set (Space 3)} (f : Space 3 →L[ℝ] ℝ)
    (hbound : ∀ x ∈ contactCoreHull P, f x ≤ 1)
    (hface : F = {x ∈ contactCoreHull P | f x = 1}) :
    (∀ x ∈ contactCoreHull P, (-f) x ≤ 1) ∧
      -F = {x ∈ contactCoreHull P | (-f) x = 1} := by
  have hcore (x : Space 3) : -x ∈ contactCoreHull P ↔ x ∈ contactCoreHull P := by
    change x ∈ -contactCoreHull P ↔ x ∈ contactCoreHull P
    rw [contactCoreHull_neg P]
  constructor
  · intro x hx
    have h := hbound (-x) ((hcore x).mpr hx)
    change -(f x) ≤ 1
    simpa only [map_neg] using h
  · rw [hface]
    ext x
    change (-x ∈ contactCoreHull P ∧ f (-x) = 1) ↔ (x ∈ contactCoreHull P ∧ (-f) x = 1)
    rw [hcore,map_neg]
    rfl

theorem segment_subset_neg_iff (p q : Space 3) (G : Set (Space 3)) :
    segment ℝ (-p) (-q) ⊆ -G ↔ segment ℝ p q ⊆ G := by
  let ν : Space 3 →ᵃⁱ[ℝ] Space 3 :=
    (LinearIsometryEquiv.neg ℝ : Space 3 ≃ₗᵢ[ℝ] Space 3).toAffineIsometryEquiv.toAffineIsometry
  have hseg : Neg.neg '' segment ℝ p q = segment ℝ (-p) (-q) := image_segment ℝ ν.toAffineMap p q
  rw [← hseg,Set.image_subset_iff]
  change (∀ x ∈ segment ℝ p q, -(-x) ∈ G) ↔ segment ℝ p q ⊆ G
  simp only [neg_neg,Set.subset_def]

theorem contactCoreFacet_neg_neighbor_iff (P : LinePacking 3 N)
    (F G : Set (Space 3)) (p q : Space 3) :
    (-G ∈ contactCoreFacets P ∧ -G ≠ -F ∧ segment ℝ (-p) (-q) ⊆ -G) ↔
      (G ∈ contactCoreFacets P ∧ G ≠ F ∧ segment ℝ p q ⊆ G) := by
  rw [contactCoreFacet_neg_iff,segment_subset_neg_iff]
  simp only [ne_eq,neg_inj]

end LinePackings
