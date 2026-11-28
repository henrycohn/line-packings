module

public import LinePackings.Geometry.Contact.ContactCoreFacets
public import LinePackings.Geometry.Contact.ContactCoreRadial
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Actual spherical images of the initial contact-core facets

Radial normalization embeds each whole facet as a compact hemispherical
spherical convex set. These finitely many images cover the whole sphere.
This does not yet supply cyclic boundary or contact-edge incidence data.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactCoreFacet_ne_zero (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P)
    {x : Space 3} (hx : x ∈ F) : x ≠ 0 :=
  contactCoreHull_boundary_ne_zero P hc hstar (contactCoreFacet_subset_frontier P hF hx)

theorem continuous_normalize_contactCoreFacet (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    Continuous (fun x : F => NormedSpace.normalize x.val) :=
  (continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr
    (contactCoreFacet_ne_zero P hc hstar hF x.property))).smul continuous_subtype_val

theorem isClosedEmbedding_normalize_contactCoreFacet (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    Topology.IsClosedEmbedding (fun x : F => NormedSpace.normalize x.val) := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp (contactCoreFacet_isCompact P hF)
  apply (continuous_normalize_contactCoreFacet P hc hstar hF).isClosedEmbedding
  intro x y heq
  let x' : {z : Space 3 // z ∈ frontier (contactCoreHull P)} :=
    ⟨x.val,contactCoreFacet_subset_frontier P hF x.property⟩
  let y' : {z : Space 3 // z ∈ frontier (contactCoreHull P)} :=
    ⟨y.val,contactCoreFacet_subset_frontier P hF y.property⟩
  have h : contactCoreBoundaryProjection P hc hstar x' = contactCoreBoundaryProjection P hc hstar y' :=
    Subtype.ext heq
  have hval : x.val = y.val := congrArg
    (fun z : {z : Space 3 // z ∈ frontier (contactCoreHull P)} => z.val)
    (contactCoreBoundaryProjection_injective P hc hstar h)
  exact Subtype.ext hval

theorem isCompact_normalize_contactCoreFacet (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    IsCompact (NormedSpace.normalize '' F) := by
  have hcont : ContinuousOn (NormedSpace.normalize : Space 3 → Space 3) F :=
    (continuousOn_id.norm.inv₀ (fun x hx => norm_ne_zero_iff.mpr
      (contactCoreFacet_ne_zero P hc hstar hF hx))).smul continuousOn_id
  exact (contactCoreFacet_isCompact P hF).image_of_continuousOn hcont

theorem sphere_eq_union_normalize_contactCoreFacets (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) :
    Metric.sphere (0 : Space 3) 1 = ⋃ F ∈ contactCoreFacets P, NormedSpace.normalize '' F := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := contactCoreBoundaryProjection_surjective P hc hstar ⟨z,hz⟩
    obtain ⟨F,hF,hxF⟩ := exists_contactCoreFacet_mem P hc hstar x.property
    exact Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨hF,x.val,hxF,congrArg Subtype.val hx⟩⟩
  · intro hz
    obtain ⟨F,hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hF,x,hx,rfl⟩ := Set.mem_iUnion.mp hz
    rw [mem_sphere_zero_iff_norm]
    exact NormedSpace.norm_normalize (contactCoreFacet_ne_zero P hc hstar hF hx)

theorem exists_hemisphere_normalize_contactCoreFacet (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ p : UnitSphere (Space 3), ∀ z ∈ NormedSpace.normalize '' F, 0 < inner ℝ p.val z := by
  obtain ⟨f,_,_,hface⟩ := contactCoreFacet_support P hc hstar hF
  let n := (InnerProductSpace.toDual ℝ (Space 3)).symm f
  have hn (x : Space 3) : inner ℝ n x = f x := InnerProductSpace.toDual_symm_apply
  have hn0 : n ≠ 0 := by
    obtain ⟨x,hx⟩ := hF.2.1
    rw [hface] at hx
    have heq : inner ℝ n x = 1 := (hn x).trans hx.2
    intro hzero
    simp only [hzero,inner_zero_left,zero_ne_one] at heq
  refine ⟨⟨NormedSpace.normalize n,by
    rw [mem_sphere_zero_iff_norm]
    exact NormedSpace.norm_normalize hn0⟩,?_⟩
  rintro z ⟨x,hx,rfl⟩
  have hfx : f x = 1 := by rw [hface] at hx; exact hx.2
  change 0 < inner ℝ (‖n‖⁻¹ • n) (‖x‖⁻¹ • x)
  rw [real_inner_smul_left,real_inner_smul_right,hn,hfx,mul_one]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn0))
    (inv_pos.mpr (norm_pos_iff.mpr (contactCoreFacet_ne_zero P hc hstar hF hx)))

private theorem sphericalSegment_subset_normalize_of_convex {F : Set (Space 3)} (hF : Convex ℝ F)
    {p q : Space 3} (hp : p ∈ NormedSpace.normalize '' F) (hq : q ∈ NormedSpace.normalize '' F) :
    sphericalSegment p q ⊆ NormedSpace.normalize '' F := by
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  rintro z ⟨hz,a,b,ha,hb,hrep⟩
  let A := a*‖x‖⁻¹
  let B := b*‖y‖⁻¹
  have hA : 0 ≤ A := mul_nonneg ha (inv_nonneg.mpr (norm_nonneg _))
  have hB : 0 ≤ B := mul_nonneg hb (inv_nonneg.mpr (norm_nonneg _))
  have hrep' : z = A • x+B • y := by
    simpa only [NormedSpace.normalize,smul_smul] using hrep
  have hsum : 0 < A+B := by
    by_contra! h
    have hA0 : A = 0 := by linarith only [hA,hB,h]
    have hB0 : B = 0 := by linarith only [hA,hB,h]
    rw [hrep',hA0,hB0,zero_smul,zero_smul,zero_add,norm_zero] at hz
    norm_num at hz
  let w := (A/(A+B)) • x+(B/(A+B)) • y
  have hw : w ∈ F := hF hx hy (div_nonneg hA hsum.le) (div_nonneg hB hsum.le)
    (by rw [← add_div,div_self (ne_of_gt hsum)])
  refine ⟨w,hw,?_⟩
  have heq : w = (A+B)⁻¹ • z := by
    rw [hrep',smul_add,smul_smul,smul_smul]
    dsimp only [w]
    simp only [div_eq_mul_inv]
    module
  rw [heq,NormedSpace.normalize_smul_of_pos (inv_pos.mpr hsum),
    NormedSpace.normalize_eq_self_of_norm_eq_one hz]

theorem sphericalSegment_subset_normalize_contactCoreFacet (P : LinePacking 3 N)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) {p q : Space 3}
    (hp : p ∈ NormedSpace.normalize '' F) (hq : q ∈ NormedSpace.normalize '' F) :
    sphericalSegment p q ⊆ NormedSpace.normalize '' F :=
  sphericalSegment_subset_normalize_of_convex (contactCoreFacet_convex P hF) hp hq

end LinePackings
