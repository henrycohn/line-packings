module

public import LinePackings.Geometry.Contact.ContactCoreFacets
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

/-! # All facet generators in an actual planar circle chart

The affine plane is the whole affine span of the facet. Its circle center
is obtained within that plane and is not assumed to lie in the facet.
The radius is proved positive from distinct actual generators. The chart
retains all generators and their complete convex hull.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem three_le_ncard_contactCoreFacet_generators (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    3 ≤ (contactCorePoints P ∩ F).ncard := by
  have hfinite := (contactCorePoints_finite P).subset (Set.inter_subset_left (t := F))
  have h := finrank_span_le_ncard (R := ℝ) (contactCorePoints P ∩ F) hfinite
  rw [span_active_contactCoreFacet P hc hstar hF,finrank_top] at h
  simpa only [Space,finrank_euclideanSpace,Fintype.card_fin] using h

theorem exists_contactCoreFacet_circle (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ o : affineSpan ℝ F, ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ contactCorePoints P ∩ F, dist x o.val = r := by
  let A := affineSpan ℝ F
  obtain ⟨p,hp⟩ := hF.2.1
  let : Nonempty A := ⟨⟨p,subset_affineSpan ℝ F hp⟩⟩
  let I := {x : A | x.val ∈ contactCorePoints P ∩ F}
  have hcos : EuclideanGeometry.Cospherical (Subtype.val '' I) := by
    refine ⟨(0 : Space 3),1,?_⟩
    rintro x ⟨y,hy,rfl⟩
    rw [dist_zero_right]
    exact norm_eq_one_of_mem_contactCorePoints P hy.1
  obtain ⟨o,r,hr⟩ := EuclideanGeometry.Cospherical.subtype_val_iff.mp hcos
  have hfinite : (contactCorePoints P ∩ F).Finite :=
    (contactCorePoints_finite P).subset Set.inter_subset_left
  have hcard := three_le_ncard_contactCoreFacet_generators P hc hstar hF
  obtain ⟨x,y,_,hx,hy,_,hxy,_,_⟩ := (Set.two_lt_ncard_iff hfinite).mp (by omega)
  let x' : A := ⟨x,subset_affineSpan ℝ F hx.2⟩
  let y' : A := ⟨y,subset_affineSpan ℝ F hy.2⟩
  have hxr : dist x' o = r := hr x' hx
  have hyr : dist y' o = r := hr y' hy
  have hnonneg : 0 ≤ r := dist_nonneg.trans_eq hxr
  have hr0 : r ≠ 0 := by
    intro hz
    have hxo : x' = o := dist_eq_zero.mp (hxr.trans hz)
    have hyo : y' = o := dist_eq_zero.mp (hyr.trans hz)
    exact hxy (congrArg Subtype.val (hxo.trans hyo.symm))
  refine ⟨o,r,lt_of_le_of_ne hnonneg (Ne.symm hr0),?_⟩
  intro w hw
  let w' : A := ⟨w,subset_affineSpan ℝ F hw.2⟩
  exact hr w' hw

theorem exists_contactCoreFacet_circle_chart (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ (φ : ℂ →ᵃⁱ[ℝ] Space 3) (r : ℝ) (K : Set ℂ), 0 < r ∧ K.Finite ∧ 3 ≤ K.ncard ∧
      (∀ z ∈ K, ‖z‖ = r) ∧ Set.range φ = (affineSpan ℝ F : Set (Space 3)) ∧
      φ '' K = contactCorePoints P ∩ F ∧ φ '' convexHull ℝ K = F := by
  classical
  let A := affineSpan ℝ F
  obtain ⟨o,r,hr,hcircle⟩ := exists_contactCoreFacet_circle P hc hstar hF
  let : Nonempty A := ⟨o⟩
  have hdim : Module.finrank ℝ A.direction = 2 := finrank_direction_contactCoreFacet P hc hstar hF
  let b : OrthonormalBasis (Fin 2) ℝ A.direction :=
    (stdOrthonormalBasis ℝ A.direction).reindex (finCongr hdim)
  let J : ℂ ≃ₗᵢ[ℝ] A.direction := Complex.isometryOfOrthonormal b
  let ψ : ℂ ≃ᵃⁱ[ℝ] A := J.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ o)
  let φ : ℂ →ᵃⁱ[ℝ] Space 3 := A.subtypeₐᵢ.comp ψ.toAffineIsometry
  have hzero : φ 0 = o.val := by
    change ((J 0) +ᵥ o).val = o.val
    rw [map_zero,zero_vadd]
  have hrange : Set.range φ = (A : Set (Space 3)) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (ψ z).property
    · intro hx
      obtain ⟨z,hz⟩ := ψ.surjective ⟨x,hx⟩
      exact ⟨z,congrArg Subtype.val hz⟩
  let I := contactCorePoints P ∩ F
  let K := φ ⁻¹' I
  have hI : I.Finite := (contactCorePoints_finite P).subset Set.inter_subset_left
  have hK : K.Finite := Set.Finite.preimage φ.injective.injOn hI
  have hIrange : I ⊆ Set.range φ := by
    intro x hx
    rw [hrange]
    exact subset_affineSpan ℝ F hx.2
  have himage : φ '' K = I := Set.image_preimage_eq_iff.mpr hIrange
  have hcard : 3 ≤ K.ncard := by
    rw [← Set.ncard_image_of_injective K φ.injective,himage]
    exact three_le_ncard_contactCoreFacet_generators P hc hstar hF
  refine ⟨φ,r,K,hr,hK,hcard,?_,hrange,himage,?_⟩
  · intro z hz
    have hdist := hcircle (φ z) hz
    rw [← hzero,φ.isometry.dist_eq,dist_zero_right] at hdist
    exact hdist
  · change φ.toAffineMap '' convexHull ℝ K = F
    rw [φ.toAffineMap.image_convexHull K]
    change convexHull ℝ (φ '' K) = F
    rw [himage]
    exact (contactCoreFace_eq_convexHull P hF.1).symm

end LinePackings
