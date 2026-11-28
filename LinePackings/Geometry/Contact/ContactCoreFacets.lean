module

public import LinePackings.Geometry.Contact.ContactCoreFaces
public import LinePackings.Geometry.Convex.SupportingExtension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The actual maximal proper contact-core faces have dimension two

First activation would strictly enlarge a face whose active generators
failed to span the ambient space. Maximality rules this out. The affine
direction then has rank at least two, while its supporting functional
gives the matching upper bound. Coplanar generators are never discarded.
-/

public section

namespace LinePackings

open scoped Pointwise

variable {N : ℕ}

theorem span_active_contactCoreFacet (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    Submodule.span ℝ (contactCorePoints P ∩ F) = ⊤ := by
  by_contra hspan
  obtain ⟨f,_,hbound,hface⟩ := contactCoreFacet_support P hc hstar hF
  have hactive : {x ∈ contactCorePoints P | f x = 1} = contactCorePoints P ∩ F := by
    ext x
    constructor
    · rintro ⟨hx,hfx⟩
      refine ⟨hx,?_⟩
      rw [hface]
      exact ⟨subset_convexHull ℝ _ hx,hfx⟩
    · rintro ⟨hx,hxF⟩
      rw [hface] at hxF
      exact ⟨hx,hxF.2⟩
  have hsym : ∀ x ∈ contactCorePoints P, -x ∈ contactCorePoints P := by
    intro x hx
    rw [← contactCorePoints_neg P]
    simpa only [Set.mem_neg,neg_neg] using hx
  obtain ⟨k,_,hk,hpreserve,x₀,hx₀,hstrict,hnew⟩ :=
    exists_supporting_extension (contactCorePoints_finite P) hsym
      (span_contactCorePoints P hc hstar) f
      (fun x hx => hbound x (subset_convexHull ℝ _ hx)) (by rwa [hactive])
  let G := {y ∈ contactCoreHull P | k y = 1}
  have hG : IsExposed ℝ (contactCoreHull P) G :=
    isExposed_supporting_section k (linear_le_on_convexHull k hk)
  have hproper : G ≠ contactCoreHull P := by
    intro h
    have hz : (0 : Space 3) ∈ G := by rw [h]; exact zero_mem_contactCoreHull P hc
    have heq := hz.2
    simp only [map_zero,zero_ne_one] at heq
  have hFG : F ⊆ G := by
    intro y hy
    refine ⟨hF.1.subset hy,?_⟩
    have hyHull : y ∈ convexHull ℝ (contactCorePoints P ∩ F) := by
      rwa [← contactCoreFace_eq_convexHull P hF.1]
    apply linear_eq_on_convexHull k ?_ y hyHull
    rintro x ⟨hx,hxF⟩
    rw [hface] at hxF
    exact hpreserve x hx hxF.2
  have heq := hF.2.2.2 G hG hproper hFG
  have hxG : x₀ ∈ G := ⟨subset_convexHull ℝ _ hx₀,hnew⟩
  rw [heq,hface] at hxG
  exact (ne_of_lt hstrict) hxG.2

theorem span_contactCoreFacet (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    Submodule.span ℝ F = ⊤ := by
  apply top_unique
  rw [← span_active_contactCoreFacet P hc hstar hF]
  exact Submodule.span_mono Set.inter_subset_right

theorem finrank_direction_contactCoreFacet (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    Module.finrank ℝ (affineSpan ℝ F).direction = 2 := by
  obtain ⟨f,hf,_,hface⟩ := contactCoreFacet_support P hc hstar hF
  have hdir : (affineSpan ℝ F).direction ≤ LinearMap.ker f.toLinearMap := by
    rw [direction_affineSpan,vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro z ⟨x,hx,y,hy,rfl⟩
    change f (x-y) = 0
    rw [hface] at hx hy
    rw [map_sub,hx.2,hy.2,sub_self]
  have hflinear : f.toLinearMap ≠ 0 := by
    intro h
    apply hf
    ext x
    exact congrArg (fun g : Space 3 →ₗ[ℝ] ℝ => g x) h
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hflinear
  norm_num only [Space,finrank_euclideanSpace, Fintype.card_fin] at hker
  have hupper := Submodule.finrank_mono hdir
  have hspan := span_contactCoreFacet P hc hstar hF
  have hins : affineSpan ℝ (insert (0 : Space 3) F) = ⊤ := by
    rw [affineSpan_insert_zero,hspan]
    rfl
  have hlower : 3 ≤ Module.finrank ℝ (affineSpan ℝ F).direction+1 := by
    have h := finrank_vectorSpan_insert_le_set ℝ F (0 : Space 3)
    rw [← direction_affineSpan,← direction_affineSpan,hins,AffineSubspace.direction_top] at h
    simpa only [finrank_top,Space,finrank_euclideanSpace,Fintype.card_fin] using h
  omega

theorem existsUnique_contactCoreFacet_support (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃! f : Space 3 →L[ℝ] ℝ, f ≠ 0 ∧ (∀ y ∈ contactCoreHull P, f y ≤ 1) ∧
      F = {y ∈ contactCoreHull P | f y = 1} := by
  obtain ⟨f,hfn,hbound,hface⟩ := contactCoreFacet_support P hc hstar hF
  refine ⟨f,⟨hfn,hbound,hface⟩,?_⟩
  rintro g ⟨_,_,hgface⟩
  have hker : Submodule.span ℝ F ≤ LinearMap.ker (g-f).toLinearMap := by
    apply Submodule.span_le.mpr
    intro x hx
    have hfx : f x = 1 := by rw [hface] at hx; exact hx.2
    have hgx : g x = 1 := by rw [hgface] at hx; exact hx.2
    change g x-f x = 0
    rw [hgx,hfx,sub_self]
  rw [span_contactCoreFacet P hc hstar hF] at hker
  ext x
  have h := hker (show x ∈ (⊤ : Submodule ℝ (Space 3)) from trivial)
  change g x-f x = 0 at h
  exact sub_eq_zero.mp h

end LinePackings
