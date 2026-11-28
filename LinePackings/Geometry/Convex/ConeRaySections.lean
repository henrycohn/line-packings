module

public import LinePackings.Geometry.NonnegativeRays
public import LinePackings.Geometry.Spherical.UnitSphere

/-! # Nonempty convex bases, their cone hulls, and complete unit sections

The ray union of a nonempty convex base is already a pointed cone. Its
unit section is exactly the normalized image on the sphere carrier, without
assuming that all points of the raw base have unit norm.
-/

public section

namespace LinePackings

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem nonnegativeRayUnion_subset_coneHull (S : Set E) :
    nonnegativeRayUnion S ⊆ (PointedCone.hull ℝ S : Set E) := by
  rintro x ⟨p,hp,t,ht,rfl⟩
  exact PointedCone.smul_mem _ ht (PointedCone.subset_hull (R := ℝ) hp)

theorem nonnegativeRayUnion_add_mem_of_convex {S : Set E} (hconv : Convex ℝ S)
    {x y : E} (hx : x ∈ nonnegativeRayUnion S) (hy : y ∈ nonnegativeRayUnion S) :
    x+y ∈ nonnegativeRayUnion S := by
  obtain ⟨p,hp,a,ha,rfl⟩ := hx
  obtain ⟨q,hq,b,hb,rfl⟩ := hy
  by_cases hab : a+b = 0
  · have ha0 : a = 0 := le_antisymm ((le_add_of_nonneg_right hb).trans hab.le) ha
    have hb0 : b = 0 := le_antisymm ((le_add_of_nonneg_left ha).trans hab.le) hb
    simp only [ha0,hb0,zero_smul,zero_add]
    exact (zero_mem_nonnegativeRayUnion_iff S).mpr ⟨p,hp⟩
  · have hs : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hweights : a/(a+b)+b/(a+b) = 1 := by rw [← add_div,div_self hab]
    have hz : (a/(a+b)) • p+(b/(a+b)) • q ∈ S :=
      hconv hp hq (div_nonneg ha hs.le) (div_nonneg hb hs.le) hweights
    have hcoeff (c : ℝ) : (a+b)*(c/(a+b)) = c := by rw [mul_comm,div_mul_cancel₀ c hab]
    exact ⟨_,hz,a+b,(add_nonneg ha hb),by rw [smul_add,smul_smul,smul_smul,hcoeff,hcoeff]⟩

theorem coneHull_eq_nonnegativeRayUnion {S : Set E} (hne : S.Nonempty) (hconv : Convex ℝ S) :
    (PointedCone.hull ℝ S : Set E) = nonnegativeRayUnion S := by
  let C : PointedCone ℝ E := PointedCone.ofConeComb (nonnegativeRayUnion S)
    ⟨0,(zero_mem_nonnegativeRayUnion_iff S).mpr hne⟩ (by
      intro x hx y hy a ha b hb
      exact nonnegativeRayUnion_add_mem_of_convex hconv
        (nonnegativeRayUnion_smul_mem ha hx) (nonnegativeRayUnion_smul_mem hb hy))
  have hsub : S ⊆ (C : Set E) := fun x hx => ⟨x,hx,1,zero_le_one,one_smul ℝ x⟩
  have hle : PointedCone.hull ℝ S ≤ C := Submodule.span_le.mpr hsub
  exact Set.Subset.antisymm hle (nonnegativeRayUnion_subset_coneHull S)

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalize_image_subset_coneHull (S : Set E) :
    NormedSpace.normalize '' S ⊆ (PointedCone.hull ℝ S : Set E) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (normalize_mem_pointedCone_iff _ x).mpr (PointedCone.subset_hull (R := ℝ) hx)

theorem sphere_mem_nonnegativeRayUnion_iff_normalize_image (S : Set E) (z : UnitSphere E) :
    z.val ∈ nonnegativeRayUnion S ↔ z.val ∈ NormedSpace.normalize '' S := by
  constructor
  · rintro ⟨x,hx,t,ht,heq⟩
    have htpos : 0 < t := lt_of_le_of_ne ht (by
      intro ht0
      rw [← ht0,zero_smul] at heq
      exact unitSphere_ne_zero z heq.symm)
    refine ⟨x,hx,?_⟩
    calc
      NormedSpace.normalize x = NormedSpace.normalize (t • x) :=
        (NormedSpace.normalize_smul_of_pos htpos x).symm
      _ = NormedSpace.normalize z.val := congrArg NormedSpace.normalize heq
      _ = z.val := NormedSpace.normalize_eq_self_of_norm_eq_one (unitSphere_norm z)
  · rintro ⟨x,hx,heq⟩
    exact ⟨x,hx,‖x‖⁻¹,inv_nonneg.mpr (norm_nonneg x),heq⟩

theorem sphere_coneHull_eq_normalize_image {S : Set E} (hne : S.Nonempty) (hconv : Convex ℝ S) :
    {z : UnitSphere E | z.val ∈ PointedCone.hull ℝ S} =
      {z : UnitSphere E | z.val ∈ NormedSpace.normalize '' S} := by
  ext z
  change (z.val ∈ (PointedCone.hull ℝ S : Set E)) ↔ _
  rw [coneHull_eq_nonnegativeRayUnion hne hconv]
  exact sphere_mem_nonnegativeRayUnion_iff_normalize_image S z

end LinePackings
