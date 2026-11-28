module

public import LinePackings.Geometry.Convex.ConeGluing
public import Mathlib.Analysis.Normed.Module.Normalize

/-! # The literal union of nonnegative rays through a generator set

An empty generator family gives the empty ray union, including at the
origin. Unit generators identify every nonzero ray point by normalization.
-/

@[expose] public section

namespace LinePackings

section Algebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def nonnegativeRayUnion (S : Set E) : Set E :=
  {x | ∃ p ∈ S, ∃ t : ℝ, 0 ≤ t ∧ t • p = x}

theorem mem_nonnegativeRayUnion (S : Set E) (x : E) :
    x ∈ nonnegativeRayUnion S ↔ ∃ p ∈ S, ∃ t : ℝ, 0 ≤ t ∧ t • p = x := Iff.rfl

theorem zero_mem_nonnegativeRayUnion_iff (S : Set E) :
    (0 : E) ∈ nonnegativeRayUnion S ↔ S.Nonempty := by
  constructor
  · rintro ⟨p,hp,_,_,_⟩
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,hp,0,le_rfl,zero_smul ℝ p⟩

theorem nonnegativeRayUnion_mono {S T : Set E} (h : S ⊆ T) :
    nonnegativeRayUnion S ⊆ nonnegativeRayUnion T := by
  rintro x ⟨p,hp,t,ht,heq⟩
  exact ⟨p,h hp,t,ht,heq⟩

theorem nonnegativeRayUnion_smul_mem {S : Set E} {x : E} {a : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ nonnegativeRayUnion S) : a • x ∈ nonnegativeRayUnion S := by
  obtain ⟨p,hp,t,ht,rfl⟩ := hx
  exact ⟨p,hp,a*t,mul_nonneg ha ht,by rw [smul_smul]⟩

theorem image_nonnegativeRayUnion (f : E →ₗ[ℝ] F) (S : Set E) :
    f '' nonnegativeRayUnion S = nonnegativeRayUnion (f '' S) := by
  ext x
  constructor
  · rintro ⟨_,⟨p,hp,t,ht,rfl⟩,rfl⟩
    exact ⟨f p,⟨p,hp,rfl⟩,t,ht,(map_smul f t p).symm⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,t,ht,rfl⟩
    exact ⟨t • p,⟨p,hp,t,ht,rfl⟩,map_smul f t p⟩

theorem image_coneHull_pair (f : E →ₗ[ℝ] F) (p q : E) :
    f '' (PointedCone.hull ℝ ({p,q} : Set E) : Set E) =
      (PointedCone.hull ℝ ({f p,f q} : Set F) : Set F) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := mem_coneHull_pair.mp hy
    exact mem_coneHull_pair.mpr ⟨a,b,ha,hb,by rw [map_add,map_smul,map_smul]⟩
  · intro hx
    obtain ⟨a,b,ha,hb,rfl⟩ := mem_coneHull_pair.mp hx
    exact ⟨a • p+b • q,mem_coneHull_pair.mpr ⟨a,b,ha,hb,rfl⟩,by rw [map_add,map_smul,map_smul]⟩

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalize_mem_pointedCone_iff (C : PointedCone ℝ E) (x : E) :
    NormedSpace.normalize x ∈ C ↔ x ∈ C := by
  constructor
  · intro h
    have h' := PointedCone.smul_mem C (norm_nonneg x) h
    rwa [NormedSpace.norm_smul_normalize] at h'
  · intro h
    exact PointedCone.smul_mem C (inv_nonneg.mpr (norm_nonneg x)) h

theorem mem_nonnegativeRayUnion_iff_normalize_mem {S : Set E}
    (hunit : ∀ p ∈ S, ‖p‖ = 1) {x : E} (hx : x ≠ 0) :
    x ∈ nonnegativeRayUnion S ↔ NormedSpace.normalize x ∈ S := by
  constructor
  · rintro ⟨p,hp,t,ht,heq⟩
    have htpos : 0 < t := lt_of_le_of_ne ht (by
      intro hzero
      rw [← hzero,zero_smul] at heq
      exact hx heq.symm)
    rw [← heq,NormedSpace.normalize_smul_of_pos htpos,
      NormedSpace.normalize_eq_self_of_norm_eq_one (hunit p hp)]
    exact hp
  · intro h
    exact ⟨NormedSpace.normalize x,h,‖x‖,norm_nonneg x,NormedSpace.norm_smul_normalize x⟩

end LinePackings
