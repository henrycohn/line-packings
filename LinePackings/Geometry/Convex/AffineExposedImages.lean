module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Affine.Isometry

/-! # Exposed sets under affine isometric embeddings

The adjoint of the linear isometry extends a supporting functional to the
whole target space. Its restriction differs by one constant, so it preserves
the complete maximizing set, including empty and whole exposed sets.
-/

public section

namespace LinePackings

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem exists_linear_extension_affineIsometry (φ : E →ᵃⁱ[ℝ] V) (l : E →L[ℝ] ℝ) :
    ∃ m : V →L[ℝ] ℝ, ∀ x : E, m (φ x) = l x + m (φ 0) := by
  let U := φ.linearIsometry
  have hleft (x : E) : U.toContinuousLinearMap.adjoint (U x) = x :=
    congrArg (fun k : E →L[ℝ] E => k x) U.adjoint_comp_self
  let m : V →L[ℝ] ℝ := l.comp U.toContinuousLinearMap.adjoint
  refine ⟨m,?_⟩
  intro x
  have hφ : φ x = U x + φ 0 := by simpa only [vadd_eq_add,add_zero] using φ.map_vadd 0 x
  rw [hφ,map_add]
  change l (U.toContinuousLinearMap.adjoint (U x)) + m (φ 0) = l x + m (φ 0)
  rw [hleft]

theorem isExposed_affineIsometry_image (φ : E →ᵃⁱ[ℝ] V) {C T : Set E}
    (hT : IsExposed ℝ C T) : IsExposed ℝ (φ '' C) (φ '' T) := by
  intro hne
  obtain ⟨l,hl⟩ := hT (Set.image_nonempty.mp hne)
  obtain ⟨m,hm⟩ := exists_linear_extension_affineIsometry φ l
  refine ⟨m,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [hl] at hx
    refine ⟨⟨x,hx.1,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [hm z,hm x]
    exact (add_le_add_iff_right (m (φ 0))).mpr (hx.2 z hz)
  · rintro ⟨⟨x,hx,rfl⟩,hmax⟩
    refine ⟨x,?_,rfl⟩
    rw [hl]
    refine ⟨hx,?_⟩
    intro z hz
    have h := hmax (φ z) ⟨z,hz,rfl⟩
    rw [hm z,hm x] at h
    exact (add_le_add_iff_right _).mp h

end LinePackings
