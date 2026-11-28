module

public import LinePackings.Geometry.Convex.AffineExposedImages

/-! # Pulling complete exposed sets back through an affine isometric embedding

An ambient exposer restricts along the linear part of the chart. The
translation contributes one constant to every value, which cancels in
maximality comparisons. No surjectivity onto the ambient target is needed.
-/

public section

namespace LinePackings

theorem isExposed_of_affineIsometry_image {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : E →ᵃⁱ[ℝ] V) {C T : Set E} (h : IsExposed ℝ (φ '' C) (φ '' T)) :
    IsExposed ℝ C T := by
  intro hne
  obtain ⟨m,hm⟩ := h (hne.image φ)
  let l : E →L[ℝ] ℝ := m.comp φ.linearIsometry.toContinuousLinearMap
  have hvalue (x : E) : m (φ x) = l x + m (φ 0) := by
    have hφ : φ x = φ.linearIsometry x + φ 0 := by
      simpa only [vadd_eq_add,add_zero] using φ.map_vadd 0 x
    rw [hφ,map_add]
    rfl
  refine ⟨l,?_⟩
  ext x
  constructor
  · intro hx
    have hx' : φ x ∈ φ '' T := ⟨x,hx,rfl⟩
    rw [hm] at hx'
    obtain ⟨y,hy,hyx⟩ := hx'.1
    refine ⟨φ.injective hyx ▸ hy,?_⟩
    intro z hz
    have hle := hx'.2 (φ z) ⟨z,hz,rfl⟩
    rw [hvalue z,hvalue x] at hle
    exact (add_le_add_iff_right _).mp hle
  · rintro ⟨hx,hmax⟩
    have hx' : φ x ∈ φ '' T := by
      rw [hm]
      refine ⟨⟨x,hx,rfl⟩,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      rw [hvalue z,hvalue x]
      exact (add_le_add_iff_right _).mpr (hmax z hz)
    obtain ⟨y,hy,hyx⟩ := hx'
    exact φ.injective hyx ▸ hy

theorem isExposed_affineIsometry_image_iff {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (φ : E →ᵃⁱ[ℝ] V) {C T : Set E} :
    IsExposed ℝ (φ '' C) (φ '' T) ↔ IsExposed ℝ C T :=
  ⟨isExposed_of_affineIsometry_image φ,isExposed_affineIsometry_image φ⟩

end LinePackings
