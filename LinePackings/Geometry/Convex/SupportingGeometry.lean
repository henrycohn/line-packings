module

public import LinePackings.Geometry.Convex.SupportingFaces
public import Mathlib.Analysis.LocallyConvex.Separation

/-! # Supporting functionals and proper exposed boundary faces

Origin interior forces every nonzero supporting functional to have positive
height. Separation from the open interior produces an actual height-one
functional at every boundary point. Proper exposed faces lie in the frontier.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isExposed_supporting_section (f : E →L[ℝ] ℝ) {A : Set E} {M : ℝ}
    (hA : ∀ x ∈ A, f x ≤ M) : IsExposed ℝ A {x ∈ A | f x = M} := by
  rintro ⟨x,hx,hfx⟩
  refine ⟨f,?_⟩
  ext y
  constructor
  · rintro ⟨hy,hfy⟩
    refine ⟨hy,?_⟩
    intro z hz
    rw [hfy]
    exact hA z hz
  · rintro ⟨hy,hmax⟩
    exact ⟨hy,le_antisymm (hA y hy) (hfx ▸ hmax x hx)⟩

theorem supporting_height_pos (f : E →L[ℝ] ℝ) (hf : f ≠ 0) {A : Set E} {M : ℝ}
    (hzero : (0 : E) ∈ interior A) (hA : ∀ x ∈ A, f x ≤ M) : 0 < M := by
  have hopen : IsOpen (f '' interior A) := f.isOpenMap_of_ne_zero hf _ isOpen_interior
  have hsub : f '' interior A ⊆ Set.Iic M := by
    rintro y ⟨x,hx,rfl⟩
    exact hA x (interior_subset hx)
  have hz : (0 : ℝ) ∈ f '' interior A := ⟨0,hzero,map_zero f⟩
  have hm := interior_maximal hsub hopen hz
  simpa only [interior_Iic,Set.mem_Iio] using hm

theorem exposed_proper_subset_frontier {A F : Set E} (hF : IsExposed ℝ A F) (hproper : F ≠ A) :
    F ⊆ frontier A := by
  intro x hx
  obtain ⟨f,hdef⟩ := hF ⟨x,hx⟩
  have hf : f ≠ 0 := by
    intro hzero
    apply hproper
    simpa [hzero] using hdef
  rw [hdef] at hx
  refine ⟨subset_closure hx.1,?_⟩
  intro hxi
  have hopen : IsOpen (f '' interior A) := f.isOpenMap_of_ne_zero hf _ isOpen_interior
  have hsub : f '' interior A ⊆ Set.Iic (f x) := by
    rintro y ⟨z,hz,rfl⟩
    exact hx.2 z (interior_subset hz)
  have hbad := interior_maximal hsub hopen (show f x ∈ f '' interior A from ⟨x,hxi,rfl⟩)
  simp only [interior_Iic,Set.mem_Iio,lt_self_iff_false] at hbad

theorem exists_unit_height_support_at_frontier {A : Set E} (hA : Convex ℝ A)
    (hzero : (0 : E) ∈ interior A) {x : E} (hx : x ∈ frontier A) :
    ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ f x = 1 ∧
      (∀ y ∈ A, f y ≤ 1) ∧ ∀ y ∈ interior A, f y < 1 := by
  obtain ⟨f,hfx,hf⟩ := separate_convex_open_set hzero hA.interior isOpen_interior hx.2
  have hne : f ≠ 0 := by
    intro hzero
    simp only [hzero,zero_apply,zero_ne_one] at hfx
  refine ⟨f,hne,hfx,?_,hf⟩
  have hle : ∀ y ∈ closure (interior A), f y ≤ 1 :=
    le_on_closure (fun y hy => (hf y hy).le) f.continuous.continuousOn continuousOn_const
  intro y hy
  apply hle
  rw [hA.closure_interior_eq_closure_of_nonempty_interior ⟨0,hzero⟩]
  exact subset_closure hy

theorem exists_unit_height_exposer {A F : Set E} (hzero : (0 : E) ∈ interior A)
    (hF : IsExposed ℝ A F) (hne : F.Nonempty) (hproper : F ≠ A) :
    ∃ g : E →L[ℝ] ℝ, g ≠ 0 ∧ (∀ y ∈ A, g y ≤ 1) ∧ F = {y ∈ A | g y = 1} := by
  obtain ⟨f,hdef⟩ := hF hne
  have hf : f ≠ 0 := by
    intro hzero
    exact hproper (by simpa [hzero] using hdef)
  obtain ⟨x,hx⟩ := hne
  rw [hdef] at hx
  have hpos : 0 < f x := supporting_height_pos f hf hzero hx.2
  let g : E →L[ℝ] ℝ := (f x)⁻¹ • f
  have hgx : g x = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
  have hg : g ≠ 0 := by
    intro hzero
    simp only [hzero,zero_apply,zero_ne_one] at hgx
  have hbound : ∀ y ∈ A, g y ≤ 1 := by
    intro y hy
    change (f x)⁻¹*f y ≤ 1
    calc
      (f x)⁻¹*f y ≤ (f x)⁻¹*f x :=
        mul_le_mul_of_nonneg_left (hx.2 y hy) (inv_pos.mpr hpos).le
      _ = 1 := hgx
  refine ⟨g,hg,hbound,?_⟩
  ext y
  constructor
  · intro hy
    rw [hdef] at hy
    have heq : f y = f x := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
    refine ⟨hy.1,?_⟩
    change (f x)⁻¹*f y = 1
    rw [heq]
    exact hgx
  · rintro ⟨hy,hgy⟩
    have heq : f y = f x := by
      apply mul_left_cancel₀ (inv_ne_zero (ne_of_gt hpos))
      change g y = g x
      exact hgy.trans hgx.symm
    rw [hdef]
    refine ⟨hy,?_⟩
    intro z hz
    rw [heq]
    exact hx.2 z hz

end LinePackings
