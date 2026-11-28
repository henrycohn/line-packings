module

public import LinePackings.Geometry.Convex.SupportingGeometry
public import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The full feasible interval of a prescribed supporting pencil

Two attained positive slack minima, for `g` and `-g`, give the exact closed
interval of parameters for `f+t*g`. The direction is prescribed, every
endpoint is retained, and all old inactive generators stay strictly
inactive at interior parameters.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_positive_generator_of_symmetric_span {S : Set E}
    (hsym : ∀ x ∈ S, -x ∈ S) (hspan : Submodule.span ℝ S = ⊤)
    (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : ∃ x ∈ S, 0 < g x := by
  by_contra! h
  have hz : ∀ x ∈ S, g x = 0 := by
    intro x hx
    have hn := h (-x) (hsym x hx)
    rw [map_neg] at hn
    linarith only [h x hx,hn]
  have hker : Submodule.span ℝ S ≤ LinearMap.ker g.toLinearMap := Submodule.span_le.mpr hz
  rw [hspan] at hker
  apply hg
  ext x
  exact hker (show x ∈ (⊤ : Submodule ℝ E) from trivial)

private theorem exists_positive_slack_minimum {S : Set E} (hfinite : S.Finite)
    (f g : E →L[ℝ] ℝ) (hf : ∀ x ∈ S, f x ≤ 1)
    (hzero : ∀ x ∈ S, f x = 1 → g x = 0) (hpos : ∃ x ∈ S, 0 < g x) :
    ∃ a : ℝ, 0 < a ∧ (∀ x ∈ S, 0 < g x → a*g x ≤ 1-f x) ∧
      ∃ x ∈ S, 0 < g x ∧ f x < 1 ∧ a*g x = 1-f x := by
  let J := {x ∈ S | 0 < g x}
  have hJ : J.Finite := hfinite.subset (fun _ h => h.1)
  have hJne : J.Nonempty := by obtain ⟨x,hx,hg⟩ := hpos; exact ⟨x,hx,hg⟩
  have hstrict (x : E) (hx : x ∈ J) : f x < 1 := by
    apply lt_of_le_of_ne (hf x hx.1)
    intro heq
    exact (ne_of_gt hx.2) (hzero x hx.1 heq)
  obtain ⟨x₀,hx₀,hmin⟩ := Set.exists_min_image J (fun x => (1-f x)/g x) hJ hJne
  refine ⟨(1-f x₀)/g x₀,div_pos (sub_pos.mpr (hstrict x₀ hx₀)) hx₀.2,?_,
    x₀,hx₀.1,hx₀.2,hstrict x₀ hx₀,div_mul_cancel₀ _ (ne_of_gt hx₀.2)⟩
  intro x hx hg
  exact (le_div_iff₀ hg).mp (hmin x ⟨hx,hg⟩)

theorem supporting_pencil_preserves_active {S : Set E} (f g : E →L[ℝ] ℝ)
    (hzero : ∀ x ∈ S, f x = 1 → g x = 0) (t : ℝ) {x : E}
    (hx : x ∈ S) (hfx : f x = 1) : (f+t • g) x = 1 := by
  change f x+t*g x = 1
  rw [hfx,hzero x hx hfx,mul_zero,add_zero]

theorem exists_supporting_pencil_interval_of_signs {S : Set E} (hfinite : S.Finite)
    (f g : E →L[ℝ] ℝ) (hf : ∀ x ∈ S, f x ≤ 1)
    (hzero : ∀ x ∈ S, f x = 1 → g x = 0)
    (hpos : ∃ x ∈ S, 0 < g x) (hneg : ∃ x ∈ S, g x < 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ t : ℝ, (∀ x ∈ S, (f+t • g) x ≤ 1) ↔ -b ≤ t ∧ t ≤ a) ∧
      (∃ x ∈ S, 0 < g x ∧ f x < 1 ∧ (f+a • g) x = 1) ∧
      (∃ x ∈ S, g x < 0 ∧ f x < 1 ∧ (f+(-b) • g) x = 1) ∧
      ∀ t : ℝ, -b < t → t < a → ∀ x ∈ S, f x < 1 → (f+t • g) x < 1 := by
  obtain ⟨a,ha,hupper,xPos,hxPos,hgPos,hfPos,heqPos⟩ := exists_positive_slack_minimum hfinite f g hf hzero
    hpos
  have hzeroNeg : ∀ x ∈ S, f x = 1 → (-g) x = 0 := by
    intro x hx hfx
    change -(g x) = 0
    rw [hzero x hx hfx,neg_zero]
  obtain ⟨b,hb,hlower,xNeg,hxNeg,hgNeg,hfNeg,heqNeg⟩ := exists_positive_slack_minimum hfinite f (-g) hf hzeroNeg
    (by obtain ⟨x,hx,hgx⟩ := hneg; exact ⟨x,hx,neg_pos.mpr hgx⟩)
  change 0 < -g xNeg at hgNeg
  change b*(-g xNeg) = 1-f xNeg at heqNeg
  have hlow (x : E) (hx : x ∈ S) (hneg : g x < 0) : (-b)*g x ≤ 1-f x := by
    have h := hlower x hx (show 0 < (-g) x from neg_pos.mpr hneg)
    change b*(-g x) ≤ 1-f x at h
    nlinarith only [h]
  have hright : (f+a • g) xPos = 1 := by
    change f xPos+a*g xPos = 1
    linarith only [heqPos]
  have hleft : (f+(-b) • g) xNeg = 1 := by
    change f xNeg+(-b)*g xNeg = 1
    nlinarith only [heqNeg]
  refine ⟨a,b,ha,hb,?_,⟨xPos,hxPos,hgPos,hfPos,hright⟩,
    ⟨xNeg,hxNeg,neg_pos.mp hgNeg,hfNeg,hleft⟩,?_⟩
  · intro t
    constructor
    · intro hbound
      have hp := hbound xPos hxPos
      have hn := hbound xNeg hxNeg
      change f xPos+t*g xPos ≤ 1 at hp
      change f xNeg+t*g xNeg ≤ 1 at hn
      have hprodP : 0 ≤ (a-t)*g xPos := by nlinarith only [hp,heqPos]
      have hprodN : 0 ≤ (t+b)*(-g xNeg) := by nlinarith only [hn,heqNeg]
      have hhi := (mul_nonneg_iff_of_pos_right hgPos).mp hprodP
      have hlo := (mul_nonneg_iff_of_pos_right hgNeg).mp hprodN
      constructor <;> linarith only [hhi,hlo]
    · rintro ⟨htlo,hthi⟩ x hx
      change f x+t*g x ≤ 1
      rcases lt_trichotomy (g x) 0 with hneg | hzero | hpos
      · have hmul := mul_le_mul_of_nonpos_right htlo hneg.le
        have hmin := hlow x hx hneg
        linarith only [hmul,hmin]
      · rw [hzero,mul_zero,add_zero]
        exact hf x hx
      · have hmul := mul_le_mul_of_nonneg_right hthi hpos.le
        have hmin := hupper x hx hpos
        linarith only [hmul,hmin]
  · intro t htlo hthi x hx hfx
    change f x+t*g x < 1
    rcases lt_trichotomy (g x) 0 with hneg | hzero | hpos
    · have hmul := mul_lt_mul_of_neg_right htlo hneg
      have hmin := hlow x hx hneg
      linarith only [hmul,hmin]
    · rw [hzero,mul_zero,add_zero]
      exact hfx
    · have hmul := mul_lt_mul_of_pos_right hthi hpos
      have hmin := hupper x hx hpos
      linarith only [hmul,hmin]

theorem exists_supporting_pencil_interval {S : Set E} (hfinite : S.Finite)
    (hsym : ∀ x ∈ S, -x ∈ S) (hspan : Submodule.span ℝ S = ⊤)
    (f g : E →L[ℝ] ℝ) (hf : ∀ x ∈ S, f x ≤ 1) (hg : g ≠ 0)
    (hzero : ∀ x ∈ S, f x = 1 → g x = 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ t : ℝ, (∀ x ∈ S, (f+t • g) x ≤ 1) ↔ -b ≤ t ∧ t ≤ a) ∧
      (∃ x ∈ S, 0 < g x ∧ f x < 1 ∧ (f+a • g) x = 1) ∧
      (∃ x ∈ S, g x < 0 ∧ f x < 1 ∧ (f+(-b) • g) x = 1) ∧
      ∀ t : ℝ, -b < t → t < a → ∀ x ∈ S, f x < 1 → (f+t • g) x < 1 := by
  apply exists_supporting_pencil_interval_of_signs hfinite f g hf hzero
  · exact exists_positive_generator_of_symmetric_span hsym hspan g hg
  · obtain ⟨x,hx,hgx⟩ := exists_positive_generator_of_symmetric_span hsym hspan (-g) (neg_ne_zero.mpr hg)
    exact ⟨x,hx,neg_pos.mp hgx⟩

theorem exists_positive_generator_of_interior_convexHull {S : Set E}
    (hinterior : (0 : E) ∈ interior (convexHull ℝ S))
    (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : ∃ x ∈ S, 0 < g x := by
  by_contra! h
  exact (lt_irrefl (0 : ℝ))
    (supporting_height_pos g hg hinterior (linear_le_on_convexHull g h))

theorem exists_supporting_pencil_interval_of_interior {S : Set E} (hfinite : S.Finite)
    (hinterior : (0 : E) ∈ interior (convexHull ℝ S))
    (f g : E →L[ℝ] ℝ) (hf : ∀ x ∈ S, f x ≤ 1) (hg : g ≠ 0)
    (hzero : ∀ x ∈ S, f x = 1 → g x = 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ t : ℝ, (∀ x ∈ S, (f+t • g) x ≤ 1) ↔ -b ≤ t ∧ t ≤ a) ∧
      (∃ x ∈ S, 0 < g x ∧ f x < 1 ∧ (f+a • g) x = 1) ∧
      (∃ x ∈ S, g x < 0 ∧ f x < 1 ∧ (f+(-b) • g) x = 1) ∧
      ∀ t : ℝ, -b < t → t < a → ∀ x ∈ S, f x < 1 → (f+t • g) x < 1 := by
  apply exists_supporting_pencil_interval_of_signs hfinite f g hf hzero
  · exact exists_positive_generator_of_interior_convexHull hinterior g hg
  · obtain ⟨x,hx,hgx⟩ := exists_positive_generator_of_interior_convexHull hinterior (-g) (neg_ne_zero.mpr hg)
    exact ⟨x,hx,neg_pos.mp hgx⟩

end LinePackings
