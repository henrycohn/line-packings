module

public import LinePackings.Geometry.Convex.SupportingGeometry
public import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A strict finite tilt retains exactly the intended subface generators

The perturbation is nonpositive on the old active set. A strict half-step
before the first positive-direction activation prevents every old inactive
generator from entering. The empty positive-direction set is handled by
an ordinary positive step, without assuming a minimum exists there.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_strict_positive_step {S : Set E} (hfinite : S.Finite)
    (f ψ : E →L[ℝ] ℝ) (hf : ∀ x ∈ S, f x ≤ 1)
    (hactive : ∀ x ∈ S, f x = 1 → ψ x ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, 0 < ψ x → ε*ψ x < 1-f x := by
  let J := {x ∈ S | 0 < ψ x}
  by_cases hJ : J.Nonempty
  · have hJfinite : J.Finite := hfinite.subset (fun _ h => h.1)
    have hstrict (x : E) (hx : x ∈ J) : f x < 1 := by
      apply lt_of_le_of_ne (hf x hx.1)
      intro heq
      exact (not_le_of_gt hx.2) (hactive x hx.1 heq)
    obtain ⟨x₀,hx₀,hmin⟩ := Set.exists_min_image J (fun x => (1-f x)/ψ x) hJfinite hJ
    let μ := (1-f x₀)/ψ x₀
    have hμ : 0 < μ := div_pos (sub_pos.mpr (hstrict x₀ hx₀)) hx₀.2
    refine ⟨μ/2,by linarith only [hμ],?_⟩
    intro x hx hψ
    apply (lt_div_iff₀ hψ).mp
    have hsmall : μ/2 < μ := by linarith only [hμ]
    exact hsmall.trans_le (hmin x ⟨hx,hψ⟩)
  · exact ⟨1,zero_lt_one,fun x hx hψ => False.elim (hJ ⟨x,hx,hψ⟩)⟩

theorem exists_strict_supporting_tilt {S : Set E} (hfinite : S.Finite)
    (f g : E →L[ℝ] ℝ) (d : ℝ) (hf : ∀ x ∈ S, f x ≤ 1)
    (hg : ∀ x ∈ S, f x = 1 → g x ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S,
      (f+ε • (g-d • f)) x ≤ 1 ∧
        ((f+ε • (g-d • f)) x = 1 ↔ f x = 1 ∧ g x = d) := by
  let ψ : E →L[ℝ] ℝ := g-d • f
  have hactive : ∀ x ∈ S, f x = 1 → ψ x ≤ 0 := by
    intro x hx hfx
    change g x-d*f x ≤ 0
    rw [hfx,mul_one]
    exact sub_nonpos.mpr (hg x hx hfx)
  obtain ⟨ε,hε,hstep⟩ := exists_strict_positive_step hfinite f ψ hf hactive
  refine ⟨ε,hε,?_⟩
  intro x hx
  by_cases hfx : f x = 1
  · have hψ : ψ x ≤ 0 := hactive x hx hfx
    have hbound : (f+ε • ψ) x ≤ 1 := by
      change f x+ε*ψ x ≤ 1
      have hprod := mul_nonpos_of_nonneg_of_nonpos hε.le hψ
      linarith only [hfx,hprod]
    refine ⟨hbound,?_⟩
    change f x+ε*(g x-d*f x) = 1 ↔ f x = 1 ∧ g x = d
    rw [hfx,mul_one]
    constructor
    · intro h
      have hprod : ε*(g x-d) = 0 := by linarith only [h]
      have hzero := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hε)
      exact ⟨rfl,sub_eq_zero.mp hzero⟩
    · rintro ⟨_,hgd⟩
      rw [hgd,sub_self,mul_zero,add_zero]
  · have hstrict : (f+ε • ψ) x < 1 := by
      change f x+ε*ψ x < 1
      by_cases hψ : 0 < ψ x
      · have h := hstep x hx hψ
        linarith only [h]
      · have hprod := mul_nonpos_of_nonneg_of_nonpos hε.le (le_of_not_gt hψ)
        have hfstrict := lt_of_le_of_ne (hf x hx) hfx
        linarith only [hprod,hfstrict]
    exact ⟨hstrict.le,⟨fun h => False.elim ((ne_of_lt hstrict) h),
      fun h => False.elim (hfx h.1)⟩⟩

end LinePackings
