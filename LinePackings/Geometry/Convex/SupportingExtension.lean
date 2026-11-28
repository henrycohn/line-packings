module

public import LinePackings.Geometry.Convex.SupportingGeometry
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First activation enlarges a supporting face

A perturbing functional annihilates every old active generator. Among the
finitely many positive perturbation values, the first attained slack ratio
activates a new generator while retaining all old ones. No simplicial or
affine-independence hypothesis is used.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_supporting_extension {S : Set E} (hfinite : S.Finite)
    (hsym : ∀ x ∈ S, -x ∈ S) (hspan : Submodule.span ℝ S = ⊤)
    (f : E →L[ℝ] ℝ) (hf : ∀ x ∈ S, f x ≤ 1)
    (hactive : Submodule.span ℝ {x ∈ S | f x = 1} ≠ ⊤) :
    ∃ k : E →L[ℝ] ℝ, k ≠ 0 ∧ (∀ x ∈ S, k x ≤ 1) ∧
      (∀ x ∈ S, f x = 1 → k x = 1) ∧ ∃ x ∈ S, f x < 1 ∧ k x = 1 := by
  classical
  let W := Submodule.span ℝ {x ∈ S | f x = 1}
  have horth : Wᗮ ≠ ⊥ := by
    intro h
    exact hactive (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨w,hw,hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
  let g : E →L[ℝ] ℝ := innerSL ℝ w
  have hvanish (x : E) (hx : x ∈ S) (hfx : f x = 1) : g x = 0 :=
    W.inner_left_of_mem_orthogonal (Submodule.subset_span ⟨hx,hfx⟩) hw
  have hpositive : ∃ x ∈ S, 0 < g x := by
    by_contra! h
    have hz : ∀ x ∈ S, g x = 0 := by
      intro x hx
      have hneg := h (-x) (hsym x hx)
      rw [map_neg] at hneg
      linarith only [h x hx,hneg]
    have hker : Submodule.span ℝ S ≤ LinearMap.ker g.toLinearMap :=
      Submodule.span_le.mpr hz
    rw [hspan] at hker
    have hgzero : inner ℝ w w = 0 := hker (show w ∈ (⊤ : Submodule ℝ E) from trivial)
    exact hw0 (inner_self_eq_zero.mp hgzero)
  let J := {x ∈ S | 0 < g x}
  have hJfinite : J.Finite := hfinite.subset (fun _ h => h.1)
  have hJne : J.Nonempty := by
    obtain ⟨x,hx,hg⟩ := hpositive
    exact ⟨x,hx,hg⟩
  have hstrict (x : E) (hx : x ∈ J) : f x < 1 := by
    apply lt_of_le_of_ne (hf x hx.1)
    intro heq
    exact (ne_of_gt hx.2) (hvanish x hx.1 heq)
  obtain ⟨x₀,hx₀,hmin⟩ := Set.exists_min_image J (fun x => (1-f x)/g x) hJfinite hJne
  let t := (1-f x₀)/g x₀
  have ht : 0 < t := div_pos (sub_pos.mpr (hstrict x₀ hx₀)) hx₀.2
  let k : E →L[ℝ] ℝ := f+t • g
  have hbound (x : E) (hx : x ∈ S) : k x ≤ 1 := by
    change f x+t*g x ≤ 1
    by_cases hg : 0 < g x
    · have hratio : t*g x ≤ 1-f x := (le_div_iff₀ hg).mp (hmin x ⟨hx,hg⟩)
      linarith only [hratio]
    · have hterm : t*g x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hg)
      linarith only [hf x hx,hterm]
  have hpreserve (x : E) (hx : x ∈ S) (hfx : f x = 1) : k x = 1 := by
    change f x+t*g x = 1
    rw [hfx,hvanish x hx hfx,mul_zero,add_zero]
  have hnew : k x₀ = 1 := by
    change f x₀+((1-f x₀)/g x₀)*g x₀ = 1
    rw [div_mul_cancel₀ _ (ne_of_gt hx₀.2)]
    ring
  have hk : k ≠ 0 := by
    intro hzero
    simp only [hzero,zero_apply,zero_ne_one] at hnew
  exact ⟨k,hk,hbound,hpreserve,x₀,hx₀.1,hstrict x₀ hx₀,hnew⟩

end LinePackings
