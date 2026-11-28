module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The complete pencil of planar functionals fixing one height-one point

The real orthogonal complement of a nonzero complex vector has dimension
one. Riesz representation gives one nonzero direction and a unique real
parameter for every continuous real linear functional with the fixed value.
-/

public section

namespace LinePackings

theorem exists_planar_unit_height_pencil {p : ℂ} (f₀ : ℂ →L[ℝ] ℝ) (hp : f₀ p = 1) :
    ∃ g : ℂ →L[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧
      ∀ f : ℂ →L[ℝ] ℝ, f p = 1 ↔ ∃! t : ℝ, f = f₀+t • g := by
  have hp0 : p ≠ 0 := by
    intro hz
    simp only [hz,map_zero,zero_ne_one] at hp
  let W := Submodule.span ℝ ({p} : Set ℂ)
  have hdim : Module.finrank ℝ W = 1 := finrank_span_singleton hp0
  have hsum := W.finrank_add_finrank_orthogonal
  rw [Complex.finrank_real_complex] at hsum
  have horthdim : Module.finrank ℝ Wᗮ = 1 := by omega
  have horth : Wᗮ ≠ ⊥ := by
    intro hz
    rw [hz,finrank_bot] at horthdim
    norm_num at horthdim
  obtain ⟨n,hn,hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
  let g : ℂ →L[ℝ] ℝ := innerSL ℝ n
  have hgn : g n ≠ 0 := inner_self_ne_zero.mpr hn0
  have hg : g ≠ 0 := by
    intro hz
    apply hgn
    rw [hz,zero_apply]
  have hpW : p ∈ W := Submodule.subset_span (Set.mem_singleton p)
  have hgp : g p = 0 := W.inner_left_of_mem_orthogonal hpW hn
  have horthspan : Wᗮ = Submodule.span ℝ ({n} : Set ℂ) :=
    eq_span_singleton_of_mem_of_finrank_eq_one horthdim hn hn0
  refine ⟨g,hg,hgp,?_⟩
  intro f
  constructor
  · intro hfp
    have hker : W ≤ LinearMap.ker (f-f₀).toLinearMap := by
      apply Submodule.span_le.mpr
      intro x hx
      have hxp : x = p := hx
      subst x
      change f p-f₀ p = 0
      rw [hfp,hp,sub_self]
    let v := (InnerProductSpace.toDual ℝ ℂ).symm (f-f₀)
    have hv : v ∈ Wᗮ := by
      apply (W.mem_orthogonal v).mpr
      intro x hx
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply.trans (hker hx)
    rw [horthspan] at hv
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hv
    have heq : f = f₀+t • g := by
      ext x
      have hrep : (f-f₀) x = t*g x := by
        rw [← InnerProductSpace.toDual_symm_apply]
        change inner ℝ v x = t*g x
        rw [← ht,real_inner_smul_left]
        rfl
      change f x-f₀ x = t*g x at hrep
      change f x = f₀ x+t*g x
      linarith only [hrep]
    refine ⟨t,heq,?_⟩
    intro s hs
    have h := congrArg (fun k : ℂ →L[ℝ] ℝ => k n) (hs.symm.trans heq)
    change f₀ n+s*g n = f₀ n+t*g n at h
    exact mul_right_cancel₀ hgn (add_left_cancel h)
  · rintro ⟨t,rfl,_⟩
    change f₀ p+t*g p = 1
    rw [hp,hgp,mul_zero,add_zero]

end LinePackings
