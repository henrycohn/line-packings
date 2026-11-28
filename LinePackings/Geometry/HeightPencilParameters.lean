module

public import LinePackings.Geometry.UnitHeightIndependence
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # All height-one supports through two distinct points form one affine line

The orthogonal complement of the endpoint span has dimension one. Riesz
representation then gives a unique real parameter for every continuous
linear functional with the prescribed two endpoint values.
-/

public section

namespace LinePackings

theorem exists_unit_height_pencil {p q : Space 3} (hpq : p ≠ q)
    (f₀ : Space 3 →L[ℝ] ℝ) (hp : f₀ p = 1) (hq : f₀ q = 1) :
    ∃ g : Space 3 →L[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g q = 0 ∧
      ∀ f : Space 3 →L[ℝ] ℝ, (f p = 1 ∧ f q = 1) ↔ ∃! t : ℝ, f = f₀+t • g := by
  let W := Submodule.span ℝ ({p,q} : Set (Space 3))
  have hdim : Module.finrank ℝ W = 2 := finrank_span_pair_of_common_height hpq f₀.toLinearMap hp hq
  have hsum := W.finrank_add_finrank_orthogonal
  norm_num only [Space,finrank_euclideanSpace,Fintype.card_fin] at hsum
  have horthdim : Module.finrank ℝ Wᗮ = 1 := by omega
  have horth : Wᗮ ≠ ⊥ := by
    intro hz
    have htop : W = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hz
    rw [htop,finrank_top] at hdim
    norm_num only [Space,finrank_euclideanSpace,Fintype.card_fin] at hdim
  obtain ⟨n,hn,hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
  let g : Space 3 →L[ℝ] ℝ := innerSL ℝ n
  have hgn : g n ≠ 0 := inner_self_ne_zero.mpr hn0
  have hg : g ≠ 0 := by
    intro hz
    apply hgn
    rw [hz,zero_apply]
  have hpW : p ∈ W := Submodule.subset_span (Set.mem_insert p _)
  have hqW : q ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton q))
  have hgp : g p = 0 := W.inner_left_of_mem_orthogonal hpW hn
  have hgq : g q = 0 := W.inner_left_of_mem_orthogonal hqW hn
  have horthspan : Wᗮ = Submodule.span ℝ ({n} : Set (Space 3)) :=
    eq_span_singleton_of_mem_of_finrank_eq_one horthdim hn hn0
  refine ⟨g,hg,hgp,hgq,?_⟩
  intro f
  constructor
  · rintro ⟨hfp,hfq⟩
    have hker : W ≤ LinearMap.ker (f-f₀).toLinearMap := by
      apply Submodule.span_le.mpr
      intro x hx
      rcases hx with hx | hx
      · have hxp : x = p := hx
        subst x
        change f p-f₀ p = 0
        rw [hfp,hp,sub_self]
      · have hxq : x = q := hx
        subst x
        change f q-f₀ q = 0
        rw [hfq,hq,sub_self]
    let v := (InnerProductSpace.toDual ℝ (Space 3)).symm (f-f₀)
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
    have h := congrArg (fun k : Space 3 →L[ℝ] ℝ => k n) (hs.symm.trans heq)
    change f₀ n+s*g n = f₀ n+t*g n at h
    exact mul_right_cancel₀ hgn (add_left_cancel h)
  · rintro ⟨t,rfl,_⟩
    constructor
    · change f₀ p+t*g p = 1
      rw [hp,hgp,mul_zero,add_zero]
    · change f₀ q+t*g q = 1
      rw [hq,hgq,mul_zero,add_zero]

end LinePackings
