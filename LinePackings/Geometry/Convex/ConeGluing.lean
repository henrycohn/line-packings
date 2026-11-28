module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Convexity of an actual union of two cones across a two-ray face

This is the algebraic gluing step. The two endpoint forms cut the shared
plane down to the nonnegative hull of its two rays. They force the crossing
of every cross-cone segment into that common face. Global form inequalities
are inputs here; their derivation from local sectors is a separate step.
-/

public section

namespace LinePackings

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem mem_coneHull_pair {p q x : E} :
    x ∈ PointedCone.hull ℝ ({p,q} : Set E) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • p+b • q = x := by
  rw [PointedCone.hull,Submodule.mem_span_pair]
  exact ⟨fun ⟨a,b,h⟩ => ⟨a.val,b.val,a.property,b.property,h⟩,
    fun ⟨a,b,ha,hb,h⟩ => ⟨⟨a,ha⟩,⟨b,hb⟩,h⟩⟩

theorem coneHull_pair_le_of_mem (C : PointedCone ℝ E) {p q : E}
    (hp : p ∈ C) (hq : q ∈ C) : PointedCone.hull ℝ ({p,q} : Set E) ≤ C := by
  intro x hx
  obtain ⟨a,b,ha,hb,rfl⟩ := mem_coneHull_pair.mp hx
  exact C.add_mem (PointedCone.smul_mem C ha hp) (PointedCone.smul_mem C hb hq)

theorem mem_coneHull_pair_of_forms {p q z : E} (f g : E →ₗ[ℝ] ℝ)
    (hfp : f p = 0) (hfq : 0 < f q) (hgq : g q = 0) (hgp : 0 < g p)
    (hz : z ∈ Submodule.span ℝ ({p,q} : Set E)) (hfz : 0 ≤ f z) (hgz : 0 ≤ g z) :
    z ∈ PointedCone.hull ℝ ({p,q} : Set E) := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
  simp only [map_add,map_smul,smul_eq_mul,hfp,hgq,mul_zero,zero_add,add_zero] at hfz hgz
  exact mem_coneHull_pair.mpr ⟨a,b,(mul_nonneg_iff_of_pos_right hgp).mp hgz,
    (mul_nonneg_iff_of_pos_right hfq).mp hfz,rfl⟩

theorem cone_inter_eq_coneHull_pair (C D : PointedCone ℝ E) {p q : E}
    (hpC : p ∈ C) (hqC : q ∈ C) (hpD : p ∈ D) (hqD : q ∈ D)
    (h f g : E →ₗ[ℝ] ℝ) (hker : LinearMap.ker h = Submodule.span ℝ ({p,q} : Set E))
    (hC : ∀ x ∈ C, 0 ≤ h x) (hD : ∀ x ∈ D, h x ≤ 0)
    (hfp : f p = 0) (hfq : 0 < f q) (hgq : g q = 0) (hgp : 0 < g p)
    (hf : ∀ x ∈ (C : Set E) ∪ (D : Set E), 0 ≤ f x)
    (hg : ∀ x ∈ (C : Set E) ∪ (D : Set E), 0 ≤ g x) :
    (C : Set E) ∩ (D : Set E) = PointedCone.hull ℝ ({p,q} : Set E) := by
  ext z
  constructor
  · rintro ⟨hzC,hzD⟩
    apply mem_coneHull_pair_of_forms f g hfp hfq hgq hgp ?_
      (hf z (Or.inl hzC)) (hg z (Or.inl hzC))
    rw [← hker]
    exact le_antisymm (hD z hzD) (hC z hzC)
  · intro hz
    exact ⟨coneHull_pair_le_of_mem C hpC hqC hz,coneHull_pair_le_of_mem D hpD hqD hz⟩

private theorem add_mem_union_of_plane_crossing (C D : PointedCone ℝ E)
    (h : E →ₗ[ℝ] ℝ) (hC : ∀ x ∈ C, 0 ≤ h x) (hD : ∀ x ∈ D, h x ≤ 0)
    (hcross : ∀ x ∈ C, ∀ y ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      h (a • x+b • y) = 0 → a • x+b • y ∈ C ∧ a • x+b • y ∈ D)
    {x y : E} (hx : x ∈ C) (hy : y ∈ D) : x+y ∈ (C : Set E) ∪ (D : Set E) := by
  have hx0 := hC x hx
  have hy0 := hD y hy
  by_cases hxzero : h x = 0
  · have hm := (hcross x hx y hy 1 0 (by norm_num) (by norm_num)
      (by simpa only [one_smul,zero_smul,add_zero] using hxzero)).2
    exact Or.inr (D.add_mem (by simpa only [one_smul,zero_smul,add_zero] using hm) hy)
  by_cases hyzero : h y = 0
  · have hm := (hcross x hx y hy 0 1 (by norm_num) (by norm_num)
      (by simpa only [one_smul,zero_smul,zero_add] using hyzero)).1
    exact Or.inl (C.add_mem hx (by simpa only [one_smul,zero_smul,zero_add] using hm))
  have hz := hcross x hx y hy (-h y) (h x) (neg_nonneg.mpr hy0) hx0 (by
    simp only [map_add,map_smul,smul_eq_mul]
    ring)
  by_cases hsum : 0 ≤ h x+h y
  · have hcoef : 0 ≤ 1+h y/h x := by
      simpa only [add_div,div_self hxzero] using div_nonneg hsum hx0
    have hm := C.add_mem (PointedCone.smul_mem C (inv_nonneg.mpr hx0) hz.1)
      (PointedCone.smul_mem C hcoef hx)
    have heq : (h x)⁻¹ • (-h y • x+h x • y)+(1+h y/h x) • x = x+y := by
      rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hxzero,one_smul,div_eq_mul_inv]
      module
    exact Or.inl (heq ▸ hm)
  · have hcoef : 0 ≤ 1+h x/h y := by
      have hsum' : h x+h y ≤ 0 := le_of_lt (lt_of_not_ge hsum)
      have hquot := div_nonneg_of_nonpos hsum' hy0
      simpa only [add_div,div_self hyzero,add_comm] using hquot
    have hm := D.add_mem (PointedCone.smul_mem D (neg_nonneg.mpr (inv_nonpos.mpr hy0)) hz.2)
      (PointedCone.smul_mem D hcoef hy)
    have heq : -(h y)⁻¹ • (-h y • x+h x • y)+(1+h x/h y) • y = x+y := by
      rw [smul_add,smul_smul,smul_smul,neg_mul_neg,inv_mul_cancel₀ hyzero,one_smul,
        div_eq_mul_inv]
      module
    exact Or.inr (heq ▸ hm)

theorem convex_cone_union_of_forms (C D : PointedCone ℝ E) {p q : E}
    (hpC : p ∈ C) (hqC : q ∈ C) (hpD : p ∈ D) (hqD : q ∈ D)
    (h f g : E →ₗ[ℝ] ℝ) (hker : LinearMap.ker h = Submodule.span ℝ ({p,q} : Set E))
    (hC : ∀ x ∈ C, 0 ≤ h x) (hD : ∀ x ∈ D, h x ≤ 0)
    (hfp : f p = 0) (hfq : 0 < f q) (hgq : g q = 0) (hgp : 0 < g p)
    (hf : ∀ x ∈ (C : Set E) ∪ (D : Set E), 0 ≤ f x)
    (hg : ∀ x ∈ (C : Set E) ∪ (D : Set E), 0 ≤ g x) :
    Convex ℝ ((C : Set E) ∪ (D : Set E)) := by
  have hcross : ∀ x ∈ C, ∀ y ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      h (a • x+b • y) = 0 → a • x+b • y ∈ C ∧ a • x+b • y ∈ D := by
    intro x hx y hy a b ha hb hab
    have hz := mem_coneHull_pair_of_forms f g hfp hfq hgq hgp (z := a • x+b • y)
      (by rw [← hker]; exact hab)
      (by simpa only [map_add,map_smul,smul_eq_mul] using
        add_nonneg (mul_nonneg ha (hf x (Or.inl hx))) (mul_nonneg hb (hf y (Or.inr hy))))
      (by simpa only [map_add,map_smul,smul_eq_mul] using
        add_nonneg (mul_nonneg ha (hg x (Or.inl hx))) (mul_nonneg hb (hg y (Or.inr hy))))
    exact ⟨coneHull_pair_le_of_mem C hpC hqC hz,coneHull_pair_le_of_mem D hpD hqD hz⟩
  have hadd {x y : E} (hx : x ∈ (C : Set E) ∪ (D : Set E))
      (hy : y ∈ (C : Set E) ∪ (D : Set E)) : x+y ∈ (C : Set E) ∪ (D : Set E) := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (C.add_mem hx hy)
    · exact add_mem_union_of_plane_crossing C D h hC hD hcross hx hy
    · simpa only [add_comm] using add_mem_union_of_plane_crossing C D h hC hD hcross hy hx
    · exact Or.inr (D.add_mem hx hy)
  intro x hx y hy a b ha hb _
  apply hadd
  · exact hx.elim (fun h => Or.inl (PointedCone.smul_mem C ha h))
      (fun h => Or.inr (PointedCone.smul_mem D ha h))
  · exact hy.elim (fun h => Or.inl (PointedCone.smul_mem C hb h))
      (fun h => Or.inr (PointedCone.smul_mem D hb h))

theorem cone_sup_eq_union_of_convex (C D : PointedCone ℝ E)
    (hconv : Convex ℝ ((C : Set E) ∪ (D : Set E))) :
    ((C ⊔ D : PointedCone ℝ E) : Set E) = (C : Set E) ∪ (D : Set E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    have hm := hconv (Or.inl ha) (Or.inr hb) (a := (1:ℝ)/2) (b := (1:ℝ)/2)
      (by norm_num) (by norm_num) (by norm_num)
    have heq : (2:ℝ) • ((1/2:ℝ) • a+(1/2:ℝ) • b) = a+b := by module
    rcases hm with hm | hm
    · exact Or.inl (heq ▸ PointedCone.smul_mem C (by norm_num : (0:ℝ) ≤ 2) hm)
    · exact Or.inr (heq ▸ PointedCone.smul_mem D (by norm_num : (0:ℝ) ≤ 2) hm)
  · exact fun hx => hx.elim (fun h => (le_sup_left : C ≤ C ⊔ D) h)
      (fun h => (le_sup_right : D ≤ C ⊔ D) h)

end LinePackings
