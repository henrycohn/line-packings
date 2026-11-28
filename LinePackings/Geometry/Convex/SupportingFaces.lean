module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

/-! # Exact recovery of exposed faces from their active generators

A supporting section of a convex hull is the convex hull of all generators
at the supporting height, including empty active sets and coplanar groups.
Consequently a finite hull has finitely many exposed face sets, even though
it can have infinitely many exposing functionals.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem linear_le_on_convexHull (f : E →L[ℝ] ℝ) {S : Set E} {M : ℝ}
    (hS : ∀ x ∈ S, f x ≤ M) : ∀ x ∈ convexHull ℝ S, f x ≤ M := by
  intro x hx
  have hsubset : S ⊆ {y | f y ≤ M} := hS
  exact convexHull_min hsubset (convex_halfSpace_le f.toLinearMap.isLinear M) hx

theorem linear_eq_on_convexHull (f : E →L[ℝ] ℝ) {S : Set E} {M : ℝ}
    (hS : ∀ x ∈ S, f x = M) : ∀ x ∈ convexHull ℝ S, f x = M := by
  intro x hx
  have hsubset : S ⊆ {y | f y = M} := hS
  exact convexHull_min hsubset (convex_hyperplane f.toLinearMap.isLinear M) hx

private theorem convex_strict_sublevel_union (f : E →L[ℝ] ℝ) {T : Set E} {M : ℝ}
    (hT : Convex ℝ T) (hfT : ∀ x ∈ T, f x = M) : Convex ℝ {x | f x < M ∨ x ∈ T} := by
  intro x hx y hy a b ha hb hab
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by simpa only [ha0,zero_add] using hab
    simpa only [ha0,hb1,zero_smul,one_smul,zero_add] using hy
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by simpa only [hb0,add_zero] using hab
    simpa only [ha1,hb0,zero_smul,one_smul,add_zero] using hx
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hfx : f x ≤ M := hx.elim le_of_lt (fun h => (hfT x h).le)
  have hfy : f y ≤ M := hy.elim le_of_lt (fun h => (hfT y h).le)
  rcases hx with hx | hx
  · left
    simp only [map_add,map_smul,smul_eq_mul]
    calc
      a*f x+b*f y < a*M+b*M :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha') (mul_le_mul_of_nonneg_left hfy hb)
      _ = M := by rw [← add_mul,hab,one_mul]
  rcases hy with hy | hy
  · left
    simp only [map_add,map_smul,smul_eq_mul]
    calc
      a*f x+b*f y < a*M+b*M :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hfx ha) (mul_lt_mul_of_pos_left hy hb')
      _ = M := by rw [← add_mul,hab,one_mul]
  · exact Or.inr (hT hx hy ha hb hab)

theorem supporting_section_eq_convexHull (f : E →L[ℝ] ℝ) {S : Set E} {M : ℝ}
    (hS : ∀ x ∈ S, f x ≤ M) :
    {x ∈ convexHull ℝ S | f x = M} = convexHull ℝ {x ∈ S | f x = M} := by
  have hlevel : ∀ x ∈ convexHull ℝ {x ∈ S | f x = M}, f x = M :=
    linear_eq_on_convexHull f (fun _ h => h.2)
  have hcover : convexHull ℝ S ⊆
      {x | f x < M ∨ x ∈ convexHull ℝ {x ∈ S | f x = M}} := by
    apply convexHull_min ?_ (convex_strict_sublevel_union f (convex_convexHull ℝ _) hlevel)
    intro x hx
    rcases (hS x hx).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (subset_convexHull ℝ _ ⟨hx,h⟩)
  ext x
  constructor
  · rintro ⟨hx,hfx⟩
    exact (hcover hx).resolve_left (by rw [hfx]; exact lt_irrefl _)
  · intro hx
    exact ⟨convexHull_mono (Set.sep_subset S fun y => f y = M) hx,hlevel x hx⟩

theorem exposed_eq_convexHull_inter {S F : Set E} (hF : IsExposed ℝ (convexHull ℝ S) F) :
    F = convexHull ℝ (S ∩ F) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.inter_empty,convexHull_empty]
  obtain ⟨f,hdef⟩ := hF hne
  obtain ⟨x,hx⟩ := hne
  have hx' := hx
  rw [hdef] at hx'
  have hsection : F = {y ∈ convexHull ℝ S | f y = f x} := by
    rw [hdef]
    ext y
    constructor
    · rintro ⟨hy,hmax⟩
      exact ⟨hy,le_antisymm (hx'.2 y hy) (hmax x hx'.1)⟩
    · rintro ⟨hy,heq⟩
      refine ⟨hy,?_⟩
      intro z hz
      rw [heq]
      exact hx'.2 z hz
  have hactive : {y ∈ S | f y = f x} = S ∩ F := by
    rw [hsection]
    ext y
    constructor
    · rintro ⟨hy,heq⟩
      exact ⟨hy,subset_convexHull ℝ S hy,heq⟩
    · rintro ⟨hy,_,heq⟩
      exact ⟨hy,heq⟩
  calc
    F = {y ∈ convexHull ℝ S | f y = f x} := hsection
    _ = convexHull ℝ {y ∈ S | f y = f x} :=
      supporting_section_eq_convexHull f (fun y hy => hx'.2 y (subset_convexHull ℝ S hy))
    _ = convexHull ℝ (S ∩ F) := congrArg (convexHull ℝ) hactive

theorem finite_exposedFaces_of_finite {S : Set E} (hS : S.Finite) :
    {F : Set E | IsExposed ℝ (convexHull ℝ S) F}.Finite := by
  apply (hS.powerset.image (convexHull ℝ)).subset
  intro F hF
  exact ⟨S ∩ F,Set.inter_subset_left,(exposed_eq_convexHull_inter hF).symm⟩

end LinePackings
