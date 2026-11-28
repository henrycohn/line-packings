module

public import LinePackings.Geometry.Topology.CyclicOrderTools
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Between
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Set.Finite.Lemmas

/-! # A genuine extreme corner of a finite simple polygon

A linear form separates all original vertices. Its unique minimum has
noncollinear neighbors: a collinear triple would either contradict strict
minimality or put an original vertex on a nonincident edge.
-/

public section

namespace LinePackings

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem exists_linearMap_injective_comp {ι : Type*} [Finite ι]
    (v : ι → E) (hv : Function.Injective v) :
    ∃ f : E →ₗ[ℝ] ℝ, Function.Injective (f ∘ v) := by
  let J := {p : ι × ι // p.1 ≠ p.2}
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : J => v p.val.1-v p.val.2)
    (fun p => sub_ne_zero.mpr (hv.ne p.property))
  refine ⟨f,?_⟩
  intro i j hij
  by_contra hne
  apply hf ⟨(i,j),hne⟩
  change f (v i-v j) = 0
  exact (map_sub f (v i) (v j)).trans (sub_eq_zero.mpr hij)

theorem exists_strict_min_linearMap {n : ℕ} (hn : 0 < n)
    (v : Fin n → E) (hv : Function.Injective v) :
    ∃ f : E →ₗ[ℝ] ℝ, ∃ i : Fin n,
      Function.Injective (f ∘ v) ∧ ∀ j, j ≠ i → f (v i) < f (v j) := by
  obtain ⟨f,hf⟩ := exists_linearMap_injective_comp v hv
  obtain ⟨i,_,hmin⟩ := Set.exists_min_image (Set.univ : Set (Fin n))
    (fun j => f (v j)) (Set.toFinite _) ⟨⟨0,hn⟩,Set.mem_univ _⟩
  refine ⟨f,i,hf,?_⟩
  intro j hji
  exact lt_of_le_of_ne (hmin j (Set.mem_univ _)) (fun h => hji (hf h).symm)

theorem exists_extreme_cyclic_corner {n : ℕ} (hn : 3 ≤ n)
    (v : Fin n → E) (hv : Function.Injective v)
    (hvertex : ∀ i j, v j ∈ segment ℝ (v i) (v (finRotate n i)) →
      j = i ∨ j = finRotate n i) :
    ∃ f : E →ₗ[ℝ] ℝ, ∃ i : Fin n,
      Function.Injective (f ∘ v) ∧
      (∀ j, j ≠ i → f (v i) < f (v j)) ∧
      AffineIndependent ℝ ![v ((finRotate n).symm i),v i,v (finRotate n i)] := by
  obtain ⟨f,i,hgeneric,hmin⟩ := exists_strict_min_linearMap (by omega : 0 < n) v hv
  let p := (finRotate n).symm i
  let q := finRotate n i
  have hpi : p ≠ i := by
    intro h
    have heq := congrArg (finRotate n) h
    rw [(finRotate n).apply_symm_apply] at heq
    exact finRotate_ne_self_of_two_le (by omega) i heq.symm
  have hqi : q ≠ i := finRotate_ne_self_of_two_le (by omega) i
  have hpq : p ≠ q := by
    intro h
    have heq := congrArg (finRotate n) h
    rw [(finRotate n).apply_symm_apply] at heq
    exact finRotate_twice_ne_self_of_three_le hn i heq.symm
  refine ⟨f,i,hgeneric,hmin,?_⟩
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · have hbad := (convex_Ioi (f (v i))).mem_of_wbtw (h.map f.toAffineMap)
      (hmin p hpi) (hmin q hqi)
    exact lt_irrefl (f (v i)) hbad
  · have hmem : v q ∈ segment ℝ (v p) (v (finRotate n p)) := by
      rw [(finRotate n).apply_symm_apply,segment_symm]
      exact h.mem_segment
    have hmark := hvertex p q hmem
    rw [(finRotate n).apply_symm_apply] at hmark
    exact hmark.elim hpq.symm hqi
  · have hmark := hvertex i p (segment_symm ℝ (v i) (v q) ▸ h.mem_segment)
    exact hmark.elim hpi hpq

end LinePackings
