module

public import LinePackings.Geometry.Topology.CyclicPolygons
public import LinePackings.Geometry.Topology.CyclicCutIndices
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! # Exact original marks on the two polygon boundaries

Forward cyclic translation keeps every old integer mark. The two new vertex
sets cover the whole original vertex set and share only the cut endpoints.
The closed chord meets the old curve exactly in those endpoints.
-/

public section

namespace LinePackings

theorem cyclicPolygon_vertex_range_subset {E : Type*} {n : ℕ} (c : AddCircle (n : ℝ) → E) :
    Set.range (cyclicPolygon c) ⊆ Set.range c := by
  rintro z ⟨i,hi⟩
  exact ⟨cyclicIntervalPoint i 0,hi⟩

theorem split_circle_vertex_union {n m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hsum : m+q = n) (c : AddCircle (n : ℝ) → ℂ) (j k : Fin n)
    (hk : cyclicIntervalPoint k 0 = (((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))
    (F : AddCircle ((m+1 : ℕ) : ℝ) → ℂ) (G : AddCircle ((q+1 : ℕ) : ℝ) → ℂ)
    (hF : ∀ i : Fin (m+1), F (cyclicIntervalPoint i 0) =
      c ((((i.val : ℕ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))
    (hG : ∀ i : Fin (q+1), G (cyclicIntervalPoint i 0) =
      c ((((i.val : ℕ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint k 0)) :
    Set.range (cyclicPolygon F) ∪ Set.range (cyclicPolygon G) = Set.range (cyclicPolygon c) := by
  have hmn : m < n := by omega
  have hqn : q < n := by omega
  have hcoord (s r : Fin n) :
      (((r.val : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint s 0) =
        cyclicIntervalPoint (finCycle s r) 0 := by
    simpa only [cyclicIntervalPoint_zero] using (cyclicIntervalPoint_finCycle s r 0).symm
  ext z
  constructor
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · let r : Fin n := ⟨i.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hmn⟩
      refine ⟨finCycle j r,?_⟩
      change c (cyclicIntervalPoint (finCycle j r) 0) = z
      exact (congrArg c (hcoord j r)).symm.trans ((hF i).symm.trans hi)
    · let r : Fin n := ⟨i.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hqn⟩
      refine ⟨finCycle k r,?_⟩
      change c (cyclicIntervalPoint (finCycle k r) 0) = z
      exact (congrArg c (hcoord k r)).symm.trans ((hG i).symm.trans hi)
  · rintro ⟨l,hl⟩
    let r := (finCycle j).symm l
    have hpoint : (((r.val : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) =
        cyclicIntervalPoint l 0 := by
      exact (hcoord j r).trans (congrArg (fun s : Fin n => cyclicIntervalPoint s 0)
        ((finCycle j).apply_symm_apply l))
    by_cases hrm : r.val ≤ m
    · let i : Fin (m+1) := ⟨r.val,by omega⟩
      exact Or.inl ⟨i,(hF i).trans ((congrArg c hpoint).trans hl)⟩
    · let i : Fin (q+1) := ⟨r.val-m,by omega⟩
      have hs : (((r.val-m : ℕ) : ℝ)+(m : ℝ)) = (r.val : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (lt_of_not_ge hrm).le
      have hpoint' : ((((r.val-m : ℕ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint k 0) =
          cyclicIntervalPoint l 0 := by
        rw [hk,← add_assoc,← AddCircle.coe_add,hs]
        exact hpoint
      exact Or.inr ⟨i,(hG i).trans ((congrArg c hpoint').trans hl)⟩

theorem segment_inter_eq_pair_of_open_disjoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) {u v : E} (hu : u ∈ S) (hv : v ∈ S)
    (havoid : Disjoint (openSegment ℝ u v) S) : segment ℝ u v ∩ S = {u,v} := by
  apply Set.Subset.antisymm
  · rintro z ⟨hzSeg,hzS⟩
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    by_cases hzu : z = u
    · exact Or.inl hzu
    by_cases hzv : z = v
    · exact Or.inr hzv
    exact False.elim (Set.disjoint_left.mp havoid
      (mem_openSegment_of_ne_left_right (Ne.symm hzu) (Ne.symm hzv) hzSeg) hzS)
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · rw [h]
      exact ⟨left_mem_segment ℝ _ _,hu⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨right_mem_segment ℝ _ _,hv⟩

theorem split_circle_vertex_inter {n r s : ℕ}
    (c : AddCircle (n : ℝ) → ℂ) (F : AddCircle (r : ℝ) → ℂ) (G : AddCircle (s : ℝ) → ℂ)
    {u v : ℂ}
    (hvertexUnion : Set.range (cyclicPolygon F) ∪ Set.range (cyclicPolygon G) = Set.range (cyclicPolygon c))
    (hinter : Set.range F ∩ Set.range G = segment ℝ u v)
    (havoid : Disjoint (openSegment ℝ u v) (Set.range c))
    (hFends : {u,v} ⊆ Set.range (cyclicPolygon F)) (hGends : {u,v} ⊆ Set.range (cyclicPolygon G)) :
    Set.range (cyclicPolygon F) ∩ Set.range (cyclicPolygon G) = {u,v} := by
  apply Set.Subset.antisymm
  · intro z hz
    have hzCurve : z ∈ Set.range c := cyclicPolygon_vertex_range_subset c
      (hvertexUnion ▸ Or.inl hz.1)
    have hzSeg : z ∈ segment ℝ u v := hinter ▸
      ⟨cyclicPolygon_vertex_range_subset F hz.1,cyclicPolygon_vertex_range_subset G hz.2⟩
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    by_cases hzu : z = u
    · exact Or.inl hzu
    by_cases hzv : z = v
    · exact Or.inr hzv
    exact False.elim (Set.disjoint_left.mp havoid
      (mem_openSegment_of_ne_left_right (Ne.symm hzu) (Ne.symm hzv) hzSeg) hzCurve)
  · intro z hz
    exact ⟨hFends hz,hGends hz⟩

end LinePackings
