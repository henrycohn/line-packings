module

public import LinePackings.Geometry.Topology.CyclicIntervalParameters
public import Mathlib.Geometry.Polygon.Basic

/-! # The literal finite polygon of a marked straight circle

The vertices retain their original integer marks. Whole interval images
recover the entire polygon boundary, exact vertex incidences, and disjoint
open edge interiors, including the closing edge.
-/

public section

namespace LinePackings

/-- The polygon whose vertices are the original zero endpoints of the marked intervals. -/
@[expose] noncomputable def cyclicPolygon {E : Type*} {n : ℕ}
    (c : AddCircle (n : ℝ) → E) : Polygon E n :=
  ⟨fun i => c (cyclicIntervalPoint i 0)⟩

theorem cyclicPolygon_injective {E : Type*} {n : ℕ} (c : AddCircle (n : ℝ) → E)
    (hc : Function.Injective c) : Function.Injective (cyclicPolygon c) := by
  intro i j hij
  have h := (cyclicIntervalPoint_eq_iff i j 0 0).mp (hc hij)
  rcases h with ⟨hij,_⟩ | ⟨h,_,_⟩ | ⟨_,h,_⟩
  · exact hij
  · exact False.elim (zero_ne_one h)
  · exact False.elim (zero_ne_one h)

theorem cyclicPolygon_nondegenerate_edges {E : Type*} {n : ℕ} (hn : 2 ≤ n)
    (c : AddCircle (n : ℝ) → E) (hc : Function.Injective c) :
    (cyclicPolygon c).HasNondegenerateEdges := by
  intro i h
  exact finRotate_ne_self_of_two_le hn i ((cyclicPolygon_injective c hc) h).symm

section Vector

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

theorem cyclicPolygon_edgeSet (c : AddCircle (n : ℝ) → E) (i : Fin n) :
    (cyclicPolygon c).edgeSet ℝ i =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0)) :=
  affineSegment_eq_segment ℝ _ _

theorem cyclicPolygon_boundary {n : ℕ} (hn : 0 < n)
    (c : AddCircle (n : ℝ) → E)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0))) :
    (cyclicPolygon c).boundary ℝ = Set.range c := by
  ext x
  simp only [Polygon.boundary,Set.mem_iUnion,cyclicPolygon_edgeSet]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨t,rfl⟩ := (hseg i).symm ▸ hi
    exact ⟨cyclicIntervalPoint i t,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨⟨i,t⟩,rfl⟩ := cyclicIntervalPoint_surjective hn z
    exact ⟨i,hseg i ▸ Set.mem_range_self t⟩

theorem cyclicPolygon_vertex_mem_edge_iff (c : AddCircle (n : ℝ) → E)
    (hc : Function.Injective c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0))) (i j : Fin n) :
    cyclicPolygon c j ∈ (cyclicPolygon c).edgeSet ℝ i ↔ j = i ∨ j = finRotate n i := by
  rw [cyclicPolygon_edgeSet,← hseg]
  constructor
  · rintro ⟨t,ht⟩
    have h := (cyclicIntervalPoint_eq_iff i j t 0).mp (hc ht)
    rcases h with ⟨hij,_⟩ | ⟨_,_,hij⟩ | ⟨_,h,_⟩
    · exact Or.inl hij.symm
    · exact Or.inr hij.symm
    · exact False.elim (zero_ne_one h)
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,congrArg c (cyclicIntervalPoint_seam i)⟩

theorem cyclicPolygon_edge_inter_subset (c : AddCircle (n : ℝ) → E)
    (hc : Function.Injective c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0))) (i j : Fin n) (hij : i ≠ j) :
    (cyclicPolygon c).edgeSet ℝ i ∩ (cyclicPolygon c).edgeSet ℝ j ⊆
      {cyclicPolygon c i,cyclicPolygon c (finRotate n i)} := by
  intro x hx
  obtain ⟨s,hs⟩ := (hseg i).symm ▸ (cyclicPolygon_edgeSet c i ▸ hx.1)
  obtain ⟨t,ht⟩ := (hseg j).symm ▸ (cyclicPolygon_edgeSet c j ▸ hx.2)
  have heq := (cyclicIntervalPoint_eq_iff i j s t).mp (hc (hs.trans ht.symm))
  rcases heq with ⟨h,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
  · exact False.elim (hij h)
  · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
      (hs.symm.trans (congrArg c (cyclicIntervalPoint_seam i))))
  · exact Set.mem_insert_iff.mpr (Or.inl hs.symm)

theorem cyclicPolygon_openEdge_disjoint_edge (hn : 2 ≤ n)
    (c : AddCircle (n : ℝ) → E) (hc : Function.Injective c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0))) (i j : Fin n) (hij : i ≠ j) :
    Disjoint (openSegment ℝ (cyclicPolygon c i) (cyclicPolygon c (finRotate n i)))
      ((cyclicPolygon c).edgeSet ℝ j) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hiedge : x ∈ (cyclicPolygon c).edgeSet ℝ i := by
    rw [cyclicPolygon_edgeSet]
    exact openSegment_subset_segment ℝ _ _ hxi
  have hends := cyclicPolygon_edge_inter_subset c hc hseg i j hij ⟨hiedge,hxj⟩
  have hne := cyclicPolygon_nondegenerate_edges hn c hc i
  rcases Set.mem_insert_iff.mp hends with h | h
  · rw [h] at hxi
    exact hne (left_mem_openSegment_iff.mp hxi)
  · rw [Set.mem_singleton_iff.mp h] at hxi
    exact hne (right_mem_openSegment_iff.mp hxi)

end Vector
end LinePackings
