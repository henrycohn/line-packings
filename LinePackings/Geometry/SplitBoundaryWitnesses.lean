module

public import LinePackings.Geometry.Topology.MarkedPolygonSplits
import Mathlib.Tactic.NormNum

/-! # An actual original mark on the first child away from the diagonal

The first old unit endpoint is still the original successor of the cut
index, including a wrap across zero. Proper nonadjacency and the exact
old-curve/chord intersection exclude both cut endpoints.
-/

public section

namespace LinePackings

theorem exists_prefix_boundary_point_off_chord {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Function.Injective c) (j k : Fin n)
    (hnext : finRotate n j ≠ k)
    (F : AddCircle ((m+1 : ℕ) : ℝ) → ℂ)
    (hold : ∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+1 : ℕ) : ℝ)) =
      c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))
    (hinter : segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∩ Set.range c =
      {cyclicPolygon c j,cyclicPolygon c k}) :
    ∃ x ∈ Set.range F ∩ Set.range c, x ∉ segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) := by
  have hclock : ((1 : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0 =
      cyclicIntervalPoint (finRotate n j) 0 := by
    calc
      _ = cyclicIntervalPoint j 1 := by
        rw [cyclicIntervalPoint_zero,← AddCircle.coe_add]
        change ((1+(j.val : ℝ) : ℝ) : AddCircle (n : ℝ)) =
          (((j.val : ℝ)+1 : ℝ) : AddCircle (n : ℝ))
        rw [add_comm]
      _ = _ := cyclicIntervalPoint_seam j
  let x := cyclicPolygon c (finRotate n j)
  have hxF : x ∈ Set.range F := by
    refine ⟨((1 : ℝ) : AddCircle ((m+1 : ℕ) : ℝ)),?_⟩
    have h := hold 1 ⟨zero_le_one,by exact_mod_cast hm⟩
    rw [hclock] at h
    exact h
  have hxc : x ∈ Set.range c := ⟨cyclicIntervalPoint (finRotate n j) 0,rfl⟩
  refine ⟨x,⟨hxF,hxc⟩,?_⟩
  intro hxD
  have hm : x ∈ segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ∩ Set.range c := ⟨hxD,hxc⟩
  rw [hinter] at hm
  rcases Set.mem_insert_iff.mp hm with hj | hk
  · exact finRotate_ne_self_of_two_le hn j ((cyclicPolygon_injective c hc) hj)
  · exact hnext ((cyclicPolygon_injective c hc) (Set.mem_singleton_iff.mp hk))


theorem segment_sdiff_eq_openSegment_of_avoids (a b : ℂ) (B : Set ℂ)
    (ha : a ∈ B) (hb : b ∈ B) (havoid : Disjoint (openSegment ℝ a b) B) :
    segment ℝ a b \ B = openSegment ℝ a b := by
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    apply mem_openSegment_of_ne_left_right _ _ hx
    · intro h; exact hn (h ▸ ha)
    · intro h; exact hn (h ▸ hb)
  · intro hx
    exact ⟨openSegment_subset_segment ℝ a b hx,fun h => Set.disjoint_left.mp havoid hx h⟩

end LinePackings
