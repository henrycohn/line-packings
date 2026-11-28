module

public import LinePackings.Geometry.Topology.CyclicPrefixArcs
import Mathlib.Tactic.NormNum

/-! # An actual parent-boundary point on a child away from the whole arc

The midpoint of the complete old interval works even when it has only one
edge. Its two distinct endpoint clocks exclude it from the exact arc/curve
intersection. No extra marked vertex is inserted into either boundary.
-/

public section

namespace LinePackings

theorem exists_prefix_boundary_point_off_arc {n m l : ℕ} (hm : 0 < m) (hmn : m < n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c) (j : Fin n)
    (A : unitInterval → ℂ)
    (hinter : Set.range A ∩ Set.range c =
      {c (cyclicIntervalPoint j 0),c (((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)})
    (F : AddCircle ((m+l : ℕ) : ℝ) → ℂ)
    (hleft : ∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+l : ℕ) : ℝ)) =
      c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) :
    ∃ x ∈ Set.range F ∩ Set.range c, x ∉ Set.range A := by
  let t : unitInterval := ⟨1/2,by norm_num⟩
  let x := cyclicPrefixArc c m j t
  have ht0 : t ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [t] at hv
  have ht1 : t ≠ 1 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [t] at hv
  have hbound : (m : ℝ)*(t : ℝ) ∈ Set.Icc 0 (m : ℝ) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) t.property.1,?_⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hxF : x ∈ Set.range F := ⟨(((m : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)),hleft _ hbound⟩
  have hxc : x ∈ Set.range c := ⟨((((m : ℝ)*(t : ℝ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0),rfl⟩
  have hi := (isClosedEmbedding_cyclicPrefixArc hm hmn c hc j).injective
  refine ⟨x,⟨hxF,hxc⟩,?_⟩
  intro hxA
  have h := hinter ▸ (show x ∈ Set.range A ∩ Set.range c from ⟨hxA,hxc⟩)
  rcases Set.mem_insert_iff.mp h with h0 | h1
  · exact ht0 (hi (h0.trans (cyclicPrefixArc_zero c m j).symm))
  · exact ht1 (hi ((Set.mem_singleton_iff.mp h1).trans (cyclicPrefixArc_one c m j).symm))

end LinePackings
