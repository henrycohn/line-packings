module

public import LinePackings.Geometry.Topology.ArcIntervalReversal
public import LinePackings.Geometry.Topology.CyclicIntervalTranslations
import Mathlib.Tactic.NormNum

/-! # A proper polygonal arc cannot create a two-edge child

If both the old boundary interval and the new arc had one straight piece,
their whole images would be the same segment. An interior arc point would
then lie on the old curve, contradicting properness. Child size bounds are
proved here, rather than added as inputs to the arc-cut construction.
-/

public section

namespace LinePackings

theorem range_single_piece_arc (A : unitInterval → ℂ)
    (hseg : ∀ i : Fin 1, Set.range (fun t : unitInterval => A (arcIntervalPoint (by decide : 0 < 1) i t)) =
      segment ℝ (A (arcIntervalPoint (by decide : 0 < 1) i 0))
        (A (arcIntervalPoint (by decide : 0 < 1) i 1))) :
    Set.range A = segment ℝ (A 0) (A 1) := by
  simpa only [arcIntervalPoint_single_piece] using hseg 0

theorem not_single_piece_arc_on_original_edge {n : ℕ}
    (c : AddCircle (n : ℝ) → ℂ) (j : Fin n)
    (hseg : Set.range (fun t : unitInterval => c (cyclicIntervalPoint j t)) =
      segment ℝ (c (cyclicIntervalPoint j 0)) (c (cyclicIntervalPoint (finRotate n j) 0)))
    (A : unitInterval → ℂ) (hA0 : A 0 = c (cyclicIntervalPoint j 0))
    (hA1 : A 1 = c (cyclicIntervalPoint (finRotate n j) 0))
    (hAseg : ∀ i : Fin 1, Set.range (fun t : unitInterval => A (arcIntervalPoint (by decide : 0 < 1) i t)) =
      segment ℝ (A (arcIntervalPoint (by decide : 0 < 1) i 0))
        (A (arcIntervalPoint (by decide : 0 < 1) i 1)))
    (havoid : ∀ t, t ≠ 0 → t ≠ 1 → A t ∉ Set.range c) : False := by
  have hrange := range_single_piece_arc A hAseg
  rw [hA0,hA1,← hseg] at hrange
  have hsub : Set.range A ⊆ Set.range c := by
    rw [hrange]
    rintro z ⟨t,rfl⟩
    exact Set.mem_range_self (cyclicIntervalPoint j t)
  let t : unitInterval := ⟨1/2,by norm_num⟩
  have ht0 : t ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [t] at hv
  have ht1 : t ≠ 1 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [t] at hv
  exact havoid t ht0 ht1 (hsub (Set.mem_range_self t))

theorem three_le_prefix_arc_length {n m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (c : AddCircle (n : ℝ) → ℂ) (j : Fin n)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (A : unitInterval → ℂ) (hA0 : A 0 = c (cyclicIntervalPoint j 0))
    (hA1 : A 1 = c (((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))
    (hAseg : ∀ i : Fin l, Set.range (fun t : unitInterval => A (arcIntervalPoint hl i t)) =
      segment ℝ (A (arcIntervalPoint hl i 0)) (A (arcIntervalPoint hl i 1)))
    (havoid : ∀ t, t ≠ 0 → t ≠ 1 → A t ∉ Set.range c) : 3 ≤ m+l := by
  by_contra hsize
  have hm1 : m = 1 := by omega
  have hl1 : l = 1 := by omega
  subst m l
  have hclock : ((1 : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0 =
      cyclicIntervalPoint (finRotate n j) 0 := by
    calc
      _ = cyclicIntervalPoint j 1 := by
        rw [cyclicIntervalPoint_zero,← AddCircle.coe_add]
        change ((1+(j.val : ℝ) : ℝ) : AddCircle (n : ℝ)) =
          (((j.val : ℝ)+1 : ℝ) : AddCircle (n : ℝ))
        rw [add_comm]
      _ = _ := cyclicIntervalPoint_seam j
  have hA1' : A 1 = c (cyclicIntervalPoint (finRotate n j) 0) := by
    simpa only [Nat.cast_one,hclock] using hA1
  exact not_single_piece_arc_on_original_edge c j (hseg j) A hA0 hA1' hAseg havoid

end LinePackings
