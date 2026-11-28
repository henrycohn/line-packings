module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact endpoint coincidences in a closed period interval

The only extra equality modulo a positive period within its closed interval
is the equality of its two ends. Integer-indexed unit intervals intersect
only in their common end when the indices differ.
-/

public section

namespace LinePackings

theorem addCircle_eq_iff_of_mem_Icc {p x y : ℝ} (hp : 0 < p)
    (hx : x ∈ Set.Icc 0 p) (hy : y ∈ Set.Icc 0 p) :
    (x : AddCircle p) = (y : AddCircle p) ↔
      x = y ∨ (x = p ∧ y = 0) ∨ (x = 0 ∧ y = p) := by
  let : Fact (0 < p) := ⟨hp⟩
  constructor
  · intro h
    by_cases hxp : x = p
    · by_cases hyp : y = p
      · exact Or.inl (hxp.trans hyp.symm)
      · have hy' : y ∈ Set.Ico 0 p := ⟨hy.1,lt_of_le_of_ne hy.2 hyp⟩
        have hy0 : y = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico hy').mp (by
          rw [hxp,AddCircle.coe_period] at h
          exact h.symm)
        exact Or.inr (Or.inl ⟨hxp,hy0⟩)
    · by_cases hyp : y = p
      · have hx' : x ∈ Set.Ico 0 p := ⟨hx.1,lt_of_le_of_ne hx.2 hxp⟩
        have hx0 : x = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico hx').mp (by
          rw [hyp,AddCircle.coe_period] at h
          exact h)
        exact Or.inr (Or.inr ⟨hx0,hyp⟩)
      · apply Or.inl
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := p) (a := 0)
          ⟨hx.1,by simpa only [zero_add] using lt_of_le_of_ne hx.2 hxp⟩
          ⟨hy.1,by simpa only [zero_add] using lt_of_le_of_ne hy.2 hyp⟩).mp h
  · rintro (h | ⟨hxp,hy0⟩ | ⟨hx0,hyp⟩)
    · rw [h]
    · rw [hxp,hy0]
      exact AddCircle.coe_period p
    · rw [hx0,hyp]
      exact (AddCircle.coe_period p).symm

theorem nat_add_unitInterval_eq_iff (i j : ℕ) (s t : unitInterval) :
    (i : ℝ) + (s : ℝ) = (j : ℝ) + (t : ℝ) ↔
      (i = j ∧ s = t) ∨ (i+1 = j ∧ s = 1 ∧ t = 0) ∨ (j+1 = i ∧ s = 0 ∧ t = 1) := by
  constructor
  · intro h
    by_cases hij : i = j
    · subst j
      exact Or.inl ⟨rfl,Subtype.ext (add_left_cancel h)⟩
    · rcases lt_or_gt_of_ne hij with hij | hji
      · have hbound : j ≤ i+1 := by
          have hr : (j : ℝ) ≤ (i : ℝ)+1 := by linarith only [h,s.property.2,t.property.1]
          exact_mod_cast hr
        have hj : j = i+1 := by omega
        subst j
        rw [Nat.cast_add,Nat.cast_one] at h
        have hs : s = 1 := Subtype.ext (by change (s : ℝ) = 1; linarith only [h,s.property.2,t.property.1])
        have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith only [h,s.property.2,t.property.1])
        exact Or.inr (Or.inl ⟨rfl,hs,ht⟩)
      · have hbound : i ≤ j+1 := by
          have hr : (i : ℝ) ≤ (j : ℝ)+1 := by linarith only [h,t.property.2,s.property.1]
          exact_mod_cast hr
        have hi : i = j+1 := by omega
        subst i
        rw [Nat.cast_add,Nat.cast_one] at h
        have hs : s = 0 := Subtype.ext (by change (s : ℝ) = 0; linarith only [h,t.property.2,s.property.1])
        have ht : t = 1 := Subtype.ext (by change (t : ℝ) = 1; linarith only [h,t.property.2,s.property.1])
        exact Or.inr (Or.inr ⟨rfl,hs,ht⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · rfl
    · change (i : ℝ)+1 = ((i+1 : ℕ) : ℝ)+0
      rw [Nat.cast_add,Nat.cast_one,add_zero]
    · change ((j+1 : ℕ) : ℝ)+0 = (j : ℝ)+1
      rw [Nat.cast_add,Nat.cast_one,add_zero]

end LinePackings
