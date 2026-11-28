module

public import LinePackings.Geometry.Circles.ClosedCircleIntervals
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! # Every full unit piece of an independently parametrized finite arc

The source of the whole arc is the standard closed unit interval. Its l
closed pieces have literal coordinate (i+t)/l, exact endpoint-only fibers
and complete coverage, with no cyclic identification of the two arc ends.
-/

public section

namespace LinePackings

/-- The whole i-th closed piece of an arc with l positive pieces. -/
@[expose] noncomputable def arcIntervalPoint {l : ℕ} (hl : 0 < l) (i : Fin l)
    (t : unitInterval) : unitInterval :=
  ⟨((i.val : ℝ)+(t : ℝ))/(l : ℝ),by
    have hp : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    have hi : (i.val : ℝ)+1 ≤ (l : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) hp.le,
      (div_le_one hp).mpr (by linarith only [hi,t.property.2])⟩⟩

theorem arcIntervalPoint_val {l : ℕ} (hl : 0 < l) (i : Fin l) (t : unitInterval) :
    (arcIntervalPoint hl i t : ℝ) = ((i.val : ℝ)+(t : ℝ))/(l : ℝ) := rfl

theorem continuous_arcIntervalPoint {l : ℕ} (hl : 0 < l) (i : Fin l) :
    Continuous (arcIntervalPoint hl i) :=
  ((continuous_const.add continuous_subtype_val).div_const (l : ℝ)).subtype_mk _

theorem arcIntervalPoint_eq_iff {l : ℕ} (hl : 0 < l) (i j : Fin l) (s t : unitInterval) :
    arcIntervalPoint hl i s = arcIntervalPoint hl j t ↔
      (i = j ∧ s = t) ∨ (i.val+1 = j.val ∧ s = 1 ∧ t = 0) ∨
        (j.val+1 = i.val ∧ s = 0 ∧ t = 1) := by
  have hp : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
  have heq : arcIntervalPoint hl i s = arcIntervalPoint hl j t ↔
      (i.val : ℝ)+(s : ℝ) = (j.val : ℝ)+(t : ℝ) := by
    constructor
    · intro h
      have hval := congrArg Subtype.val h
      exact (div_left_inj₀ hp).mp hval
    · intro h
      exact Subtype.ext (congrArg (fun x : ℝ => x/(l : ℝ)) h)
  rw [heq,nat_add_unitInterval_eq_iff]
  constructor
  · rintro (⟨hij,hst⟩ | hnext | hprev)
    · exact Or.inl ⟨Fin.ext hij,hst⟩
    · exact Or.inr (Or.inl hnext)
    · exact Or.inr (Or.inr hprev)
  · rintro (⟨hij,hst⟩ | hnext | hprev)
    · exact Or.inl ⟨congrArg Fin.val hij,hst⟩
    · exact Or.inr (Or.inl hnext)
    · exact Or.inr (Or.inr hprev)

theorem arcIntervalPoint_zero {l : ℕ} (hl : 0 < l) (i : Fin l) (hi : i.val = 0) :
    arcIntervalPoint hl i 0 = 0 := by
  apply Subtype.ext
  change ((i.val : ℝ)+0)/(l : ℝ) = 0
  rw [hi,Nat.cast_zero,add_zero,zero_div]

theorem arcIntervalPoint_one {l : ℕ} (hl : 0 < l) (i : Fin l) (hi : i.val+1 = l) :
    arcIntervalPoint hl i 1 = 1 := by
  apply Subtype.ext
  have hir : (i.val : ℝ)+1 = (l : ℝ) := by exact_mod_cast hi
  change ((i.val : ℝ)+1)/(l : ℝ) = 1
  rw [hir,div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl))]

theorem arcIntervalPoint_surjective {l : ℕ} (hl : 0 < l) :
    Function.Surjective (fun p : Σ _ : Fin l, unitInterval => arcIntervalPoint hl p.1 p.2) := by
  intro s
  have hp : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  by_cases hs : s = 1
  · let i : Fin l := ⟨l-1,Nat.sub_lt hl (by decide : 0 < 1)⟩
    refine ⟨⟨i,1⟩,?_⟩
    rw [hs]
    exact arcIntervalPoint_one hl i (Nat.sub_add_cancel hl)
  · let x := (l : ℝ)*(s : ℝ)
    have hx0 : 0 ≤ x := mul_nonneg hp.le s.property.1
    have hslt : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h => hs (Subtype.ext h))
    have hxlt : x < (l : ℝ) := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hslt hp
    let i : Fin l := ⟨⌊x⌋₊,(Nat.floor_lt hx0).mpr hxlt⟩
    let t : unitInterval := ⟨x-(i.val : ℝ),by
      refine ⟨sub_nonneg.mpr (Nat.floor_le hx0),?_⟩
      have h := Nat.lt_floor_add_one x
      change x-(⌊x⌋₊ : ℝ) ≤ 1
      linarith only [h]⟩
    refine ⟨⟨i,t⟩,Subtype.ext ?_⟩
    change ((i.val : ℝ)+(x-(i.val : ℝ)))/(l : ℝ) = (s : ℝ)
    rw [add_sub_cancel]
    change (l : ℝ)*(s : ℝ)/(l : ℝ) = (s : ℝ)
    rw [mul_div_cancel_left₀ _ hp.ne']

end LinePackings
