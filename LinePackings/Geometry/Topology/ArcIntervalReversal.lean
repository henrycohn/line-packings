module

public import LinePackings.Geometry.Topology.ArcIntervalParameters
public import Mathlib.Data.Fin.Rev
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith

/-! # Reversing every full piece of the original finite arc

Reversal sends piece i to the original piece l-1-i and reverses its entire
unit parameter. Internal joins and both end values remain included.
-/

public section

namespace LinePackings

theorem arcIntervalPoint_single_piece (t : unitInterval) :
    arcIntervalPoint (by decide : 0 < 1) (0 : Fin 1) t = t := by
  apply Subtype.ext
  simp only [arcIntervalPoint_val,Fin.val_zero,Nat.cast_zero,Nat.cast_one,zero_add,div_one]

theorem arcIntervalPoint_symm {l : ℕ} (hl : 0 < l) (i : Fin l) (t : unitInterval) :
    unitInterval.symm (arcIntervalPoint hl i t) =
      arcIntervalPoint hl i.rev (unitInterval.symm t) := by
  have hnat : i.rev.val+i.val+1 = l := by rw [Fin.val_rev]; omega
  have hreal : (i.rev.val : ℝ)+(i.val : ℝ)+1 = (l : ℝ) := by exact_mod_cast hnat
  apply Subtype.ext
  rw [unitInterval.coe_symm_eq,arcIntervalPoint_val,arcIntervalPoint_val,unitInterval.coe_symm_eq]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl))).mpr
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl))]
  linarith only [hreal]

theorem arcIntervalPoint_seam {l : ℕ} (hl : 0 < l) (i j : Fin l) (hij : i.val+1 = j.val) :
    arcIntervalPoint hl i 1 = arcIntervalPoint hl j 0 :=
  (arcIntervalPoint_eq_iff hl i j 1 0).mpr (Or.inr (Or.inl ⟨hij,rfl,rfl⟩))

theorem range_reversed_arc_piece {l : ℕ} (hl : 0 < l) (A : unitInterval → ℂ)
    (hseg : ∀ i : Fin l, Set.range (fun t : unitInterval => A (arcIntervalPoint hl i t)) =
      segment ℝ (A (arcIntervalPoint hl i 0)) (A (arcIntervalPoint hl i 1))) (i : Fin l) :
    Set.range (fun t : unitInterval => A (unitInterval.symm (arcIntervalPoint hl i t))) =
      segment ℝ (A (unitInterval.symm (arcIntervalPoint hl i 0)))
        (A (unitInterval.symm (arcIntervalPoint hl i 1))) := by
  have hpoint (t : unitInterval) : A (unitInterval.symm (arcIntervalPoint hl i t)) =
      A (arcIntervalPoint hl i.rev (unitInterval.symm t)) := congrArg A (arcIntervalPoint_symm hl i t)
  have hrange : Set.range (fun t : unitInterval => A (arcIntervalPoint hl i.rev (unitInterval.symm t))) =
      Set.range (fun t : unitInterval => A (arcIntervalPoint hl i.rev t)) :=
    unitInterval.symm_bijective.surjective.range_comp
      (fun t : unitInterval => A (arcIntervalPoint hl i.rev t))
  rw [show (fun t : unitInterval => A (unitInterval.symm (arcIntervalPoint hl i t))) =
    (fun t : unitInterval => A (arcIntervalPoint hl i.rev (unitInterval.symm t))) from funext hpoint,
    hrange,hseg,hpoint 0,hpoint 1,unitInterval.symm_zero,unitInterval.symm_one,segment_symm]

end LinePackings
