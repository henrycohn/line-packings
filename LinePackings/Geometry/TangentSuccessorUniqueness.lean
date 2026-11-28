module

public import LinePackings.Geometry.Spherical.SphereTangentDeterminant
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Uniqueness of a positive empty tangent gap

Two positive candidates after the same ray either agree or one lies in the
other's open sector. Unit lengths remove the final positive scale ambiguity.
-/

public section

namespace LinePackings

theorem tangent_eq_of_positive_empty_gaps (p : UnitSphere (Space 3))
    {a b c : sphereTangentPlane p} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : 0 < tripleDet p.val a.val b.val) (hac : 0 < tripleDet p.val a.val c.val)
    (hbc : b ∉ positivePairSector a c) (hcb : c ∉ positivePairSector a b) : c = b := by
  obtain ⟨s,t,hcoords⟩ := exists_tangent_pair_coordinates p
    (tangent_linearIndependent_of_tripleDet_ne_zero p (ne_of_gt hab)) c
  have hcval : c.val = s • a.val+t • b.val := congrArg Subtype.val hcoords
  have hdet : tripleDet p.val a.val c.val = t * tripleDet p.val a.val b.val := by
    rw [hcval,tripleDet_add_right,tripleDet_smul_right,tripleDet_smul_right,
      tripleDet_self_right,mul_zero,zero_add]
  have ht : 0 < t := (mul_pos_iff_of_pos_right hab).mp (hdet ▸ hac)
  have hsle : s ≤ 0 := le_of_not_gt (fun hs => hcb ⟨s,t,hs,ht,hcoords.symm⟩)
  have hsge : 0 ≤ s := by
    by_contra hn
    have hs : 0 < -s := neg_pos.mpr (lt_of_not_ge hn)
    apply hbc
    refine ⟨-s*t⁻¹,t⁻¹,mul_pos hs (inv_pos.mpr ht),inv_pos.mpr ht,?_⟩
    calc
      (-s*t⁻¹) • a+t⁻¹ • c = (-s*t⁻¹+t⁻¹*s) • a+(t⁻¹*t) • b := by
        rw [hcoords]
        module
      _ = b := by
        rw [show -s*t⁻¹+t⁻¹*s = 0 by ring,inv_mul_cancel₀ (ne_of_gt ht),
          zero_smul,one_smul,zero_add]
  have hs : s = 0 := le_antisymm hsle hsge
  rw [hs,zero_smul,zero_add] at hcoords
  have htone : t = 1 := by
    rw [hcoords,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hb,mul_one] at hc
    exact hc
  rwa [htone,one_smul] at hcoords

end LinePackings
