module

public import LinePackings.Geometry.ThreeContactQuadrilateralPatch
public import LinePackings.DimensionThree.Eight.AngleCertificateData
public import LinePackings.Geometry.Contact.ExactSignedContactLift
import LinePackings.DimensionThree.Eight.CoherenceBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Actual geometric exclusions of original eight-line angle cases six and seven

The literal signed contact patterns supply an eight-vertex quadrilateral
patch and both complete three-contact stars. The universal preliminary
coherence bound is derived internally on the same original packing.
-/

public section

namespace LinePackings

theorem eight_angle_pattern_6_impossible (P : LinePacking 3 8)
    (hstar : StrictContactStars P.val)
    (hpattern : contactMatrix P.val = eightAngleContactPattern 6) : False := by
  have hpre := eight_coherence_gt_121_div_200 P.val P.property.1
  have hc : 1/2 < coherence P.val := by linarith only [hpre]
  have hc0 : 0 < coherence P.val := by linarith only [hpre]
  have hadj (u v : LiftedVertex 8) :
      (liftedContactGraph P.val).Adj u v ↔
        eightAngleContactPattern 6 u.1 v.1 = some (u.2.xor v.2) := by
    rw [liftedContactGraph_adj_iff_contactMatrix P.val P.property.1 hc0,hpattern]
  apply four_quadrilateral_three_contact_impossible P hc hstar
    (3,false) (6,false) (0,false) (4,false) (2,false) (7,false) (1,false) (5,true)
  · decide +kernel
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · rintro ⟨i,b⟩ hv
    have h := (hadj (3,false) (i,b)).mp hv
    fin_cases i <;> cases b <;> norm_num [eightAngleContactPattern] at h <;> decide
  · rintro ⟨i,b⟩ hv
    have h := (hadj (6,false) (i,b)).mp hv
    fin_cases i <;> cases b <;> norm_num [eightAngleContactPattern] at h <;> decide

theorem eight_angle_pattern_7_impossible (P : LinePacking 3 8)
    (hstar : StrictContactStars P.val)
    (hpattern : contactMatrix P.val = eightAngleContactPattern 7) : False := by
  have hpre := eight_coherence_gt_121_div_200 P.val P.property.1
  have hc : 1/2 < coherence P.val := by linarith only [hpre]
  have hc0 : 0 < coherence P.val := by linarith only [hpre]
  have hadj (u v : LiftedVertex 8) :
      (liftedContactGraph P.val).Adj u v ↔
        eightAngleContactPattern 7 u.1 v.1 = some (u.2.xor v.2) := by
    rw [liftedContactGraph_adj_iff_contactMatrix P.val P.property.1 hc0,hpattern]
  apply four_quadrilateral_three_contact_impossible P hc hstar
    (6,false) (7,true) (2,false) (3,false) (4,true) (5,true) (0,false) (1,true)
  · decide +kernel
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · rintro ⟨i,b⟩ hv
    have h := (hadj (6,false) (i,b)).mp hv
    fin_cases i <;> cases b <;> norm_num [eightAngleContactPattern] at h <;> decide
  · rintro ⟨i,b⟩ hv
    have h := (hadj (7,true) (i,b)).mp hv
    fin_cases i <;> cases b <;> norm_num [eightAngleContactPattern] at h <;> decide

theorem eight_angle_quad_patch_patterns_impossible (which : Fin 2) (P : LinePacking 3 8)
    (hstar : StrictContactStars P.val)
    (hpattern : contactMatrix P.val =
      eightAngleContactPattern ((![6,7] : Fin 2 → Fin 9) which)) : False := by
  fin_cases which
  · exact eight_angle_pattern_6_impossible P hstar hpattern
  · exact eight_angle_pattern_7_impossible P hstar hpattern

end LinePackings
