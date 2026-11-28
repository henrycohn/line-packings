module

public import LinePackings.Geometry.ThreeContactQuadrilaterals
public import LinePackings.DimensionThree.Eight.AngleCertificateData
public import LinePackings.Geometry.Contact.ExactSignedContactLift
public import LinePackings.DimensionThree.Eight.Selection
import LinePackings.DimensionThree.Eight.CoherenceBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three actual eight-line signed contact graphs are impossible

The cases are the ORIGINAL angle cases 0, 1 and 5. Their local algebraic
exclusions consume the original packing and its strict stars. The preliminary
coherence bound is supplied internally. No angle, map, Euler, or rigidity
certificate is assumed. The final producer retains the entire original
counterexample selector and excludes these three graphs on the SAME packing.
-/

public section

namespace LinePackings

theorem eight_angle_pattern_0_impossible (P : LinePacking 3 8)
    (hstar : StrictContactStars P.val)
    (hpattern : contactMatrix P.val = eightAngleContactPattern 0) : False := by
  have hpre := eight_coherence_gt_121_div_200 P.val P.property.1
  have hc : 1/2 < coherence P.val := by linarith only [hpre]
  have hc0 : 0 < coherence P.val := by linarith only [hpre]
  have hadj (u v : LiftedVertex 8) :
      (liftedContactGraph P.val).Adj u v ↔
        eightAngleContactPattern 0 u.1 v.1 = some (u.2.xor v.2) := by
    rw [liftedContactGraph_adj_iff_contactMatrix P.val P.property.1 hc0,hpattern]
  apply three_contact_quadrilateral_impossible P hc hstar
    (0,false) (1,false) (4,false) (2,false) (3,false) (3,false)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · decide
  · decide
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · rintro ⟨i,b⟩ hv
    have h := (hadj (0,false) (i,b)).mp hv
    fin_cases i <;> cases b <;> norm_num [eightAngleContactPattern] at h <;> decide
  · rintro ⟨i,b⟩ hv
    have h := (hadj (1,false) (i,b)).mp hv
    fin_cases i <;> cases b <;> norm_num [eightAngleContactPattern] at h <;> decide
  · exact Or.inl ((hadj _ _).mpr (by decide +kernel))
  · exact Or.inl ((hadj _ _).mpr (by decide +kernel))

theorem eight_angle_pattern_1_impossible (P : LinePacking 3 8)
    (hstar : StrictContactStars P.val)
    (hpattern : contactMatrix P.val = eightAngleContactPattern 1) : False := by
  have hpre := eight_coherence_gt_121_div_200 P.val P.property.1
  have hc : 1/2 < coherence P.val := by linarith only [hpre]
  have hc0 : 0 < coherence P.val := by linarith only [hpre]
  have hadj (u v : LiftedVertex 8) :
      (liftedContactGraph P.val).Adj u v ↔
        eightAngleContactPattern 1 u.1 v.1 = some (u.2.xor v.2) := by
    rw [liftedContactGraph_adj_iff_contactMatrix P.val P.property.1 hc0,hpattern]
  apply three_contact_quadrilateral_impossible P hc hstar
    (1,false) (4,false) (6,true) (3,false) (0,false) (7,false)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · decide
  · decide
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · rintro ⟨i,b⟩ hv
    have h := (hadj (1,false) (i,b)).mp hv
    fin_cases i <;> cases b <;> norm_num [eightAngleContactPattern] at h <;> decide
  · rintro ⟨i,b⟩ hv
    have h := (hadj (4,false) (i,b)).mp hv
    fin_cases i <;> cases b <;> norm_num [eightAngleContactPattern] at h <;> decide
  · exact Or.inr ((hadj _ _).mpr (by decide +kernel))
  · exact Or.inr ((hadj _ _).mpr (by decide +kernel))

theorem eight_angle_pattern_5_impossible (P : LinePacking 3 8)
    (hstar : StrictContactStars P.val)
    (hpattern : contactMatrix P.val = eightAngleContactPattern 5) : False := by
  have hpre := eight_coherence_gt_121_div_200 P.val P.property.1
  have hc : 1/2 < coherence P.val := by linarith only [hpre]
  have hc0 : 0 < coherence P.val := by linarith only [hpre]
  have hadj (u v : LiftedVertex 8) :
      (liftedContactGraph P.val).Adj u v ↔
        eightAngleContactPattern 5 u.1 v.1 = some (u.2.xor v.2) := by
    rw [liftedContactGraph_adj_iff_contactMatrix P.val P.property.1 hc0,hpattern]
  apply three_contact_quadrilateral_impossible P hc hstar
    (0,false) (2,false) (6,false) (3,false) (1,false) (4,true)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · decide
  · decide
  · exact (hadj _ _).mpr (by decide +kernel)
  · exact (hadj _ _).mpr (by decide +kernel)
  · rintro ⟨i,b⟩ hv
    have h := (hadj (0,false) (i,b)).mp hv
    fin_cases i <;> cases b <;> norm_num [eightAngleContactPattern] at h <;> decide
  · rintro ⟨i,b⟩ hv
    have h := (hadj (2,false) (i,b)).mp hv
    fin_cases i <;> cases b <;> norm_num [eightAngleContactPattern] at h <;> decide
  · exact Or.inr ((hadj _ _).mpr (by decide +kernel))
  · exact Or.inr ((hadj _ _).mpr (by decide +kernel))

/-- All three original case graphs are excluded, without a supplied coherence bound. -/
theorem eight_angle_three_contact_patterns_impossible (which : Fin 3) (P : LinePacking 3 8)
    (hstar : StrictContactStars P.val)
    (hpattern : contactMatrix P.val =
      eightAngleContactPattern ((![0,1,5] : Fin 3 → Fin 9) which)) : False := by
  fin_cases which
  · exact eight_angle_pattern_0_impossible P hstar hpattern
  · exact eight_angle_pattern_1_impossible P hstar hpattern
  · exact eight_angle_pattern_5_impossible P hstar hpattern

theorem exists_cyclic_eight_counterexample_excluding_three_patterns {c : ℝ} (hc : IsRoot8 c)
    (hne : ({X : Configuration 3 8 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ c} \
      {X | GramMatches X (gram8 c)}).Nonempty) :
    ∃ X : Configuration 3 8, ∃ hX : IsLinePacking X,
      coherence X ≤ c ∧ ¬ GramMatches X (gram8 c) ∧
      IsLocalMinOn coherence {Y : Configuration 3 8 | ∀ i, ‖Y i‖ = 1} X ∧
      StrictContactStars X ∧
      ((liftedContactGraph X).induce (liftedContactGraph X).support).Connected ∧
      ((projectiveContactGraph X).induce (projectiveContactGraph X).support).Connected ∧
      (∀ Y : Configuration 3 8, (∀ i, ‖Y i‖ = 1) → ¬ GramMatches Y (gram8 c) →
        coherence Y ≤ coherence X → ¬ (contactsAt Y (coherence X) ⊂ contactsAt X (coherence X))) ∧
      ∃ u : LiftedVertex 8, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
        (∀ v : LiftedVertex 8, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
          p.length ≤ q.length) ∧
        4 ≤ p.length ∧ p.length ≤ 8 ∧
        (projectedAntipodalWalk hX.1 p).IsCycle ∧ (antipodalDoubleWalk p).IsCycle ∧
        (∀ which : Fin 3, contactMatrix X ≠
          eightAngleContactPattern ((![0,1,5] : Fin 3 → Fin 9) which)) := by
  obtain ⟨X,hX,hcap,hout,hmin,hstar,hlift,hproj,hcontact,u,p,hshort,hlo,hhi,hpc,hdc⟩ :=
    exists_cyclic_eight_counterexample hc hne
  refine ⟨X,hX,hcap,hout,hmin,hstar,hlift,hproj,hcontact,u,p,hshort,hlo,hhi,hpc,hdc,?_⟩
  intro which hpattern
  exact eight_angle_three_contact_patterns_impossible which ⟨X,hX⟩ hstar hpattern

end LinePackings
