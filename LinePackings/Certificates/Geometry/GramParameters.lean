module

public import LinePackings.Certificates.Cases.Order9.Parameters
public import LinePackings.Certificates.Cases.Order10.Parameters
public import LinePackings.Certificates.Cases.Order11.Parameters
public import LinePackings.Certificates.Cases.Order12.Parameters
public import LinePackings.Constructions
import LinePackings.DimensionThree.Nine.CoherenceBound
import LinePackings.DimensionThree.Ten.CoherenceBound
import LinePackings.DimensionThree.Eleven.CoherenceBound
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The certificate ranges contain the true competitive coherences -/

@[expose] public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

def inGramRange (P : GPar) (c : ℝ) : Prop :=
  P.loN ≤ P.loD*c ∧ P.hiD*c ≤ P.hiN

theorem inGramRange_nine {X : Configuration 3 9} (hu : ∀ i, ‖X i‖ = 1)
    {r : ℝ} (hr : IsRoot9 r) (h : coherence X ≤ r) : inGramRange gpar9 (coherence X) := by
  change (63:ℝ) ≤ 100 * coherence X ∧ 1000000 * coherence X ≤ 669363
  constructor <;> linarith only [nine_coherence_gt_63_div_100 X hu, h, hr.2.1]

theorem inGramRange_ten {X : Configuration 3 10} (hu : ∀ i, ‖X i‖ = 1)
    (h : coherence X ≤ coherence10) : inGramRange gpar10 (coherence X) := by
  have bound : Real.sqrt 33 < (1436141:ℝ)/250000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  change coherence X ≤ (Real.sqrt 33-3)/4 at h
  change (13:ℝ) ≤ 20 * coherence X ∧ 1000000 * coherence X ≤ 686141
  constructor <;> linarith only [ten_coherence_gt_13_div_20 X hu, h, bound]

theorem inGramRange_eleven {X : Configuration 3 11} (hu : ∀ i, ‖X i‖ = 1)
    {r : ℝ} (hr : IsRoot11 r) (h : coherence X ≤ r) : inGramRange gpar11 (coherence X) := by
  change (69:ℝ) ≤ 100 * coherence X ∧ 200000 * coherence X ≤ 142887
  constructor <;> linarith only [eleven_coherence_gt_69_div_100 X hu, h, hr.2.1]

theorem inGramRange_eleven_four {X : Configuration 3 11} (hu : ∀ i, ‖X i‖ = 1)
    (h : (coherence X)^2 ≤ 1/2) : inGramRange gpar11c (coherence X) := by
  change (69:ℝ) ≤ 100 * coherence X ∧ 1000000 * coherence X ≤ 707107
  refine ⟨by linarith only [eleven_coherence_gt_69_div_100 X hu], ?_⟩
  have hcap : coherence X ≤ 707107/1000000 := by
    apply (sq_le_sq₀ (coherence_nonneg _) (by norm_num)).mp
    exact h.trans (by norm_num)
  linarith only [hcap]

theorem inGramRange_twelve {X : Configuration 3 12} (hu : ∀ i, ‖X i‖ = 1)
    (h : coherence X ≤ coherence12) : inGramRange gpar12 (coherence X) := by
  have bound : Real.sqrt 2 ≤
      (17*(209563985594473:ℝ) - 7*281474976710656)/(4*281474976710656) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  change coherence X ≤ (7+4*Real.sqrt 2)/17 at h
  change (181:ℝ) ≤ 250 * coherence X ∧ 281474976710656 * coherence X ≤ 209563985594473
  constructor <;> linarith only [twelve_coherence_gt_181_div_250 X hu, h, bound]

end LinePackings.Certificates
