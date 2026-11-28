module

public import LinePackings.Geometry.Contact.PackingContacts
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A strict descent test for the complete contact set

The normalized simultaneous motion keeps all representatives unit. Strictly
negative first variations at every contact improve coherence, since all
other pairs have strict slack in a neighborhood of the initial packing.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

private noncomputable def motionScale {d : ℕ} (u : Space d) (t : ℝ) : ℝ :=
  (Real.sqrt (1 + t^2 * ‖u‖^2))⁻¹

private theorem one_le_motionDenominator {d : ℕ} (u : Space d) (t : ℝ) :
    1 ≤ Real.sqrt (1 + t^2 * ‖u‖^2) := by
  conv_lhs => rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

private theorem motionScale_mem_Icc {d : ℕ} (u : Space d) (t : ℝ) :
    motionScale u t ∈ Set.Icc 0 1 :=
  ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), inv_le_one_of_one_le₀ (one_le_motionDenominator u t)⟩

private noncomputable def simultaneousMotion {d N : ℕ} (X U : Configuration d N) (t : ℝ) :
    Configuration d N := fun i => motionScale (U i) t • (X i + t • U i)

private theorem simultaneousMotion_zero {d N : ℕ} (X U : Configuration d N) :
    simultaneousMotion X U 0 = X := by
  funext i
  simp [simultaneousMotion,motionScale]

private theorem continuous_simultaneousMotion {d N : ℕ} (X U : Configuration d N) :
    Continuous (simultaneousMotion X U) := by
  apply continuous_pi
  intro i
  change Continuous (fun t : ℝ => motionScale (U i) t • (X i + t • U i))
  have hd : Continuous (fun t : ℝ => Real.sqrt (1 + t^2 * ‖U i‖^2)) := by fun_prop
  exact (hd.inv₀ (fun t => (zero_lt_one.trans_le (one_le_motionDenominator _ t)).ne')).smul
    (continuous_const.add (continuous_id.smul continuous_const))

private theorem norm_simultaneousMotion {d N : ℕ} {X U : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hperp : ∀ i, inner ℝ (X i) (U i) = 0) (t : ℝ) (i : Fin N) :
    ‖simultaneousMotion X U t i‖ = 1 := by
  have hpos := zero_lt_one.trans_le (one_le_motionDenominator (U i) t)
  have hnorm : ‖X i+t • U i‖ = Real.sqrt (1 + t^2 * ‖U i‖^2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) hpos.le).mp
    rw [Real.sq_sqrt (by positivity),norm_add_sq_real,hunit,norm_smul,real_inner_smul_right,hperp,
      Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [simultaneousMotion,norm_smul,Real.norm_eq_abs,motionScale,abs_inv,abs_of_pos hpos,hnorm,
    inv_mul_cancel₀ hpos.ne']

private theorem eventually_abs_quadratic_lt {a b c : ℝ} (hab : a*b < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → |a+t*b+t^2*c| < |a| := by
  have ha : a ≠ 0 := by intro ha; rw [ha,zero_mul] at hab; exact (lt_irrefl 0) hab
  have hp : Continuous (fun t : ℝ => a*(a+t*b+t^2*c)) := by fun_prop
  have hq : Continuous (fun t : ℝ => a*(b+t*c)) := by fun_prop
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < a*(a+t*b+t^2*c) :=
    continuousAt_const.eventually_lt hp.continuousAt (by simpa using mul_self_pos.mpr ha)
  have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), a*(b+t*c) < 0 :=
    hq.continuousAt.eventually_lt continuousAt_const (by simpa using hab)
  filter_upwards [hpos,hneg] with t htpos htneg ht
  apply (mul_lt_mul_iff_of_pos_left (abs_pos.mpr ha)).mp
  rw [← abs_mul,← abs_mul,abs_of_pos htpos,abs_of_nonneg (mul_self_nonneg a)]
  have h := mul_neg_of_pos_of_neg ht htneg
  linarith only [h]

private theorem abs_inner_simultaneousMotion_le {d N : ℕ} (X U : Configuration d N) (t : ℝ)
    (i j : Fin N) :
    |inner ℝ (simultaneousMotion X U t i) (simultaneousMotion X U t j)| ≤
    |inner ℝ (X i+t • U i) (X j+t • U j)| := by
  obtain ⟨hi0,hi1⟩ := motionScale_mem_Icc (U i) t
  obtain ⟨hj0,hj1⟩ := motionScale_mem_Icc (U j) t
  simp only [simultaneousMotion,real_inner_smul_left,real_inner_smul_right,abs_mul,
    abs_of_nonneg hi0,abs_of_nonneg hj0,← mul_assoc]
  have hprod := (mul_le_mul_of_nonneg_right hj1 hi0).trans (by simpa only [one_mul] using hi1)
  exact mul_le_of_le_one_left (abs_nonneg _) hprod

/-- A first-order descent on all contacts contradicts local minimality among
unit configurations. Some entries of the tangent direction may be zero. -/
theorem not_isLocalMinOn_coherence_of_strict_contact_derivatives {d N : ℕ}
    {X : Configuration d N} (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X)
    (U : Configuration d N) (hperp : ∀ i, inner ℝ (X i) (U i) = 0)
    (hstrict : ∀ i j, i ≠ j → |inner ℝ (X i) (X j)| = coherence X →
      inner ℝ (X i) (X j) * (inner ℝ (U i) (X j) + inner ℝ (X i) (U j)) < 0) :
    ¬ IsLocalMinOn coherence {Y : Configuration d N | ∀ i, ‖Y i‖ = 1} X := by
  intro hmin
  have hcont := continuous_simultaneousMotion X U
  have hpair (p : PackingPair N) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      (pairValues (simultaneousMotion X U t) p : ℝ) < coherence X := by
    let i := p.val.1
    let j := p.val.2
    have hij : i ≠ j := ne_of_lt p.property
    rcases (abs_inner_le_coherence X hij).eq_or_lt with hcontact | hslack
    · have hnum (t : ℝ) : inner ℝ (X i+t • U i) (X j+t • U j) =
          inner ℝ (X i) (X j) + t*(inner ℝ (U i) (X j) + inner ℝ (X i) (U j)) +
            t^2*inner ℝ (U i) (U j) := by
        simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
        ring
      filter_upwards [eventually_abs_quadratic_lt (c := inner ℝ (U i) (U j))
        (hstrict i j hij hcontact)] with t ht htpos
      have hb := abs_inner_simultaneousMotion_le X U t i j
      rw [hnum] at hb
      simpa only [pairValues,coe_nnNorm,Real.norm_eq_abs] using hb.trans_lt ((ht htpos).trans_le hcontact.le)
    · have hf : Continuous (fun t => (pairValues (simultaneousMotion X U t) p : ℝ)) :=
        continuous_subtype_val.comp ((continuous_pairValues p).comp hcont)
      have h0 : (pairValues (simultaneousMotion X U 0) p : ℝ) < coherence X := by
        simpa only [simultaneousMotion_zero,pairValues,coe_nnNorm,Real.norm_eq_abs] using hslack
      exact (hf.continuousAt.eventually_lt continuousAt_const h0).mono (fun _ h _ => h)
  have hsmaller : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → coherence (simultaneousMotion X U t) < coherence X := by
    filter_upwards [Filter.eventually_all.mpr hpair] with t ht htpos
    rw [coherence_eq_sup_pairValues]
    apply NNReal.coe_lt_coe.mpr
    exact (Finset.sup_lt_iff (show (⊥ : NNReal) < ⟨coherence X,coherence_nonneg X⟩ from
      NNReal.coe_lt_coe.mp hc)).mpr (fun p _ => NNReal.coe_lt_coe.mp (ht p htpos))
  have hstay : ∀ᶠ t in 𝓝 (0 : ℝ), coherence X ≤ coherence (simultaneousMotion X U t) := by
    have hmin' := eventually_nhdsWithin_iff.mp hmin
    have hlim : Tendsto (simultaneousMotion X U) (𝓝 0) (𝓝 (simultaneousMotion X U 0)) :=
      hcont.continuousAt
    rw [simultaneousMotion_zero] at hlim
    exact (hlim.eventually hmin').mono (fun t ht => ht (norm_simultaneousMotion hunit hperp t))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨hle,hlt⟩,ht⟩ := ((hstay.and hsmaller).filter_mono nhdsWithin_le_nhds |>.and hpos).exists
  exact (not_lt_of_ge hle) (hlt ht)

end LinePackings
