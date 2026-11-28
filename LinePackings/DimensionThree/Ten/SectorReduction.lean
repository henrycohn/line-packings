module

public import LinePackings.DimensionThree.Ten.CoreSymmetries
public import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Every feasible extra vector lies in the full closed ten-line family -/

public section

namespace LinePackings

theorem exists_tenLines_sector (θ φ : ℝ) :
    ∃ ψ : ℝ, 0 ≤ ψ ∧ ψ ≤ Real.pi/6 ∧ Congruent (tenLines θ φ) (tenLines θ ψ) := by
  have hT : (0:ℝ) < Real.pi/3 := by linarith only [Real.pi_pos]
  let ψ := toIcoMod hT 0 φ
  have hψ : 0 ≤ ψ ∧ ψ < Real.pi/3 := toIcoMod_mem_Ico' hT φ
  have harg : φ+((-toIcoDiv hT 0 φ : ℤ):ℝ)*(Real.pi/3) = ψ := by
    simpa only [Int.cast_neg,zsmul_eq_mul,neg_mul,sub_eq_add_neg] using
      self_sub_toIcoDiv_zsmul hT 0 φ
  have hcon := tenLines_congruent_int_period θ φ (-toIcoDiv hT 0 φ)
  rw [harg] at hcon
  by_cases hsmall : ψ ≤ Real.pi/6
  · exact ⟨ψ,hψ.1,hsmall,hcon⟩
  · have hsmall' : Real.pi/6 < ψ := lt_of_not_ge hsmall
    refine ⟨Real.pi/3-ψ,by linarith only [hψ.2],by linarith only [hsmall'],?_⟩
    have hstep := (tenLines_congruent_neg_azimuth θ ψ).trans
      (tenLines_congruent_add_pi_div_three θ (-ψ))
    rw [show -ψ+Real.pi/3 = Real.pi/3-ψ by ring] at hstep
    exact hcon.trans hstep

theorem coherence_snoc_core10_le (z : Space 3)
    (hz : ∀ i, |inner ℝ (core10 i) z| ≤ coherence10) :
    coherence (Fin.snoc core10 z) ≤ coherence10 := by
  apply (coherence_le_iff _ (by linarith only [coherence10_bounds.1])).mpr
  intro i j hij
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact (hij rfl).elim
    | cast j => simpa only [Fin.snoc_last,Fin.snoc_castSucc,real_inner_comm z] using hz j
  | cast i =>
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last,Fin.snoc_castSucc] using hz i
    | cast j =>
      simpa only [Fin.snoc_castSucc] using
        core10_abs_inner_le (fun h => hij (congrArg Fin.castSucc h))

theorem exists_admissible_ten_extension (z : Space 3) (hz : ‖z‖ = 1)
    (hbound : ∀ i, |inner ℝ (core10 i) z| ≤ coherence10) :
    ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent (Fin.snoc core10 z) (tenLines θ φ) := by
  have hcap := coherence_snoc_core10_le z hbound
  have hnorth (w : Space 3) (hw : ‖w‖ = 1) (hw2 : 0 ≤ w 2)
      (hzw : Congruent (Fin.snoc core10 z) (Fin.snoc core10 w)) :
      ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent (Fin.snoc core10 z) (tenLines θ φ) := by
    obtain ⟨θ,φ,hθ0,hθhi,hwφ⟩ := exists_northern_polarVector w hw hw2
    obtain ⟨ψ,hψ0,hψhi,hsector⟩ := exists_tenLines_sector θ φ
    have hstart : Congruent (Fin.snoc core10 z) (tenLines θ φ) := by
      simpa only [hwφ,tenLines] using hzw
    have hfinal := hstart.trans hsector
    have hcap' : coherence (tenLines θ ψ) ≤ coherence10 := by
      rw [← hfinal.coherence_eq]
      exact hcap
    have hfeasible (i : Fin 9) : |inner ℝ (core10 i) (polarVector θ ψ)| ≤ coherence10 := by
      have h := (abs_inner_le_coherence (tenLines θ ψ) (Fin.castSucc_ne_last i)).trans hcap'
      simpa only [tenLines,Fin.snoc_castSucc,Fin.snoc_last] using h
    exact ⟨θ,ψ,(core10_polar_feasible_iff hψ0 hψhi hθ0 hθhi).mp hfeasible,hfinal⟩
  by_cases hzn : 0 ≤ z 2
  · exact hnorth z hz hzn (congruent_refl _)
  · apply hnorth (-z) (by simpa only [norm_neg] using hz)
    · simpa using (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hzn)))
    · simpa only [neg_one_smul] using congruent_snoc_sign core10 z (-1) (Or.inr rfl)

end LinePackings
