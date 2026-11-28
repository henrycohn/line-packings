module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Piecewise

/-! # Continuous inversion across the complete unit circle in the compactified plane

Zero and infinity are exchanged. Every nonzero finite point is sent to the
conjugate of its reciprocal, so every point of the unit circle is fixed.
Continuity is proved at both exceptional points as well as all finite ones.
-/

public section

namespace LinePackings

open Filter
open scoped Topology OnePoint

theorem exists_complex_onePoint_disk_inversion :
    ∃ I : OnePoint ℂ ≃ₜ OnePoint ℂ,
      Function.Involutive I ∧ I ∞ = ((0 : ℂ) : OnePoint ℂ) ∧
      I ((0 : ℂ) : OnePoint ℂ) = ∞ ∧
      (∀ z : ℂ, z ≠ 0 → I (z : OnePoint ℂ) = ((star (z⁻¹) : ℂ) : OnePoint ℂ)) ∧
      ∀ z : ℂ, ‖z‖ = 1 → I (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
  classical
  let g (z : ℂ) : OnePoint ℂ := ↑(star (z⁻¹))
  let f (x : OnePoint ℂ) : OnePoint ℂ :=
    x.elim ((0 : ℂ) : OnePoint ℂ) (Function.update g 0 ∞)
  have hfinfty : f ∞ = ((0 : ℂ) : OnePoint ℂ) := rfl
  have hf0 : f ((0 : ℂ) : OnePoint ℂ) = ∞ := Function.update_self _ _ _
  have hfz (z : ℂ) (hz : z ≠ 0) : f (z : OnePoint ℂ) = ↑(star (z⁻¹)) :=
    Function.update_of_ne hz _ _
  have hinv : Function.Involutive f := by
    intro x
    induction x using OnePoint.rec with
    | infty => rw [hfinfty,hf0]
    | coe z =>
      by_cases hz : z = 0
      · subst z
        rw [hf0,hfinfty]
      · rw [hfz z hz,hfz (star (z⁻¹)) (star_ne_zero.mpr (inv_ne_zero hz))]
        simp only [star_inv₀,star_star,inv_inv]
  have hfilters : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [coclosedCompact_eq_cocompact,Metric.cobounded_eq_cocompact]
  have hginfty : Tendsto g (coclosedCompact ℂ) (𝓝 (((0 : ℂ) : OnePoint ℂ))) := by
    rw [hfilters]
    have h := OnePoint.continuous_coe.continuousAt.tendsto.comp
      (tendsto_inv₀_cobounded (α := ℂ)).star
    simpa only [g,Function.comp_def,star_zero] using h
  have hg0 : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (∞ : OnePoint ℂ)) := by
    have hi : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ))
        (𝓝[≠] (0 : ℂ)) (𝓝 (∞ : OnePoint ℂ)) :=
      OnePoint.tendsto_coe_infty.comp (hfilters.symm ▸ tendsto_inv₀_nhdsNE_zero)
    have h := (Complex.conjLIE.toHomeomorph.onePointCongr.continuous.continuousAt.tendsto).comp hi
    exact h
  have hgc : Continuous (Function.update g 0 ∞) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      exact continuousAt_update_same.mpr hg0
    · apply (continuousAt_update_of_ne hz).mpr
      exact OnePoint.continuous_coe.continuousAt.comp (continuousAt_id.inv₀ hz).star
  have hfc : Continuous f := by
    apply (OnePoint.continuous_iff f).mpr
    refine ⟨?_,hgc⟩
    have hne : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
      exact
        (isCompact_singleton (x := (0 : ℂ))).compl_mem_coclosedCompact_of_isClosed isClosed_singleton
    exact hginfty.congr' (hne.mono (fun z hz => (hfz z hz).symm))
  let I : OnePoint ℂ ≃ₜ OnePoint ℂ := ⟨⟨f,f,hinv,hinv⟩,hfc,hfc⟩
  refine ⟨I,hinv,hfinfty,hf0,hfz,?_⟩
  intro z hz
  have hne : z ≠ 0 := by
    intro heq
    have h := hz
    rw [heq,norm_zero] at h
    exact zero_ne_one h
  change f (z : OnePoint ℂ) = (z : OnePoint ℂ)
  rw [hfz z hne,Complex.inv_eq_conj hz]
  exact congrArg (fun w : ℂ => (w : OnePoint ℂ)) (star_star z)

end LinePackings
