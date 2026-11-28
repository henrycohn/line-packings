module

public import LinePackings.Geometry.Contact.PackingContacts
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Improving normalized paths from a flex and its acceleration -/

public section

namespace LinePackings

open Filter
open scoped Topology

/-- A tangent flex with strictly negative second contact variation admits a
normalized improving path. The acceleration is tangent, and the coefficient
is for half the squared signed inner product at the initial packing. -/
theorem not_isLocalMinOn_coherence_of_strict_second_contact_variation {d N : ℕ}
    {X : Configuration d N} (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X)
    (V A : Configuration d N) (hV : ∀ i, inner ℝ (X i) (V i) = 0)
    (hA : ∀ i, inner ℝ (X i) (A i) = 0)
    (hflex : ∀ i j, i ≠ j → |inner ℝ (X i) (X j)| = coherence X →
      inner ℝ (V i) (X j) + inner ℝ (X i) (V j) = 0)
    (hsecond : ∀ i j, i ≠ j → |inner ℝ (X i) (X j)| = coherence X →
      inner ℝ (X i) (X j) *
        (inner ℝ (A i) (X j) + inner ℝ (X i) (A j) + 2*inner ℝ (V i) (V j)) -
        (coherence X)^2 * (‖V i‖^2 + ‖V j‖^2) < 0) :
    ¬ IsLocalMinOn coherence {Y : Configuration d N | ∀ i, ‖Y i‖ = 1} X := by
  intro hmin
  let c := coherence X
  let U (t : ℝ) (i : Fin N) := V i+(t/2) • A i
  let raw (t : ℝ) (i : Fin N) := X i+t • U t i
  let path (t : ℝ) : Configuration d N := fun i => NormedSpace.normalize (raw t i)
  have hraw0 (i) : raw 0 i = X i := by simp [raw]
  have hpath0 : path 0 = X := funext fun i =>
    (congrArg NormedSpace.normalize (hraw0 i)).trans (NormedSpace.normalize_eq_self_of_norm_eq_one (hunit i))
  have htangent (t : ℝ) (i : Fin N) : inner ℝ (X i) (U t i) = 0 := by
    simp only [U,inner_add_right,real_inner_smul_right,hV,hA,mul_zero,add_zero]
  have hn (t : ℝ) (i : Fin N) : ‖raw t i‖^2 = 1+t^2*‖U t i‖^2 := by
    dsimp only [raw]
    rw [norm_add_sq_real,hunit,norm_smul,real_inner_smul_right,htangent,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hne (t : ℝ) (i : Fin N) : raw t i ≠ 0 := by
    intro heq
    have h := hn t i
    rw [heq,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    linarith only [h,mul_nonneg (sq_nonneg t) (sq_nonneg ‖U t i‖)]
  have hunitPath (t) (i) : ‖path t i‖ = 1 := NormedSpace.norm_normalize (hne t i)
  have hpath : Continuous path := by
    apply continuous_pi
    intro i
    have hr : Continuous (fun t => raw t i) := by dsimp only [raw,U]; fun_prop
    exact (hr.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hne t i))).smul hr
  have hpair (p : PackingPair N) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → (pairValues (path t) p : ℝ) < c := by
    let i := p.val.1
    let j := p.val.2
    have hij : i ≠ j := ne_of_lt p.property
    rcases (abs_inner_le_coherence X hij).eq_or_lt with hcontact | hslack
    · let g := inner ℝ (X i) (X j)
      let b (t : ℝ) := inner ℝ (U t i) (U t j)+
        (inner ℝ (A i) (X j)+inner ℝ (X i) (A j))/2
      let f (t : ℝ) := 2*g*b t-c^2*(‖U t i‖^2+‖U t j‖^2)+
        t^2*((b t)^2-c^2*‖U t i‖^2*‖U t j‖^2)
      have hf : Continuous f := by dsimp only [f,b,U,g,c]; fun_prop
      have hf0 : f 0 < 0 := by
        have heq : f 0 = g*(inner ℝ (A i) (X j)+inner ℝ (X i) (A j)+2*inner ℝ (V i) (V j))-
            c^2*(‖V i‖^2+‖V j‖^2) := by
          simp only [f,b,U,zero_div,zero_smul,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
          ring
        rw [heq]
        exact hsecond i j hij hcontact
      have hnum (t : ℝ) : inner ℝ (raw t i) (raw t j) = g+t^2*b t := by
        have hlin : inner ℝ (U t i) (X j)+inner ℝ (X i) (U t j) =
            (t/2)*(inner ℝ (A i) (X j)+inner ℝ (X i) (A j)) := by
          simp only [U,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
          linear_combination hflex i j hij hcontact
        simp only [raw,b,g,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
        linear_combination t*hlin
      have hg : g^2 = c^2 := by
        have h := congrArg (fun ar : ℝ => ar^2) hcontact
        simpa only [sq_abs] using h
      have hdiff (t : ℝ) : (inner ℝ (raw t i) (raw t j))^2-c^2*‖raw t i‖^2*‖raw t j‖^2 = t^2*f t := by
        rw [hnum,hn,hn]
        dsimp only [f]
        linear_combination hg
      filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hf0] with t ht htpos
      have hlt := mul_neg_of_pos_of_neg (sq_pos_of_pos htpos) ht
      rw [← hdiff] at hlt
      rw [pairValues,coe_nnNorm,Real.norm_eq_abs]
      apply (sq_lt_sq₀ (abs_nonneg _) hc.le).mp
      rw [sq_abs]
      have hp : (inner ℝ (path t i) (path t j))^2 =
          (inner ℝ (raw t i) (raw t j))^2/(‖raw t i‖^2*‖raw t j‖^2) := by
        simp only [path,NormedSpace.normalize,real_inner_smul_left,real_inner_smul_right,mul_pow,inv_pow]
        field_simp [norm_ne_zero_iff.mpr (hne t i),norm_ne_zero_iff.mpr (hne t j)]
      rw [hp]
      apply (div_lt_iff₀ (mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne t i)))
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne t j))))).mpr
      linarith only [hlt]
    · have hcont : Continuous (fun t => (pairValues (path t) p : ℝ)) :=
        continuous_subtype_val.comp ((continuous_pairValues p).comp hpath)
      have h0 : (pairValues (path 0) p : ℝ) < c := by
        simpa only [hpath0,pairValues,coe_nnNorm,Real.norm_eq_abs] using hslack
      exact (hcont.continuousAt.eventually_lt continuousAt_const h0).mono (fun _ h _ => h)
  have hsmaller : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → coherence (path t) < c := by
    filter_upwards [Filter.eventually_all.mpr hpair] with t ht htpos
    rw [coherence_eq_sup_pairValues]
    apply NNReal.coe_lt_coe.mpr
    exact (Finset.sup_lt_iff (show (⊥ : NNReal) < ⟨c,coherence_nonneg X⟩ from NNReal.coe_lt_coe.mp hc)).mpr
      (fun p _ => NNReal.coe_lt_coe.mp (ht p htpos))
  have hstay : ∀ᶠ t in 𝓝 (0:ℝ), c ≤ coherence (path t) := by
    have hloc := eventually_nhdsWithin_iff.mp hmin
    have hlim : Tendsto path (𝓝 0) (𝓝 (path 0)) := hpath.continuousAt
    rw [hpath0] at hlim
    exact (hlim.eventually hloc).mono (fun t ht => ht (hunitPath t))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨hle,hlt⟩,ht⟩ := ((hstay.and hsmaller).filter_mono nhdsWithin_le_nhds |>.and hpos).exists
  exact (not_lt_of_ge hle) (hlt ht)

end LinePackings
