module

public import LinePackings.DimensionThree.Ten.CoreIsolation
public import LinePackings.DimensionThree.Ten.SectorReduction
public import LinePackings.DimensionThree.Ten.CompactFamily
import Mathlib.Tactic.FunProp

/-! # Relative openness of the entire closed ten-line family -/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem exists_admissible_of_core_congruent (Y : Configuration 3 10)
    (hunit : ∀ i, ‖Y i‖ = 1) (hcap : coherence Y ≤ coherence10)
    (hcore : Congruent (fun i : Fin 9 => Y i.castSucc) core10) :
    ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent Y (tenLines θ φ) := by
  obtain ⟨z,hz,hYZ⟩ := hcore.exists_snoc (Y (Fin.last 9))
  have hY : Fin.snoc (fun i : Fin 9 => Y i.castSucc) (Y (Fin.last 9)) = Y :=
    Fin.snoc_init_self Y
  rw [hY] at hYZ
  have hzunit : ‖z‖ = 1 := hz.trans (hunit _)
  have hcap' : coherence (Fin.snoc core10 z) ≤ coherence10 := by
    rw [← hYZ.coherence_eq]
    exact hcap
  have hbound (i : Fin 9) : |inner ℝ (core10 i) z| ≤ coherence10 := by
    have h := (abs_inner_le_coherence (Fin.snoc core10 z) (Fin.castSucc_ne_last i)).trans hcap'
    simpa only [Fin.snoc_castSucc,Fin.snoc_last] using h
  obtain ⟨θ,φ,hpar,hclass⟩ := exists_admissible_ten_extension z hzunit hbound
  exact ⟨θ,φ,hpar,hYZ.trans hclass⟩

theorem eventually_mem_ten_family (θ φ : ℝ) :
    ∀ᶠ Y in 𝓝 (tenLines θ φ), (∀ i, ‖Y i‖ = 1) → coherence Y ≤ coherence10 →
      ∃ θ' φ' : ℝ, AdmissibleRattler θ' φ' ∧ Congruent Y (tenLines θ' φ') := by
  let R : Configuration 3 10 → Configuration 3 9 := fun Y i => Y i.castSucc
  have hR : Continuous R := by unfold R; fun_prop
  have hbase : R (tenLines θ φ) = core10 := by
    funext i
    simp only [R,tenLines,Fin.snoc_castSucc]
  have h := TenCoreIsolation.eventually_congruent_core10
  rw [← hbase] at h
  have hnear := hR.continuousAt.eventually h
  filter_upwards [hnear] with Y hY
  intro hunit hcap
  have hcore := hY (fun i => hunit i.castSucc) ((coherence_restrict_castSucc Y).trans hcap)
  rw [hbase] at hcore
  exact exists_admissible_of_core_congruent Y hunit hcap hcore

theorem isOpen_competitive_ten_family :
    IsOpen ((Subtype.val : {X : Configuration 3 10 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ coherence10} →
      Configuration 3 10) ⁻¹'
        {X | ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent X (tenLines θ φ)}) := by
  rw [isOpen_iff_mem_nhds]
  intro X hX
  obtain ⟨θ,φ,_,U,e,ε,hε,heq⟩ := hX
  let T : Configuration 3 10 → Configuration 3 10 := fun Y i => ε i • U (Y (e i))
  have hT : Continuous T := by unfold T; fun_prop
  have hTP : T X.val = tenLines θ φ := funext (fun i => (heq i).symm)
  have hcon (Y : Configuration 3 10) : Congruent Y (T Y) :=
    ⟨U,e,ε,hε,fun _ => rfl⟩
  have h := eventually_mem_ten_family θ φ
  rw [← hTP] at h
  have hpull := hT.continuousAt.eventually h
  have hsub := continuous_subtype_val.continuousAt.eventually hpull
  filter_upwards [hsub] with Y hY
  obtain ⟨θ',φ',hpar,hclass⟩ := hY ((hcon Y.val).unit_norm Y.property.1)
    (by rw [← (hcon Y.val).coherence_eq]; exact Y.property.2)
  exact ⟨θ',φ',hpar,(hcon Y.val).trans hclass⟩

end LinePackings
