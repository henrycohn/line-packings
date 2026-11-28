module

public import LinePackings.Geometry.CompactCongruence
import Mathlib.Tactic.FunProp

/-! # Transporting a local isolation theorem to a whole congruence class -/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem eventually_congruent_of_local {d N : ℕ} {P : Configuration d N} {cap : ℝ}
    (hP : ∀ᶠ Y in 𝓝 P, (∀ i, ‖Y i‖ = 1) → coherence Y ≤ cap → Congruent Y P)
    {X : Configuration d N} (hX : Congruent X P) :
    ∀ᶠ Y in 𝓝 X, (∀ i, ‖Y i‖ = 1) → coherence Y ≤ cap → Congruent Y P := by
  obtain ⟨U, e, ε, hε, heq⟩ := hX
  let T : Configuration d N → Configuration d N := fun Y i => ε i • U (Y (e i))
  have hT : Continuous T := by unfold T; fun_prop
  have hTP : T X = P := funext (fun i => (heq i).symm)
  have hcong (Y : Configuration d N) : Congruent Y (T Y) :=
    ⟨U, e, ε, hε, fun _ => rfl⟩
  rw [← hTP] at hP
  have hpull := hT.continuousAt.eventually hP
  filter_upwards [hpull] with Y hY hunit hbound
  rw [hTP] at hY
  exact (hcong Y).trans (hY ((hcong Y).unit_norm hunit)
    (by rwa [← (hcong Y).coherence_eq]))

theorem isOpen_competitive_congruent_of_local {d N : ℕ} {P : Configuration d N} {cap : ℝ}
    (hP : ∀ᶠ Y in 𝓝 P, (∀ i, ‖Y i‖ = 1) → coherence Y ≤ cap → Congruent Y P) :
    IsOpen ((Subtype.val :
      {X : Configuration d N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap} → Configuration d N)
        ⁻¹' {X | Congruent X P}) := by
  rw [isOpen_iff_mem_nhds]
  intro X hX
  have hevent := continuous_subtype_val.continuousAt.eventually
    (eventually_congruent_of_local hP hX)
  filter_upwards [hevent] with Y hY
  exact hY Y.property.1 Y.property.2

end LinePackings
