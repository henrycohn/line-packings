module

public import LinePackings.Geometry.SeedNormalization
import Mathlib.Tactic.FunProp

/-!
# Ambient neighborhoods for a continuous seed chart

The two strict minor conditions hold in an ambient neighborhood. Unitness
is supplied only for the actual neighboring configuration. Thus continuity
on the seed carrier yields a neighborhood statement allowing arbitrary
unit perturbations, rather than assuming that their Gram matrix is fixed.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem isOpen_seed_minors {N : ℕ} (e : Fin 3 → Fin N) :
    IsOpen {X : Configuration 3 N | 0 < 1-(seedGramData e X 0)^2 ∧
      0 < 1+2*(seedGramData e X 0)*(seedGramData e X 1)*(seedGramData e X 2)-
        (seedGramData e X 0)^2-(seedGramData e X 1)^2-(seedGramData e X 2)^2} := by
  have h (i : Fin 3) : Continuous (fun X : Configuration 3 N => seedGramData e X i) :=
    (continuous_apply i).comp (continuous_seedGramData e)
  have hdet : Continuous (fun X : Configuration 3 N =>
      1+2*(seedGramData e X 0)*(seedGramData e X 1)*(seedGramData e X 2)-
        (seedGramData e X 0)^2-(seedGramData e X 1)^2-(seedGramData e X 2)^2) := by fun_prop
  have hminor : IsOpen {X : Configuration 3 N | 0 < 1-(seedGramData e X 0)^2} :=
    isOpen_lt continuous_const (continuous_const.sub ((h 0).pow 2))
  exact hminor.inter (isOpen_lt continuous_const hdet)

theorem eventually_seedNormalize_mem {N : ℕ} {e : Fin 3 → Fin N}
    (X : SeededConfiguration e) {U : Set (Configuration 3 N)} (hU : IsOpen U)
    (hX : seedNormalize X ∈ U) :
    ∀ᶠ Y in 𝓝 X.val, (∀ i : Fin 3, ‖Y (e i)‖ = 1) →
      ∃ Z : SeededConfiguration e, Z.val = Y ∧ seedNormalize Z ∈ U := by
  have hpre : IsOpen ((seedNormalize : SeededConfiguration e → Configuration 3 N) ⁻¹' U) :=
    (continuous_seedNormalize e).isOpen_preimage _ hU
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.mp hpre
  have hxV : X.val ∈ V := by
    change X ∈ (Subtype.val : SeededConfiguration e → Configuration 3 N) ⁻¹' V
    rw [hVe]
    exact hX
  have hm := (isOpen_seed_minors e).mem_nhds X.property.2
  filter_upwards [hV.mem_nhds hxV, hm] with Y hY hminor
  intro hunit
  let Z : SeededConfiguration e := ⟨Y, hunit, hminor⟩
  refine ⟨Z, rfl, ?_⟩
  change Z ∈ (seedNormalize : SeededConfiguration e → Configuration 3 N) ⁻¹' U
  rw [← hVe]
  exact hY

end LinePackings
