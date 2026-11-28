module

public import LinePackings.Geometry.CompactCongruence
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.FunProp

/-! # Local minimality under independent sign changes and reindexing -/

public section

namespace LinePackings

theorem isLocalMinOn_coherence_signs_reindex {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1)
    (hmin : IsLocalMinOn coherence {Z : Configuration d N | ∀ i, ‖Z i‖ = 1} X)
    (e : Equiv.Perm (Fin N)) (s : Fin N → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsLocalMinOn coherence {Z : Configuration d N | ∀ i, ‖Z i‖ = 1}
      (fun i => s i • X (e i)) := by
  let Y : Configuration d N := fun i => s i • X (e i)
  let S : Set (Configuration d N) := {Z | ∀ i, ‖Z i‖ = 1}
  let undo (Z : Configuration d N) : Configuration d N := fun i => s (e.symm i) • Z (e.symm i)
  have hback : undo Y = X := by
    funext i
    change s (e.symm i) • (s (e.symm i) • X (e (e.symm i))) = X i
    rw [e.apply_symm_apply]
    rcases hs (e.symm i) with h | h <;> simp [h]
  have hUndo (Z : Configuration d N) : Congruent Z (undo Z) := (congruent_reindex Z e.symm).trans
    (congruent_signs (Z ∘ e.symm) (s ∘ e.symm) (fun i => hs (e.symm i)))
  have hY : Y ∈ S := ((congruent_reindex X e).trans (congruent_signs (X ∘ e) s hs)).unit_norm hunit
  have hmaps : S ⊆ undo ⁻¹' S := fun Z hZ => (hUndo Z).unit_norm hZ
  have hcont : Continuous undo := by
    apply continuous_pi
    intro i
    change Continuous (fun Z : Configuration d N => s (e.symm i) • Z (e.symm i))
    have hEval : Continuous (fun Z : Configuration d N => Z (e.symm i)) := continuous_apply _
    exact hEval.const_smul (s (e.symm i))
  have hmin' : IsLocalMinOn coherence S (undo Y) := hback.symm ▸ hmin
  have hfun : coherence ∘ undo = coherence := funext (fun Z => (hUndo Z).coherence_eq.symm)
  exact hfun ▸ hmin'.comp_continuousOn hmaps hcont.continuousOn hY

end LinePackings
