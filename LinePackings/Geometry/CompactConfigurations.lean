module

public import LinePackings.Coherence
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Compactness facts for unit configurations and competitive coherence sublevels. -/

public section

namespace LinePackings

theorem continuous_coherence {d N : ℕ} :
    Continuous (coherence : Configuration d N → ℝ) := by
  unfold coherence
  apply NNReal.continuous_coe.comp
  apply Continuous.finset_sup_apply
  intro p _
  exact ((continuous_apply p.1).inner (continuous_apply p.2)).nnNorm

theorem isCompact_unitConfigurations {d N : ℕ} :
    IsCompact {X : Configuration d N | ∀ i, ‖X i‖ = 1} := by
  have h := isCompact_pi_infinite (s := fun _ : Fin N => Metric.sphere (0 : Space d) 1)
    (fun _ => isCompact_sphere _ _)
  simpa only [Set.pi_univ, Metric.mem_sphere, dist_zero_right] using h

theorem isCompact_competitiveConfigurations {d N : ℕ} (c : ℝ) :
    IsCompact {X : Configuration d N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ c} :=
  isCompact_unitConfigurations.inter_right (isClosed_le continuous_coherence continuous_const)

end LinePackings
