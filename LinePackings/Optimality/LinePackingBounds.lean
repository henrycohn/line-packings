module

public import LinePackings.Coherence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict coherence bounds on the complete line-packing carrier -/

@[expose] public section

namespace LinePackings

abbrev LinePacking (d N : ℕ) := {X : Configuration d N // IsLinePacking X}

theorem IsLinePacking.abs_inner_lt_one {d N : ℕ} {X : Configuration d N}
    (hX : IsLinePacking X) {i j : Fin N} (hij : i ≠ j) : |inner ℝ (X i) (X j)| < 1 := by
  obtain ⟨hne,hneg⟩ := hX.2 i j hij
  rw [abs_lt]
  refine ⟨?_,(inner_lt_one_iff_real_of_norm_eq_one (hX.1 i) (hX.1 j)).mpr hne⟩
  have h := (inner_lt_one_iff_real_of_norm_eq_one (hX.1 i)
    (by simpa only [norm_neg] using hX.1 j)).mpr hneg
  rw [inner_neg_right] at h
  linarith only [h]

theorem IsLinePacking.coherence_lt_one {d N : ℕ} {X : Configuration d N}
    (hX : IsLinePacking X) : coherence X < 1 := by
  change (((Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).sup
    (fun p => ‖inner ℝ (X p.1) (X p.2)‖₊) : NNReal) : ℝ) < (1 : NNReal)
  apply NNReal.coe_lt_coe.mpr
  apply (Finset.sup_lt_iff (by norm_num : (⊥ : NNReal) < 1)).mpr
  intro p hp
  have h := hX.abs_inner_lt_one (Finset.mem_filter.mp hp).2
  simpa only [← NNReal.coe_lt_coe,coe_nnNorm,Real.norm_eq_abs,NNReal.coe_one] using h

end LinePackings
