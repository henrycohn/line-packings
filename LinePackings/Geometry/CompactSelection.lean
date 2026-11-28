module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.PiLex
import Mathlib.Data.Fin.Basic

/-! Finite lexicographic minimization of continuous functions on a compact set. -/

public section

namespace LinePackings

/-- Successive minimization of finitely many continuous real coordinates gives
one common lexicographic minimum. The empty list is allowed. -/
theorem exists_lexicographic_minimum {α : Type*} [TopologicalSpace α]
    {n : ℕ} {s : Set α} (hs : IsCompact s) (hne : s.Nonempty)
    (f : Fin n → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ x ∈ s, ∀ y ∈ s,
      ¬ Pi.Lex (· < ·) (· < ·) (fun i => f i y) (fun i => f i x) := by
  induction n generalizing s with
  | zero =>
      obtain ⟨x, hx⟩ := hne
      refine ⟨x, hx, fun y hy h => ?_⟩
      obtain ⟨i, _⟩ := h
      exact Fin.elim0 i
  | succ n ih =>
      obtain ⟨a, ha, hmin⟩ := hs.exists_isMinOn hne (hf 0).continuousOn
      let t := {x ∈ s | f 0 x = f 0 a}
      have ht : IsCompact t := hs.inter_right (isClosed_eq (hf 0) continuous_const)
      have htne : t.Nonempty := ⟨a, ha, rfl⟩
      obtain ⟨x, hx, hlex⟩ := ih ht htne (fun i => f i.succ) (fun i => hf i.succ)
      refine ⟨x, hx.1, fun y hy h => ?_⟩
      obtain ⟨i, heq, hlt⟩ := h
      cases i using Fin.cases with
      | zero =>
          change f 0 y < f 0 x at hlt
          rw [hx.2] at hlt
          exact (not_lt_of_ge (hmin hy)) hlt
      | succ j =>
          have hyt : y ∈ t := ⟨hy, (heq 0 (Fin.succ_pos j)).trans hx.2⟩
          exact hlex y hyt ⟨j, fun k hk => heq k.succ (Fin.succ_lt_succ_iff.mpr hk), hlt⟩

/-- Relative openness in a compact feasible set makes its complement compact. -/
theorem isCompact_diff_of_relativelyOpen {α : Type*} [TopologicalSpace α]
    {s C : Set α} (hs : IsCompact s)
    (hC : IsOpen ((Subtype.val : s → α) ⁻¹' C)) : IsCompact (s \ C) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hclosed : IsClosed {x : s | (x : α) ∉ C} := hC.isClosed_compl
  have hcompact := hclosed.isCompact.image continuous_subtype_val
  convert hcompact using 1
  ext x
  constructor
  · rintro ⟨hx, hxc⟩
    exact ⟨⟨x, hx⟩, hxc, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩

end LinePackings
