module

public import LinePackings.Geometry.CompactSelection
public import LinePackings.Geometry.OrderStatistics

/-! Contact loss is excluded by lexicographic minimization on a compact set. -/

public section

namespace LinePackings

/-- On a nonempty compact set, choose one point from which no other point can
lose maximal coordinates without adding any. This applies to all coordinates
at once, not to a separately selected point for each coordinate. -/
theorem exists_no_contact_loss {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {s : Set α} (hs : IsCompact s) (hne : s.Nonempty) (f : α → ι → NNReal)
    (hf : ∀ i, Continuous (fun x => f x i)) :
    ∃ x ∈ s, ∀ y ∈ s, ∀ c : NNReal, 0 < c →
      (∀ i, f x i ≤ c) → (∀ i, f y i ≤ c) →
      ¬ ((Finset.univ.filter (fun i => f y i = c)) ⊂
        (Finset.univ.filter (fun i => f x i = c))) := by
  classical
  have hstat (k : Fin (Fintype.card ι)) :
      Continuous (fun x => (orderStatistic k (f x) : ℝ)) :=
    NNReal.continuous_coe.comp ((continuous_orderStatistic k).comp (continuous_pi hf))
  obtain ⟨x, hx, hmin⟩ := exists_lexicographic_minimum hs hne _ hstat
  refine ⟨x, hx, fun y hy c hc hv hw hproper => ?_⟩
  obtain ⟨k, heq, hlt⟩ := lex_orderStatistic_of_contacts hc hv hw hproper
  exact hmin y hy ⟨k, fun j hj => congrArg (fun a : NNReal => (a : ℝ)) (heq j hj),
    NNReal.coe_lt_coe.mpr hlt⟩

end LinePackings
