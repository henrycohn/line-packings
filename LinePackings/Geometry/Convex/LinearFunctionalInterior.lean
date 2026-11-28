module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Order.DenselyOrdered

/-! # A nonzero nonnegative functional is positive on the interior

The set need not be convex, a cone, or closed. Openness of a nonzero real
functional sends its interior to an open subset of the nonnegative ray.
-/

public section

namespace LinePackings

theorem linearFunctional_pos_on_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) (hf : f ≠ 0) {S : Set E}
    (hS : ∀ y ∈ S, 0 ≤ f y) {x : E} (hx : x ∈ interior S) : 0 < f x := by
  have hopen : IsOpen (f '' interior S) := f.isOpenMap_of_ne_zero hf _ isOpen_interior
  have hsub : f '' interior S ⊆ Set.Ici 0 := by
    rintro _ ⟨y,hy,rfl⟩
    exact hS y (interior_subset hy)
  have h := interior_maximal hsub hopen (show f x ∈ f '' interior S from ⟨x,hx,rfl⟩)
  simpa only [interior_Ici,Set.mem_Ioi] using h

end LinePackings
