module

public import Mathlib.Topology.Connected.Basic
import LinePackings.Geometry.ConnectedBoundaryRegions

/-! # Actual components inside an open connected boundary region

Connected sets avoiding the whole boundary cannot leave the region. An
open subregion whose entire frontier is on the old boundary fills it.
-/

public section

namespace LinePackings

theorem connectedComponentIn_compl_frontier_eq {X : Type*} [TopologicalSpace X]
    (U : Set X) (ho : IsOpen U) (hU : IsPreconnected U) (x : X) (hx : x ∈ U) :
    connectedComponentIn (frontier U)ᶜ x = U := by
  have hcover : U ∪ (closure U)ᶜ = (frontier U)ᶜ := by
    rw [compl_frontier_eq_union_interior,ho.interior_eq,interior_compl]
  have hd : Disjoint U (closure U)ᶜ := Set.disjoint_left.mpr
    (fun _ hu hnot => hnot (subset_closure hu))
  rw [← hcover]
  exact connectedComponentIn_union_eq_of_isOpen_disjoint ho isClosed_closure.isOpen_compl hd hU hx

theorem preconnected_subset_open_region {X : Type*} [TopologicalSpace X]
    (U : Set X) (ho : IsOpen U) (hU : IsPreconnected U) {C : Set X}
    (hC : IsPreconnected C) {x : X} (hxC : x ∈ C) (hxU : x ∈ U)
    (havoid : C ⊆ (frontier U)ᶜ) : C ⊆ U := by
  have hsub := hC.subset_connectedComponentIn hxC havoid
  rw [connectedComponentIn_compl_frontier_eq U ho hU x hxU] at hsub
  exact hsub

theorem open_subregion_eq_of_frontier_subset {X : Type*} [TopologicalSpace X]
    (U C : Set X) (hoU : IsOpen U) (hU : IsPreconnected U) (hoC : IsOpen C)
    (hC : C.Nonempty) (hCU : C ⊆ U) (hf : frontier C ⊆ frontier U) : C = U := by
  have hsub : U ⊆ C ∪ (closure C)ᶜ := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact Or.inl hxC
    · apply Or.inr
      intro hxcl
      have hxF : x ∈ frontier C := hoC.frontier_eq.symm ▸ ⟨hxcl,hxC⟩
      have hxU := hf hxF
      rw [hoU.frontier_eq] at hxU
      exact hxU.2 hx
  have hd : Disjoint C (closure C)ᶜ := Set.disjoint_left.mpr
    (fun _ hc hnot => hnot (subset_closure hc))
  obtain ⟨x,hx⟩ := hC
  have hUC : U ⊆ C := hU.subset_left_of_subset_union hoC isClosed_closure.isOpen_compl
    hd hsub ⟨x,hCU hx,hx⟩
  exact Set.Subset.antisymm hCU hUC

end LinePackings
