module

public import Mathlib.Topology.Connected.Basic

/-! # Connected components of a disjoint open union

Every preconnected member of a pairwise disjoint family of open sets is
the component of their whole union at each of its points.
-/

public section

namespace LinePackings

theorem connectedComponentIn_iUnion_of_isOpen_pairwise_disjoint
    {X ι : Type*} [TopologicalSpace X] (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hdis : Pairwise fun i j => Disjoint (U i) (U j))
    (hconn : ∀ i, IsPreconnected (U i)) (i : ι) {x : X} (hx : x ∈ U i) :
    connectedComponentIn (⋃ j, U j) x = U i := by
  let V : Set X := ⋃ j ∈ {j | j ≠ i}, U j
  have hv : IsOpen V := isOpen_biUnion fun j _ => hopen j
  have huv : Disjoint (U i) V := by
    apply Set.disjoint_left.mpr
    intro y hyi hyv
    obtain ⟨j,hyv⟩ := Set.mem_iUnion.mp hyv
    obtain ⟨hji,hyj⟩ := Set.mem_iUnion.mp hyv
    exact Set.disjoint_left.mp (hdis (Ne.symm hji)) hyi hyj
  have hsub : connectedComponentIn (⋃ j, U j) x ⊆ U i ∪ V := by
    intro y hy
    obtain ⟨j,hyj⟩ := Set.mem_iUnion.mp (connectedComponentIn_subset (⋃ j, U j) x hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyj)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hji,hyj⟩⟩)
  have hxu : x ∈ ⋃ j, U j := Set.mem_iUnion.mpr ⟨i,hx⟩
  apply Set.Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (hopen i) hv huv hsub ⟨x,mem_connectedComponentIn hxu,hx⟩
  · exact (hconn i).subset_connectedComponentIn hx (Set.subset_iUnion U i)

end LinePackings
