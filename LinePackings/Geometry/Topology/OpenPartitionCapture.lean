module

public import Mathlib.Topology.Connected.Basic

/-! # Two connected patches with a common local closure point

In a disjoint open partition, a common closure point lying in the covered
set selects one cell containing both preconnected patches. A point outside
the covered set, such as a retained contact vertex, cannot replace it.
-/

public section

namespace LinePackings

theorem exists_common_open_partition_cell {X ι : Type*} [TopologicalSpace X]
    (S : ι → Set X) (hopen : ∀ i, IsOpen (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {G A B : Set X} (hcover : G = ⋃ i, S i)
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hAG : A ⊆ G) (hBG : B ⊆ G)
    {z : X} (hzG : z ∈ G) (hzA : z ∈ closure A) (hzB : z ∈ closure B) :
    ∃ i, A ⊆ S i ∧ B ⊆ S i := by
  have hzunion : z ∈ ⋃ i, S i := hcover ▸ hzG
  obtain ⟨i,hzi⟩ := Set.mem_iUnion.mp hzunion
  let V : Set X := ⋃ j ∈ {j | j ≠ i}, S j
  have hV : IsOpen V := isOpen_biUnion fun j _ => hopen j
  have hSiV : Disjoint (S i) V := by
    apply Set.disjoint_left.mpr
    intro x hxi hxV
    obtain ⟨j,hxV⟩ := Set.mem_iUnion.mp hxV
    obtain ⟨hji,hxj⟩ := Set.mem_iUnion.mp hxV
    exact Set.disjoint_left.mp (hdis (Ne.symm hji)) hxi hxj
  have hGcover : G ⊆ S i ∪ V := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨j,hxj⟩ := Set.mem_iUnion.mp hx
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hxj)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hji,hxj⟩⟩)
  have hAmeet : (A ∩ S i).Nonempty := by
    obtain ⟨x,hxi,hxA⟩ := (mem_closure_iff.mp hzA) (S i) (hopen i) hzi
    exact ⟨x,hxA,hxi⟩
  have hBmeet : (B ∩ S i).Nonempty := by
    obtain ⟨x,hxi,hxB⟩ := (mem_closure_iff.mp hzB) (S i) (hopen i) hzi
    exact ⟨x,hxB,hxi⟩
  exact ⟨i,hA.subset_left_of_subset_union (hopen i) hV hSiV (hAG.trans hGcover) hAmeet,
    hB.subset_left_of_subset_union (hopen i) hV hSiV (hBG.trans hGcover) hBmeet⟩

end LinePackings
