module

public import LinePackings.Geometry.Topology.OpenPartitionCapture

/-! # A nonempty preconnected union of disjoint open cells is one cell

The index family may be infinite and its cells need not be connected or
nonempty. The union's nonemptiness makes the selected cell index unique.
-/

public section

namespace LinePackings

theorem existsUnique_open_partition_cell_of_union {X ι : Type*} [TopologicalSpace X]
    (S : ι → Set X) (hopen : ∀ i, IsOpen (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {A : Set X} {J : Set ι} (hA : A = ⋃ i ∈ J, S i)
    (hne : A.Nonempty) (hconn : IsPreconnected A) : ∃! i, A = S i := by
  have hAG : A ⊆ ⋃ i, S i := by
    rw [hA]
    intro z hz
    obtain ⟨i,hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨_,hz⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨i,hz⟩
  obtain ⟨z,hz⟩ := hne
  obtain ⟨i,hAi,_⟩ := exists_common_open_partition_cell S hopen hdis rfl hconn hconn hAG hAG
    (hAG hz) (subset_closure hz) (subset_closure hz)
  have hzunion : z ∈ ⋃ j ∈ J, S j := hA ▸ hz
  obtain ⟨k,hzunion⟩ := Set.mem_iUnion.mp hzunion
  obtain ⟨hk,hzk⟩ := Set.mem_iUnion.mp hzunion
  have hik : i = k := by
    by_contra hne
    exact Set.disjoint_left.mp (hdis hne) (hAi hz) hzk
  subst k
  have hSiA : S i ⊆ A := by
    rw [hA]
    exact fun w hw => Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hk,hw⟩⟩
  refine ⟨i,Set.Subset.antisymm hAi hSiA,?_⟩
  intro j hj
  by_contra hji
  have hzj : z ∈ S j := hj ▸ hz
  exact Set.disjoint_left.mp (hdis hji) hzj (hAi hz)

end LinePackings
