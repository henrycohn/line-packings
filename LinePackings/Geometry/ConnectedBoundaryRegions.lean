module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Basic

/-! # Connected open regions from connected boundaries and actual local sides

A connected local side adjacent to a boundary point lies in one global
component. The boundary points adjacent to a fixed component form a clopen
subset of the whole boundary. Connectedness of that boundary then identifies
all components. Polygon applications must construct the local sides.
-/

public section

namespace LinePackings

open Topology

variable {X : Type*} [TopologicalSpace X]

private theorem component_closure_inter_subset {U : Set X} {x : X} (hx : x ∈ U) :
    U ∩ closure (connectedComponentIn U x) ⊆ connectedComponentIn U x := by
  rintro z ⟨hzU,hz⟩
  rw [connectedComponentIn_eq_image hx] at hz ⊢
  have hcl := (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : U → X)).closure_eq_preimage_closure_image
      (connectedComponent (⟨x,hx⟩ : U))
  rw [isClosed_connectedComponent.closure_eq] at hcl
  have hz' : (⟨z,hzU⟩ : U) ∈ (Subtype.val : U → X) ⁻¹'
      closure ((Subtype.val : U → X) '' connectedComponent (⟨x,hx⟩ : U)) := hz
  rw [← hcl] at hz'
  exact ⟨⟨z,hzU⟩,hz',rfl⟩

private theorem capture_component_from_local_side {U W : Set X} {x z : X}
    (hz : z ∈ closure (connectedComponentIn U x))
    (hW : IsOpen W) (hzW : z ∈ W) (hconn : IsPreconnected (U ∩ W)) :
    U ∩ W ⊆ connectedComponentIn U x := by
  obtain ⟨y,hyW,hyC⟩ := mem_closure_iff.mp hz W hW hzW
  have hyU := connectedComponentIn_subset U x hyC
  have hsub := hconn.subset_connectedComponentIn ⟨hyU,hyW⟩ Set.inter_subset_left
  rw [← connectedComponentIn_eq hyC] at hsub
  exact hsub

private theorem frontier_component_subset [LocallyConnectedSpace X]
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    frontier (connectedComponentIn U x) ⊆ frontier U := by
  intro z hz
  rw [hU.connectedComponentIn.frontier_eq] at hz
  rw [hU.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset U x) hz.1,?_⟩
  intro hzU
  exact hz.2 (component_closure_inter_subset hx ⟨hzU,hz.1⟩)

theorem isConnected_of_preconnected_frontier_of_local_sides
    [PreconnectedSpace X] [LocallyConnectedSpace X] {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) (hproper : U ≠ Set.univ)
    (hfront : IsPreconnected (frontier U))
    (hlocal : ∀ z ∈ frontier U, ∃ W : Set X,
      IsOpen W ∧ z ∈ W ∧ IsPreconnected (U ∩ W)) : IsConnected U := by
  have hB : (frontier U).Nonempty := nonempty_frontier_iff.mpr ⟨hne,hproper⟩
  have hwhole (x : X) (hx : x ∈ U) : frontier U ⊆ closure (connectedComponentIn U x) := by
    let C := connectedComponentIn U x
    let G : Set (frontier U) := (Subtype.val : frontier U → X) ⁻¹' closure C
    let : PreconnectedSpace (frontier U) := isPreconnected_iff_preconnectedSpace.mp hfront
    have hclosed : IsClosed G := isClosed_closure.preimage continuous_subtype_val
    have hopen : IsOpen G := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hzG
      obtain ⟨W,hW,hzW,hconn⟩ := hlocal z.val z.property
      have hcap : U ∩ W ⊆ C := capture_component_from_local_side hzG hW hzW hconn
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hW.mem_nhds hzW)] with y hyW
      have hycl : y.val ∈ closure (W ∩ U) := hW.inter_closure
        ⟨hyW,frontier_subset_closure y.property⟩
      apply closure_mono _ hycl
      intro a ha
      exact hcap ⟨ha.2,ha.1⟩
    have hCne : C.Nonempty := ⟨x,mem_connectedComponentIn hx⟩
    have hCproper : C ≠ Set.univ := by
      intro hbad
      apply hproper
      apply Set.eq_univ_of_univ_subset
      rw [← hbad]
      exact connectedComponentIn_subset U x
    obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr ⟨hCne,hCproper⟩
    have hzB := frontier_component_subset hU hx hz
    have hGne : G.Nonempty := ⟨⟨z,hzB⟩,frontier_subset_closure hz⟩
    have hG := (show IsClopen G from ⟨hclosed,hopen⟩).eq_univ hGne
    intro y hy
    have hm : (⟨y,hy⟩ : frontier U) ∈ G := hG.symm ▸ Set.mem_univ _
    exact hm
  obtain ⟨x,hx⟩ := hne
  have hsub : U ⊆ connectedComponentIn U x := by
    intro y hy
    obtain ⟨z,hzB⟩ := hB
    obtain ⟨W,hW,hzW,hconn⟩ := hlocal z hzB
    have hxcl := hwhole x hx hzB
    have hycl := hwhole y hy hzB
    have hcapY := capture_component_from_local_side hycl hW hzW hconn
    obtain ⟨a,haW,haC⟩ := mem_closure_iff.mp hxcl W hW hzW
    have haU := connectedComponentIn_subset U x haC
    have haY := hcapY ⟨haU,haW⟩
    have heq := (connectedComponentIn_eq haC).trans (connectedComponentIn_eq haY).symm
    exact heq.symm ▸ mem_connectedComponentIn hy
  have heq : U = connectedComponentIn U x :=
    Set.Subset.antisymm hsub (connectedComponentIn_subset U x)
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr hx

theorem connectedComponentIn_union_eq_of_isOpen_disjoint {X : Type*} [TopologicalSpace X]
    {U V : Set X} (ho : IsOpen U) (he : IsOpen V) (hd : Disjoint U V)
    (hU : IsPreconnected U) {x : X} (hx : x ∈ U) :
    connectedComponentIn (U ∪ V) x = U := by
  apply Set.Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union ho he hd
      (connectedComponentIn_subset _ _) ⟨x,mem_connectedComponentIn (Or.inl hx),hx⟩
  · exact hU.subset_connectedComponentIn hx Set.subset_union_left


end LinePackings
