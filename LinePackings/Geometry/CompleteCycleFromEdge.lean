module

public import LinePackings.Geometry.CompleteGraphCycles

/-! # A whole degree-two cycle starting with the prescribed actual edge

The chosen walk keeps every original vertex and edge and has the requested
second vertex. No second cycle or orientation witness is supplied.
-/

public section

namespace LinePackings

theorem exists_complete_cycle_from_edge {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hdegree : ∀ v : V, (G.neighborSet v).ncard = 2)
    (u v : V) (huv : G.Adj u v) :
    ∃ p : G.Walk u u, p.IsCycle ∧ p.snd = v ∧ p.toSubgraph.verts = Set.univ ∧
      ∀ a b : V, p.toSubgraph.Adj a b ↔ G.Adj a b := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hcyc : G.IsCycles := fun w _ => hdegree w
  obtain ⟨p,hp,hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (show u ∈ (G.connectedComponentMk u).supp from rfl) ⟨v,huv⟩
  have hall : p.toSubgraph.verts = Set.univ := by
    rw [hverts]
    apply Set.eq_univ_of_forall
    intro w
    exact SimpleGraph.ConnectedComponent.eq.mpr (hconn w u)
  have hpuv : p.toSubgraph.Adj u v :=
    (hp.adj_toSubgraph_iff_of_isCycles hcyc (hall.symm ▸ Set.mem_univ u) v).mpr huv
  obtain ⟨q,hq,hsecond,hqverts⟩ := hp.exists_isCycle_snd_verts_eq hpuv
  have hqall : q.toSubgraph.verts = Set.univ := hqverts.trans hall
  exact ⟨q,hq,hsecond,hqall,fun a b => hq.adj_toSubgraph_iff_of_isCycles hcyc
    (hqall.symm ▸ Set.mem_univ a) b⟩

end LinePackings
