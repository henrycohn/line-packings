module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Complete cycles in finite connected graphs of degree two

The actual walk retains every vertex and every edge. Its getVert family
is bijective on Fin length, with the closing edge and full edge lookup.
No geometry or cospherical generator assumption is used.
-/

public section

namespace LinePackings

private theorem val_finRotate_mod {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val+1)%n := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split_ifs with hi
    · subst i
      simp only [Fin.val_last,Nat.mod_self]
    · have hlt := Fin.val_lt_last hi
      exact (Nat.mod_eq_of_lt (by omega : i.val+1 < n+1)).symm

private theorem getVert_finRotate {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (i : Fin p.length) :
    p.getVert (finRotate p.length i).val = p.getVert (i.val+1) := by
  rw [val_finRotate_mod]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.is_lt) with h | h
  · rw [Nat.mod_eq_of_lt h]
  · change i.val+1 = p.length at h
    rw [h,Nat.mod_self]
    simp only [SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length]

theorem exists_complete_cycle_of_degree_two {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hdegree : ∀ v : V, (G.neighborSet v).ncard = 2) :
    ∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ p.toSubgraph.verts = Set.univ ∧
      ∀ a b : V, p.toSubgraph.Adj a b ↔ G.Adj a b := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨u,_⟩ := (G.connected_iff_exists_forall_reachable).mp hconn
  have hcyc : G.IsCycles := fun v _ => hdegree v
  have hne : (G.neighborSet u).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by
    rw [hdegree u]
    decide)
  obtain ⟨p,hp,hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (show u ∈ (G.connectedComponentMk u).supp from rfl) hne
  have hall : p.toSubgraph.verts = Set.univ := by
    rw [hverts]
    apply Set.eq_univ_of_forall
    intro w
    exact SimpleGraph.ConnectedComponent.eq.mpr (hconn w u)
  exact ⟨u,p,hp,hall,fun a b => hp.adj_toSubgraph_iff_of_isCycles hcyc
    (hall.symm ▸ Set.mem_univ a) b⟩

theorem complete_cycle_getVert_properties {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) (hverts : p.toSubgraph.verts = Set.univ)
    (hedges : ∀ a b : V, p.toSubgraph.Adj a b ↔ G.Adj a b) :
    let w := fun i : Fin p.length => p.getVert i.val
    Function.Bijective w ∧ (∀ i, G.Adj (w i) (w (finRotate p.length i))) ∧
      ∀ a b : V, G.Adj a b ↔
        ∃ i, (w i = a ∧ w (finRotate p.length i) = b) ∨
          (w i = b ∧ w (finRotate p.length i) = a) := by
  let w : Fin p.length → V := fun i => p.getVert i.val
  have hlength := hp.three_le_length
  have hinj : Function.Injective w := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn' (by have := i.is_lt; change i.val ≤ p.length-1; omega)
      (by have := j.is_lt; change j.val ≤ p.length-1; omega) hij
  have hsurj : Function.Surjective w := by
    intro a
    have ha : a ∈ p.toSubgraph.verts := hverts.symm ▸ Set.mem_univ a
    obtain ⟨i,hi,hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
      ((p.mem_verts_toSubgraph).mp ha)
    by_cases heq : i = p.length
    · refine ⟨⟨0,by omega⟩,?_⟩
      change p.getVert 0 = a
      rw [← hi,heq]
      simp only [SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length]
    · exact ⟨⟨i,lt_of_le_of_ne hle heq⟩,hi⟩
  have hstep (i : Fin p.length) : G.Adj (w i) (w (finRotate p.length i)) := by
    change G.Adj (p.getVert i.val) (p.getVert (finRotate p.length i).val)
    rw [getVert_finRotate]
    exact p.adj_getVert_succ i.is_lt
  refine ⟨⟨hinj,hsurj⟩,hstep,?_⟩
  intro a b
  constructor
  · intro hab
    obtain ⟨i,hi,hilt⟩ := p.toSubgraph_adj_iff.mp ((hedges a b).mpr hab)
    have hpair : (p.getVert i = a ∧ p.getVert (i+1) = b) ∨
        (p.getVert i = b ∧ p.getVert (i+1) = a) := by
      simpa only [Sym2.eq,Sym2.rel_iff] using hi
    refine ⟨⟨i,hilt⟩,?_⟩
    change (p.getVert i = a ∧ p.getVert (finRotate p.length ⟨i,hilt⟩).val = b) ∨
      (p.getVert i = b ∧ p.getVert (finRotate p.length ⟨i,hilt⟩).val = a)
    rwa [getVert_finRotate]
  · rintro ⟨i,h | h⟩
    · exact h.1 ▸ h.2 ▸ hstep i
    · exact h.2 ▸ h.1 ▸ (hstep i).symm

end LinePackings
