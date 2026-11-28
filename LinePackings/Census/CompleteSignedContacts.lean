module

public import LinePackings.Census.SignedEdgeRealizations
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-! # Complete signed contact lists recover the full actual contact graph

Stored realization gives one direction. At positive coherence a complete
unordered endpoint pair has the unique correct transition bit. Sorted
simple lists can consequently be compared with the canonical contact list.
-/

public section

namespace LinePackings.Census

theorem signedEdge_eq_self_of_ordered (e : SignedEdge) (hOrder : e.first ≤ e.second) :
    signedEdge e.first e.second e.negative = e := by
  cases e with
  | mk a b s =>
    change a ≤ b at hOrder
    simp only [signedEdge,Nat.min_eq_left hOrder,Nat.max_eq_right hOrder]

theorem RealizesContactEdges.lifted_adj_of_mem_signedEdge {d N : ℕ} {X : Configuration d N}
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges) (u v : LiftedVertex N)
    (hMem : signedEdge u.1.val v.1.val (u.2.xor v.2) ∈ edges) :
    (liftedContactGraph X).Adj u v := by
  obtain ⟨i,j,hi,hj,hij,hInner⟩ := hreal _ hMem
  by_cases hle : u.1.val ≤ v.1.val
  · change min u.1.val v.1.val = i.val at hi
    change max u.1.val v.1.val = j.val at hj
    rw [Nat.min_eq_left hle] at hi
    rw [Nat.max_eq_right hle] at hj
    have hiu : i = u.1 := Fin.ext hi.symm
    have hjv : j = v.1 := Fin.ext hj.symm
    subst i
    subst j
    have h := lifted_adj_of_signed_inner hij (u.2.xor v.2) u.2 hInner
    have hCancel : u.2.xor (u.2.xor v.2) = v.2 := by
      cases u.2 <;> cases v.2 <;> rfl
    rw [hCancel] at h
    exact h
  · have hge : v.1.val ≤ u.1.val := Nat.le_of_lt (Nat.lt_of_not_ge hle)
    change min u.1.val v.1.val = i.val at hi
    change max u.1.val v.1.val = j.val at hj
    rw [Nat.min_eq_right hge] at hi
    rw [Nat.max_eq_left hge] at hj
    have hiv : i = v.1 := Fin.ext hi.symm
    have hju : j = u.1 := Fin.ext hj.symm
    subst i
    subst j
    have hInner' : inner ℝ (X u.1) (X v.1) =
        if u.2.xor v.2 then -coherence X else coherence X := (real_inner_comm _ _).trans hInner
    have h := lifted_adj_of_signed_inner hij.symm (u.2.xor v.2) u.2 hInner'
    have hCancel : u.2.xor (u.2.xor v.2) = v.2 := by
      cases u.2 <;> cases v.2 <;> rfl
    rw [hCancel] at h
    exact h

theorem RealizesContactEdges.mem_signedEdge_of_endpointPair {d N : ℕ} {X : Configuration d N}
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges)
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X)
    (hOrder : ∀ e ∈ edges, e.first ≤ e.second)
    (u v : LiftedVertex N) (hAdj : (liftedContactGraph X).Adj u v)
    (hPair : orderedPair u.1.val v.1.val ∈ edges.map (fun e => orderedPair e.first e.second)) :
    signedEdge u.1.val v.1.val (u.2.xor v.2) ∈ edges := by
  let target := signedEdge u.1.val v.1.val (u.2.xor v.2)
  obtain ⟨e,he,hKey⟩ := List.mem_map.mp hPair
  have hTarget : RealizesContactEdges X [target] := realizes_signedEdge_of_lifted_adj hunit hc u v hAdj
  have hBoth := hreal.append hTarget
  have hSorted : target.first ≤ target.second := by
    change min u.1.val v.1.val ≤ max u.1.val v.1.val
    exact (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)
  have hEq : e = target := hBoth.eq_of_endpointPair hc e target
    (List.mem_append_left _ he) (List.mem_append_right _ (List.mem_singleton_self _))
    (hOrder e he) hSorted (hKey.trans (signedEdge_endpoints _ _ _).symm)
  have hTargetMem : target ∈ edges := by
    rw [← hEq]
    exact he
  exact hTargetMem

theorem actualContactEdges_ordered {d N : ℕ} (X : Configuration d N) :
    ∀ e ∈ actualContactEdges X, e.first ≤ e.second := by
  intro e he
  obtain ⟨p,_hp,rfl⟩ := List.mem_map.mp he
  exact Nat.le_of_lt p.property

theorem actualContactEdges_nodup {d N : ℕ} (X : Configuration d N) :
    (actualContactEdges X).Nodup := by
  classical
  apply (Finset.nodup_toList _).map
  intro p q h
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext (congrArg SignedEdge.first h)
  · exact Fin.ext (congrArg SignedEdge.second h)

theorem RealizesContactEdges.mem_actualContactEdges {d N : ℕ} {X : Configuration d N}
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges) (hc : 0 < coherence X)
    (e : SignedEdge) (he : e ∈ edges) (hOrder : e.first ≤ e.second) :
    e ∈ actualContactEdges X := by
  classical
  obtain ⟨i,j,hi,hj,hij,hInner⟩ := hreal e he
  have hlt : i < j := by
    have hle : i.val ≤ j.val := by omega
    exact lt_of_le_of_ne hle hij
  let p : PackingPair N := ⟨(i,j),hlt⟩
  have hContact : p ∈ contactsAt X (coherence X) := by
    apply mem_contactsAt.mpr
    rw [hInner]
    cases e.negative <;> simp only [Bool.false_eq_true,ite_false,ite_true,abs_neg,
      abs_of_nonneg (coherence_nonneg X)]
  have hSign : decide (inner ℝ (X i) (X j) < 0) = e.negative := by
    rw [hInner]
    cases e.negative <;> simp only [Bool.false_eq_true,ite_false,ite_true,
      not_lt_of_ge hc.le,neg_lt_zero.mpr hc,decide_false,decide_true]
  apply List.mem_map.mpr
  refine ⟨p,Finset.mem_toList.mpr hContact,?_⟩
  cases e with
  | mk a b s =>
    dsimp only at hi hj hSign
    change (⟨i.val,j.val,decide (inner ℝ (X i) (X j) < 0)⟩ : SignedEdge) = ⟨a,b,s⟩
    rw [← hi,← hj,hSign]

theorem perm_actualContactEdges_of_complete {d N : ℕ} {X : Configuration d N}
    (edges : List SignedEdge) (hreal : RealizesContactEdges X edges) (hc : 0 < coherence X)
    (hOrder : ∀ e ∈ edges, e.first ≤ e.second) (hNodup : edges.Nodup)
    (hComplete : ∀ u v : LiftedVertex N, (liftedContactGraph X).Adj u v →
      signedEdge u.1.val v.1.val (u.2.xor v.2) ∈ edges) :
    edges.Perm (actualContactEdges X) := by
  apply (List.perm_ext_iff_of_nodup hNodup (actualContactEdges_nodup X)).mpr
  intro e
  constructor
  · exact fun he => hreal.mem_actualContactEdges hc e he (hOrder e he)
  · intro he
    obtain ⟨i,j,hi,hj,hij,hInner⟩ := realizes_actualContactEdges X e he
    have hAdj : (liftedContactGraph X).Adj (i,false) (j,e.negative) := by
      have h := lifted_adj_of_signed_inner hij e.negative false hInner
      have hBit : Bool.false.xor e.negative = e.negative := by cases e.negative <;> rfl
      rw [hBit] at h
      exact h
    have h := hComplete (i,false) (j,e.negative) hAdj
    have hBit : Bool.false.xor e.negative = e.negative := by cases e.negative <;> rfl
    simp only [hBit] at h
    rw [← hi,← hj,signedEdge_eq_self_of_ordered e (actualContactEdges_ordered X e he)] at h
    exact h

theorem liftNeighbors_mem_iff_of_complete {d N : ℕ} {X : Configuration d N}
    (edges : List SignedEdge) (hreal : RealizesContactEdges X edges)
    (hComplete : ∀ u v : LiftedVertex N, (liftedContactGraph X).Adj u v →
      signedEdge u.1.val v.1.val (u.2.xor v.2) ∈ edges)
    (u v : LiftedVertex N) :
    encodeLiftedVertex v ∈ liftNeighbors edges (encodeLiftedVertex u) ↔ (liftedContactGraph X).Adj u v := by
  constructor
  · intro h
    obtain ⟨w,hw,hAdj⟩ := exists_lifted_neighbor_of_mem hreal u h
    exact encodeLiftedVertex_injective hw ▸ hAdj
  · intro hAdj
    let e := signedEdge u.1.val v.1.val (u.2.xor v.2)
    apply (mem_liftNeighbors_iff edges _ _).mpr
    refine ⟨e,hComplete u v hAdj,?_⟩
    have hBit : u.2.xor (u.2.xor v.2) = v.2 := by cases u.2 <;> cases v.2 <;> rfl
    by_cases hle : u.1.val ≤ v.1.val
    · apply Or.inl
      constructor
      · exact Nat.min_eq_left hle
      · change (v.1.val,v.2) = (max u.1.val v.1.val,u.2.xor (u.2.xor v.2))
        rw [Nat.max_eq_right hle,hBit]
    · have hge : v.1.val ≤ u.1.val := Nat.le_of_lt (Nat.lt_of_not_ge hle)
      apply Or.inr
      constructor
      · exact Nat.max_eq_left hge
      · change (v.1.val,v.2) = (min u.1.val v.1.val,u.2.xor (u.2.xor v.2))
        rw [Nat.min_eq_right hge,hBit]

end LinePackings.Census
