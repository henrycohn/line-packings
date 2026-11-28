module

public import LinePackings.Census.ContactEdges
public import LinePackings.Census.EdgeEncoding
public import LinePackings.Geometry.Contact.ExactSignedContactLift
public import LinePackings.Census.BoundaryEdgeWords
public import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-! # The existing stored-edge meaning for exactly encoded actual contacts -/

public section

namespace LinePackings.Census

theorem realizes_signedEdge_of_lifted_adj {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X)
    (u v : LiftedVertex N) (huv : (liftedContactGraph X).Adj u v) :
    RealizesContactEdges X [signedEdge u.1.val v.1.val (u.2.xor v.2)] := by
  have hMatrix := (liftedContactGraph_adj_iff_contactMatrix X hunit hc u v).mp huv
  obtain ⟨hne,hGram⟩ := (contactMatrix_eq_some_iff X hc u.1 v.1 (u.2.xor v.2)).mp hMatrix
  have hInner : inner ℝ (X u.1) (X v.1) =
      if u.2.xor v.2 then -coherence X else coherence X := by
    simpa only [gram,Matrix.gram_apply] using hGram
  intro e he
  have heq := List.mem_singleton.mp he
  subst e
  by_cases hle : u.1.val ≤ v.1.val
  · exact ⟨u.1,v.1,Nat.min_eq_left hle,Nat.max_eq_right hle,hne,hInner⟩
  · have hge : v.1.val ≤ u.1.val := Nat.le_of_lt (Nat.lt_of_not_ge hle)
    exact ⟨v.1,u.1,Nat.min_eq_right hge,Nat.max_eq_left hge,hne.symm,
      (real_inner_comm _ _).trans hInner⟩

theorem realizes_edgeCode_of_signed_adj {d N cycle : ℕ} {Y : Configuration d N}
    (hunit : ∀ i, ‖Y i‖ = 1) (hc : 0 < coherence Y)
    (ν : Equiv.Perm (Fin N)) (ε : Fin N → Bool) (name : LiftedVertex N → ℕ)
    (hQuotient : ∀ v, quotient cycle (name v) = (ν v.1).val)
    (u v : LiftedVertex N)
    (huSheet : sheet cycle (name u) = u.2.xor (ε u.1))
    (hvSheet : sheet cycle (name v) = v.2.xor (ε v.1))
    (hAdj : (liftedContactGraph Y).Adj (ν u.1,u.2.xor (ε u.1)) (ν v.1,v.2.xor (ε v.1))) :
    RealizesContactEdges Y [edgeCode cycle (orderedPair (name u) (name v))] := by
  rw [edgeCode_orderedPair,hQuotient,hQuotient,huSheet,hvSheet]
  exact realizes_signedEdge_of_lifted_adj hunit hc _ _ hAdj

theorem RealizesContactEdges.append {d N : ℕ} {X : Configuration d N}
    {xs ys : List SignedEdge} (hx : RealizesContactEdges X xs) (hy : RealizesContactEdges X ys) :
    RealizesContactEdges X (xs++ys) := by
  intro e he
  exact (List.mem_append.mp he).elim (hx e) (hy e)

theorem RealizesContactEdges.eraseDups {d N : ℕ} {X : Configuration d N}
    {xs : List SignedEdge} (hx : RealizesContactEdges X xs) : RealizesContactEdges X xs.eraseDups := by
  intro e he
  exact hx e (List.mem_eraseDups.mp he)

theorem realizes_boundaryEdge_codes {d N m cycle : ℕ} {X Y : Configuration d N}
    (hunit : ∀ i, ‖Y i‖ = 1) (hc : 0 < coherence Y)
    (ν : Equiv.Perm (Fin N)) (ε : Fin N → Bool) (name : LiftedVertex N → ℕ)
    (hQuotient : ∀ v, quotient cycle (name v) = (ν v.1).val)
    (hTransport : ∀ u v : LiftedVertex N, (liftedContactGraph X).Adj u v →
      (liftedContactGraph Y).Adj (ν u.1,u.2.xor (ε u.1)) (ν v.1,v.2.xor (ε v.1)))
    (darts : Fin m → (liftedContactGraph X).Dart)
    (hhead : ∀ j, (darts j).snd = (darts (finRotate m j)).fst)
    (hSheet : ∀ j, sheet cycle (name (darts j).fst) =
      (darts j).fst.2.xor (ε (darts j).fst.1)) :
    RealizesContactEdges Y
      ((boundaryEdges (List.ofFn (fun j => name (darts j).fst))).map (edgeCode cycle)) := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,hj⟩ := (mem_boundaryEdges_ofFn (fun j => name (darts j).fst) p).mp hp
  have hRaw : orderedPair (name (darts j).fst) (name (darts j).snd) = p := by
    rw [hhead j]
    exact hj
  have hSndSheet : sheet cycle (name (darts j).snd) =
      (darts j).snd.2.xor (ε (darts j).snd.1) := by
    rw [hhead j]
    exact hSheet (finRotate m j)
  have hSound := realizes_edgeCode_of_signed_adj hunit hc ν ε name hQuotient
    (darts j).fst (darts j).snd (hSheet j) hSndSheet
    (hTransport _ _ (darts j).adj)
  rw [hRaw] at hSound
  exact hSound _ (List.mem_singleton_self _)

theorem edgeCode_ordered (cycle : ℕ) (p : ℕ × ℕ) :
    (edgeCode cycle p).first ≤ (edgeCode cycle p).second := by
  change min (quotient cycle p.1) (quotient cycle p.2) ≤
    max (quotient cycle p.1) (quotient cycle p.2)
  exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)

theorem RealizesContactEdges.eq_of_endpointPair {d N : ℕ} {X : Configuration d N}
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges) (hc : 0 < coherence X)
    (e f : SignedEdge) (he : e ∈ edges) (hf : f ∈ edges)
    (heOrder : e.first ≤ e.second) (hfOrder : f.first ≤ f.second)
    (hPair : orderedPair e.first e.second = orderedPair f.first f.second) : e = f := by
  have hFirst := congrArg Prod.fst hPair
  have hSecond := congrArg Prod.snd hPair
  change min e.first e.second = min f.first f.second at hFirst
  change max e.first e.second = max f.first f.second at hSecond
  rw [Nat.min_eq_left heOrder,Nat.min_eq_left hfOrder] at hFirst
  rw [Nat.max_eq_right heOrder,Nat.max_eq_right hfOrder] at hSecond
  obtain ⟨i,j,hei,hej,_hij,hInnerE⟩ := hreal e he
  obtain ⟨k,l,hfk,hfl,_hkl,hInnerF⟩ := hreal f hf
  have hik : i = k := Fin.ext (hei.symm.trans (hFirst.trans hfk))
  have hjl : j = l := Fin.ext (hej.symm.trans (hSecond.trans hfl))
  subst k
  subst l
  have hNegative : e.negative = f.negative := by
    cases heSign : e.negative <;> cases hfSign : f.negative
    · rfl
    · simp only [heSign,hfSign,Bool.false_eq_true,ite_false,ite_true] at hInnerE hInnerF
      linarith only [hc,hInnerE,hInnerF]
    · simp only [heSign,hfSign,Bool.false_eq_true,ite_false,ite_true] at hInnerE hInnerF
      linarith only [hc,hInnerE,hInnerF]
    · rfl
  cases e with
  | mk a b s =>
    cases f with
    | mk c d t =>
      dsimp only at hFirst hSecond hNegative
      subst c
      subst d
      subst t
      rfl

theorem RealizesContactEdges.nodup_endpointPairs {d N : ℕ} {X : Configuration d N}
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges) (hc : 0 < coherence X)
    (hOrder : ∀ e ∈ edges, e.first ≤ e.second) (hNodup : edges.Nodup) :
    (edges.map (fun e => orderedPair e.first e.second)).Nodup := by
  exact hNodup.map_on (fun e he f hf h =>
    hreal.eq_of_endpointPair hc e f he hf (hOrder e he) (hOrder f hf) h)

end LinePackings.Census
