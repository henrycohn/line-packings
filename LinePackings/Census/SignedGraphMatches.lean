module

public import LinePackings.Census.FivePatterns
public import LinePackings.Geometry.Contact.ExactSignedContactLift
import LinePackings.Census.CompleteSignedContacts

/-! # Checked signed graph matches for terminal disk states -/

@[expose] public section

namespace LinePackings.Census

/-- The raw signed edge lookup is the complete contact matrix when the stored
edges are ordered and encode exactly the lifted adjacencies. -/
theorem edgeSign_eq_contactMatrix {d N : ℕ} {X : Configuration d N} {state : RawState}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X)
    (hordered : ∀ e ∈ state.edges, e.first ≤ e.second)
    (hLifts : ∀ u v : LiftedVertex N,
      signedEdge u.1.val v.1.val (u.2.xor v.2) ∈ state.edges ↔ (liftedContactGraph X).Adj u v)
    (i j : Fin N) : edgeSign state i j = contactMatrix X i j := by
  unfold edgeSign
  cases hfind : state.edges.find? (fun e =>
      orderedPair e.first e.second == orderedPair i.val j.val) with
  | none =>
    cases hcontact : contactMatrix X i j with
    | none => rfl
    | some b =>
      have hadj := (contactMatrix_some_iff_positive_lift X hunit hc i j b).mp hcontact
      have hmem : signedEdge i.val j.val b ∈ state.edges := by
        simpa only [Bool.false_xor] using (hLifts (i,false) (j,b)).mpr hadj
      have hmiss := List.find?_eq_none.mp hfind _ hmem
      exact (hmiss (beq_iff_eq.mpr (signedEdge_endpoints i.val j.val b))).elim
  | some e =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hfound := List.find?_some hfind
    have hkey : orderedPair e.first e.second = orderedPair i.val j.val :=
      beq_iff_eq.mp hfound
    have he : signedEdge i.val j.val e.negative = e := by
      calc
        _ = signedEdge e.first e.second e.negative :=
          congrArg (fun p : ℕ × ℕ => SignedEdge.mk p.1 p.2 e.negative) hkey.symm
        _ = e := signedEdge_eq_self_of_ordered e (hordered e hmem)
    have hadj : (liftedContactGraph X).Adj (i,false) (j,e.negative) :=
      (hLifts _ _).mp (by simpa only [Bool.false_xor, he] using hmem)
    exact ((contactMatrix_some_iff_positive_lift X hunit hc i j e.negative).mpr hadj).symm

/-- Every edge and nonedge agrees under the supplied permutation and switches.
The permutation includes the labels outside the represented support. -/
def SignedGraphMatches {N : ℕ} (state : RawState) (pattern : Fin N → Fin N → Option Bool)
    (perm : Equiv.Perm (Fin N)) (switches : Fin N → Bool) : Prop :=
  ∀ i j, edgeSign state (perm i) (perm j) =
    (pattern i j).map (fun b => (b.xor (switches i)).xor (switches j))

instance {N : ℕ} (state : RawState) (pattern : Fin N → Fin N → Option Bool)
    (perm : Equiv.Perm (Fin N)) (switches : Fin N → Bool) :
    Decidable (SignedGraphMatches state pattern perm switches) := by
  unfold SignedGraphMatches
  infer_instance

theorem SignedGraphMatches.realizes {d N : ℕ} {X : Configuration d N} {state : RawState}
    {pattern : Fin N → Fin N → Option Bool} {perm : Equiv.Perm (Fin N)}
    {switches : Fin N → Bool} (hmatch : SignedGraphMatches state pattern perm switches)
    (hactual : ∀ i j : Fin N, edgeSign state i j = contactMatrix X i j) :
    RealizesSignedGraph (fun i => signValue (switches i) • X (perm i)) (coherence X) pattern :=
  realizesSignedGraph_signs_reindex (contactMatrix_realizes X) perm switches
    (fun i j => (hactual _ _).symm.trans (hmatch i j))

end LinePackings.Census
