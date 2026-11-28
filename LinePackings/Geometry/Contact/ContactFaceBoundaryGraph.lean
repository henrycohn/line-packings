module

public import LinePackings.Geometry.Contact.ContactFaceBoundaryDarts
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # The literal contact graph induced on an actual face frontier

Every lifted label on the frontier is retained. Adjacency is exactly the
original lifted contact relation. Actual corner geometry gives two distinct
neighbors and the complete neighbor-set equality.
-/

public section

namespace LinePackings

variable {N : ℕ}

@[expose] def contactFaceVertices (P : LinePacking 3 N) (x : ContactFaceBase P) : Set (LiftedVertex N) :=
  {u | liftedSpherePoint P u ∈ frontier (contactFace P x)}

@[expose] noncomputable def contactFaceBoundaryGraph (P : LinePacking 3 N) (x : ContactFaceBase P) :
    SimpleGraph (contactFaceVertices P x) :=
  (liftedContactGraph P.val).induce (contactFaceVertices P x)

theorem mem_contactFaceVertices (P : LinePacking 3 N) (x : ContactFaceBase P) (u : LiftedVertex N) :
    u ∈ contactFaceVertices P x ↔ liftedSpherePoint P u ∈ frontier (contactFace P x) := Iff.rfl

theorem contactFaceVertices_finite (P : LinePacking 3 N) (x : ContactFaceBase P) :
    (contactFaceVertices P x).Finite := Set.toFinite _

theorem contactFaceBoundaryGraph_adj (P : LinePacking 3 N) (x : ContactFaceBase P)
    (u v : contactFaceVertices P x) :
    (contactFaceBoundaryGraph P x).Adj u v ↔ (liftedContactGraph P.val).Adj u.val v.val := Iff.rfl

theorem contactFaceBoundaryGraph_neighborSet_pair (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    (u : contactFaceVertices P x) :
    ∃ v w : contactFaceVertices P x, v ≠ w ∧ (contactFaceBoundaryGraph P x).neighborSet u = {v,w} := by
  obtain ⟨e,f,hef,_,_,_,hsideE,hsideF,hall⟩ := exists_two_contactFace_boundary_darts P hc hstar x u.val u.property
  let v : contactFaceVertices P x := ⟨e.val.snd,hsideE (snd_mem_sphereContactArc P e.val)⟩
  let w : contactFaceVertices P x := ⟨f.val.snd,hsideF (snd_mem_sphereContactArc P f.val)⟩
  have hvw : v ≠ w := by
    intro h
    apply hef
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    exact Prod.ext (e.property.trans f.property.symm) (congrArg Subtype.val h)
  refine ⟨v,w,hvw,?_⟩
  ext a
  change (liftedContactGraph P.val).Adj u.val a.val ↔ a = v ∨ a = w
  constructor
  · intro hua
    let g : OutgoingContactDart P u.val := ⟨⟨(u.val,a.val),hua⟩,rfl⟩
    have ha : liftedSpherePoint P g.val.snd ∈ frontier (contactFace P x) := a.property
    rcases (hall g).1.mp ha with hge | hgf
    · exact Or.inl (Subtype.ext (congrArg (fun d : OutgoingContactDart P u.val => d.val.snd) hge))
    · exact Or.inr (Subtype.ext (congrArg (fun d : OutgoingContactDart P u.val => d.val.snd) hgf))
  · rintro (rfl | rfl)
    · simpa only [e.property] using e.val.adj
    · simpa only [f.property] using f.val.adj

theorem contactFaceBoundaryGraph_neighborSet_nonempty (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    (u : contactFaceVertices P x) : ((contactFaceBoundaryGraph P x).neighborSet u).Nonempty := by
  obtain ⟨v,w,_,heq⟩ := contactFaceBoundaryGraph_neighborSet_pair P hc hstar x u
  rw [heq]
  exact ⟨v,Set.mem_insert v _⟩

theorem contactFaceBoundaryGraph_neighborSet_ncard (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    (u : contactFaceVertices P x) : ((contactFaceBoundaryGraph P x).neighborSet u).ncard = 2 := by
  obtain ⟨v,w,hvw,heq⟩ := contactFaceBoundaryGraph_neighborSet_pair P hc hstar x u
  rw [heq,Set.ncard_pair hvw]

theorem contactFaceBoundaryGraph_isCycles (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    (contactFaceBoundaryGraph P x).IsCycles :=
  fun u _ => contactFaceBoundaryGraph_neighborSet_ncard P hc hstar x u

end LinePackings
