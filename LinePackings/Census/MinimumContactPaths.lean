module

public import LinePackings.Census.ContactPaths
public import LinePackings.Geometry.Contact.ExactSignedContactLift

/-! # The literal opposite-sheet insertion test uses the original minimum

A successful bounded path followed by the opposite new contact would be a
shorter antipodal walk. Minimum length is mathematical input from the
original shortest cut; no successful/failed-test certificate is assumed.
-/

public section

namespace LinePackings.Census

theorem pathWithin_opposite_contact_false_of_minimum {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X)
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges) (minimum : ℕ)
    (hMinimum : ∀ w : LiftedVertex N,
      ∀ p : (liftedContactGraph X).Walk w (liftedAntipode w), minimum ≤ p.length)
    (u v : LiftedVertex N) (huv : (liftedContactGraph X).Adj u v)
    {length : ℕ} (hlen : length+1 < minimum) :
    pathWithin edges length (u.1.val,false) (v.1.val,!(u.2.xor v.2)) = false := by
  have hMatrix := (liftedContactGraph_adj_iff_contactMatrix X hunit hc u v).mp huv
  have hPositive := (contactMatrix_some_iff_positive_lift X hunit hc u.1 v.1 (u.2.xor v.2)).mp hMatrix
  apply Bool.eq_false_iff.mpr
  intro hpath
  obtain ⟨p,hp⟩ := exists_walk_of_pathWithin hreal
    (u := (u.1,false)) (v := liftedAntipode (v.1,u.2.xor v.2)) hpath
  have hClose := (liftedContactGraph_antipodal_iff X (v.1,u.2.xor v.2) (u.1,false)).mpr hPositive.symm
  have hBound := hMinimum (u.1,false) (p.concat hClose)
  simp only [SimpleGraph.Walk.length_concat] at hBound
  omega

end LinePackings.Census
