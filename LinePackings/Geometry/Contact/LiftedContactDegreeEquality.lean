module

public import LinePackings.Geometry.Contact.ContactDegree
import Mathlib.Tactic.Linarith

/-! # At positive coherence the lifted and projective degrees agree

The projection of a fixed actual neighbor star onto unsigned labels is
bijective: the two opposite lifts cannot both have positive contact.
-/

public section

namespace LinePackings

theorem ncard_lifted_neighbors_eq_card_contactNeighbors {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) (u : LiftedVertex N) :
    ((liftedContactGraph X).neighborSet u).ncard = (contactNeighbors X u.1).card := by
  classical
  let s := (liftedContactGraph X).neighborFinset u
  have hInj : Set.InjOn Prod.fst (s : Set (LiftedVertex N)) := by
    intro v hv w hw hvw
    have hV := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    have hW := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases liftedVertex_eq_or_antipode_of_fst_eq hvw with h | h
    · exact h.symm
    · rw [h] at hW
      have hInner := hW.2
      rw [liftedPoint_antipode,inner_neg_right,hV.2] at hInner
      exact False.elim (by linarith only [hc,hInner])
  have hLift (j : Fin N) (hj : j ∈ contactNeighbors X u.1) :
      ∃ v : LiftedVertex N, v.1 = j ∧ (liftedContactGraph X).Adj u v := by
    obtain ⟨v,hv,hAdj⟩ := exists_positive_lift_neighbor (show (projectiveContactGraph X).Adj u.1 j from hj)
    rcases u with ⟨i,b⟩
    cases b with
    | false => exact ⟨v,hv,hAdj⟩
    | true =>
      refine ⟨liftedAntipode v,hv,?_⟩
      exact (liftedContactGraph_antipodal_iff X (i,false) v).mpr hAdj
  have hImage : s.image Prod.fst = contactNeighbors X u.1 := by
    ext j
    constructor
    · intro hj
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
      exact liftedContactGraph_adj_contactNeighbor (X := X) (u := u) (v := v) hunit
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
    · intro hj
      obtain ⟨v,hv,hAdj⟩ := hLift j hj
      exact Finset.mem_image.mpr ⟨v,(SimpleGraph.mem_neighborFinset _ _ _).mpr hAdj,hv⟩
  rw [SimpleGraph.ncard_neighborSet,← hImage,Finset.card_image_of_injOn hInj]
  exact (SimpleGraph.card_neighborFinset_eq_degree _ _).symm

end LinePackings
