module

public import LinePackings.Geometry.Peeling.BoundedCatalogueSectors
import LinePackings.Geometry.Contact.ContactCornerSigns
import Mathlib.Data.List.GetD

/-! # A common direction for the vertex rotations and the face words

The undirected corner incidences determine the circular order of a contact
star up to reversal. To choose the correct order, take its first outgoing
edge and the next neighbor in the star. Their oriented face contains the
second neighbor on a known side of that edge. The sign of this one determinant
fixes the direction at the whole star.
-/

@[expose] public section
namespace LinePackings
open Census

def Census.RotationSector.orientedStart {N : ℕ} (row : RotationSector N) (entry : CatalogueRotation N) : Bool :=
  entry.faces.any fun f =>
    (directedBoundaryEdges f).contains (row.center, row.neighbors.getD 0 row.center) &&
    f.contains (row.neighbors.getD 1 row.center)

theorem rotation_neighbor_det_pos {N : ℕ} {P : LinePacking 3 N} {u : LiftedVertex N}
    (e f : OutgoingContactDart P u)
    (h : 0 < tripleDet (liftedPoint P.val u) (contactTangent P e.val) (contactTangent P f.val)) :
    0 < tripleDet (liftedPoint P.val u) (liftedPoint P.val e.val.snd) (liftedPoint P.val f.val.snd) := by
  have hscale : 0 < Real.sqrt (1 - (coherence P.val)^2) := by
    rw [← norm_contactTangentVector P e.val]
    exact norm_pos_iff.mpr (contactTangentVector_ne_zero P e.val)
  have hfirst := tripleDet_contact_endpoint P e.val (liftedPoint P.val f.val.snd)
  rw [e.property] at hfirst
  rw [hfirst, liftedPoint_eq_of_contactTangent P f.val, f.property,
    tripleDet_add_right, tripleDet_smul_right, tripleDet_smul_right, tripleDet_self_left, mul_zero, zero_add]
  exact mul_pos hscale (mul_pos hscale h)

/-- After checking the first directed corner, the catalogue order agrees
with the geometric rotation at every step, with exactly the sign used by
the face-side inequalities for the whole map. -/
theorem BoundedPeelingLeaf.oriented_sector_cycle {N k cap : ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P k cap) (hc : 0 < coherence P.val) (hs : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    {w : RotationWitness N} {entry : CatalogueRotation N} (hm : w.Matches entry k leaf.state)
    (row : RotationSector N) (hr : row.Valid entry) (ho : row.orientedStart entry = true)
    {negative : Bool}
    (hsides : OrientedRotationSides
      (fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)) entry negative) :
    let v := leaf.rotationLift w ∘ decodeRotationVertex
    let n := row.neighbors.length
    ∃ e : Fin n ≃ OutgoingContactDart P (v row.center),
      (∀ i, (e i).val.snd = v (row.neighbors.get i)) ∧
      (if negative then ∀ i, ρ (e (finRotate n i)).val = (e i).val
       else ∀ i, ρ (e i).val = (e (finRotate n i)).val) := by
  let v := leaf.rotationLift w ∘ decodeRotationVertex
  let n := row.neighbors.length
  let u := v row.center
  obtain ⟨e,he,horder⟩ := exists_catalogue_sector_cycle leaf hc hs ρ hρ hm row hr
  refine ⟨e, he, ?_⟩
  let i : Fin n := ⟨0, by have := hr.1; omega⟩
  let j := finRotate n i
  have jval : j.val = 1 := by
    have hn : 1 < n := by have := hr.1; omega
    let : NeZero n := ⟨Nat.ne_of_gt (by omega)⟩
    dsimp only [j, i]
    rw [finRotate_apply]
    simp [Nat.mod_eq_of_lt hn]
  have first : row.neighbors.getD 0 row.center = row.neighbors.get i :=
    List.getD_eq_getElem _ _ i.isLt
  have next : row.neighbors.getD 1 row.center = row.neighbors.get j := by
    rw [← jval]
    exact List.getD_eq_getElem _ _ j.isLt
  obtain ⟨word,hw,hcorner⟩ := List.any_eq_true.mp ho
  simp only [Bool.and_eq_true,List.contains_iff_mem, first, next] at hcorner
  have hdet := hsides word hw _ _ hcorner.1 _ hcorner.2
  let X := fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)
  have hpt (x : Fin (2*N)) :
      liftedPoint X (decodeRotationVertex x) = liftedPoint P.val (v x) :=
    (leaf.liftedPoint_rotationLift w (decodeRotationVertex x)).symm
  have hturn :
      let D := tripleDet (liftedPoint P.val u) (liftedPoint P.val (v (row.neighbors.get i)))
        (liftedPoint P.val (v (row.neighbors.get j)))
      if negative then D ≤ 0 else 0 ≤ D := by
    dsimp only [u]
    rw [← hpt row.center,← hpt (row.neighbors.get i),← hpt (row.neighbors.get j)]
    exact hdet
  have positive (a b : Fin n) (h : ρ (e a).val = (e b).val) :
      0 < tripleDet (liftedPoint P.val u) (liftedPoint P.val (v (row.neighbors.get a)))
        (liftedPoint P.val (v (row.neighbors.get b))) := by
    have hp := ((hρ _ _).mp h).2.1
    rw [(e a).property] at hp
    simpa only [he] using rotation_neighbor_det_pos (e a) (e b) hp
  cases hb : negative
  · simp only [hb,Bool.false_eq_true,ite_false] at hturn ⊢
    exact horder.resolve_right (fun back => by
      have h := positive j i (back i)
      rw [tripleDet_swap_right] at h
      exact (not_lt_of_ge hturn) (neg_pos.mp h))
  · simp only [hb,ite_true] at hturn ⊢
    exact horder.resolve_left (fun forward => (not_lt_of_ge hturn) (positive i j (forward i)))

end LinePackings
