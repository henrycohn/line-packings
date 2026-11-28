module

public import LinePackings.Geometry.Spherical.AntipodalCycleIndices
public import LinePackings.Geometry.Contact.ContactWalkArcUnions

/-! # Exactly the original line labels on the doubled geometric walk -/

public section

namespace LinePackings

theorem antipodalDoubleWalk_mem_cyclic_vertices_iff {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    (v : LiftedVertex N) :
    (∃ i : Fin (2*p.length), (antipodalDoubleWalk p).getVert i.val = v) ↔
      ∃ j : Fin p.length, (p.getVert j.val).1 = v.1 := by
  constructor
  · rintro ⟨i,hi⟩
    by_cases hib : i.val < p.length
    · refine ⟨⟨i.val,hib⟩,?_⟩
      rw [antipodalDoubleWalk_getVert_first p (Nat.le_of_lt hib)] at hi
      exact congrArg Prod.fst hi
    · have hj : i.val-p.length < p.length := by omega
      have he : i.val-p.length+p.length = i.val := by omega
      have hhalf := antipodalDoubleWalk_half_turn p hj
      rw [he,antipodalDoubleWalk_getVert_first p (Nat.le_of_lt hj)] at hhalf
      have hlabel := congrArg (fun a : LiftedVertex N => a.1) (hhalf.symm.trans hi)
      exact ⟨⟨i.val-p.length,hj⟩,hlabel⟩
  · rintro ⟨j,hj⟩
    rcases liftedVertex_eq_or_antipode_of_fst_eq hj with h | h
    · exact ⟨⟨j.val,by omega⟩,(antipodalDoubleWalk_getVert_first p (Nat.le_of_lt j.isLt)).trans h.symm⟩
    · refine ⟨⟨j.val+p.length,by omega⟩,?_⟩
      rw [antipodalDoubleWalk_half_turn p j.isLt,
        antipodalDoubleWalk_getVert_first p (Nat.le_of_lt j.isLt),h]

theorem liftedSpherePoint_mem_antipodalWalkArcUnion_iff {N : ℕ} (P : LinePacking 3 N)
    {u : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u (liftedAntipode u))
    (v : LiftedVertex N) :
    liftedSpherePoint P v ∈ contactWalkArcUnion P (antipodalDoubleWalk p) ↔
      ∃ j : Fin p.length, (p.getVert j.val).1 = v.1 := by
  rw [liftedSpherePoint_mem_closedWalkArcUnion_iff]
  have hcast : (∃ i : Fin (antipodalDoubleWalk p).length,
      (antipodalDoubleWalk p).getVert i.val = v) ↔
      ∃ i : Fin (2*p.length), (antipodalDoubleWalk p).getVert i.val = v := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨Fin.cast (antipodalDoubleWalk_length p) i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨Fin.cast (antipodalDoubleWalk_length p).symm i,hi⟩
  rw [hcast]
  exact antipodalDoubleWalk_mem_cyclic_vertices_iff p v

end LinePackings
