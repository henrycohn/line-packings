module

public import LinePackings.Geometry.Spherical.AntipodalCycleIndices
public import LinePackings.Geometry.Contact.ContactWalkDarts

/-! # The original doubled-walk darts with their literal half-turn

Only the proved length equality transports indices. The half-turn is the
bare packing antipode on both endpoints, preserving edge parameter t.
-/

public section

namespace LinePackings

variable {N : ℕ}

@[expose] noncomputable def antipodalCycleDart (P : LinePacking 3 N)
    {u : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u (liftedAntipode u))
    (i : Fin (2*p.length)) : ContactDart P :=
  contactWalkDart P (antipodalDoubleWalk p) (Fin.cast (antipodalDoubleWalk_length p).symm i)

theorem antipodalCycleDart_fst (P : LinePacking 3 N)
    {u : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u (liftedAntipode u))
    (i : Fin (2*p.length)) :
    (antipodalCycleDart P p i).fst = (antipodalDoubleWalk p).getVert i.val := rfl

theorem antipodalCycleDart_snd (P : LinePacking 3 N)
    {u : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u (liftedAntipode u))
    (i : Fin (2*p.length)) :
    (antipodalCycleDart P p i).snd = (antipodalDoubleWalk p).getVert (i.val+1) := rfl

theorem antipodalCycleDart_snd_finRotate (P : LinePacking 3 N)
    {u : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u (liftedAntipode u))
    (i : Fin (2*p.length)) :
    (antipodalCycleDart P p i).snd =
      (antipodalCycleDart P p (finRotate (2*p.length) i)).fst := by
  have h := contactWalkDart_snd_finRotate P (antipodalDoubleWalk p)
    (Fin.cast (antipodalDoubleWalk_length p).symm i)
  simpa only [contactWalkDart_snd,Fin.val_cast,finRotate_val_eq_mod,
    antipodalDoubleWalk_length,antipodalCycleDart_fst,antipodalCycleDart_snd] using h

theorem antipodalCycleDart_fst_injective (P : LinePacking 3 N)
    {u : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u (liftedAntipode u))
    (hp : (antipodalDoubleWalk p).IsCycle) :
    Function.Injective (fun i => (antipodalCycleDart P p i).fst) := by
  intro i j h
  have hcast := cycle_getVert_fin_injective (antipodalDoubleWalk p) hp
    (a₁ := Fin.cast (antipodalDoubleWalk_length p).symm i)
    (a₂ := Fin.cast (antipodalDoubleWalk_length p).symm j) h
  exact Fin.ext (congrArg (fun a : Fin (antipodalDoubleWalk p).length => a.val) hcast)

theorem antipodalCycleDart_half_turn (P : LinePacking 3 N)
    {u : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u (liftedAntipode u))
    (i : Fin (2*p.length)) :
    antipodalCycleDart P p (((finRotate (2*p.length))^p.length) i) =
      contactDartAntipode P (antipodalCycleDart P p i) := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact antipodalDoubleWalk_half_turn_rotate p i
  · change (antipodalCycleDart P p _).snd = liftedAntipode ((antipodalCycleDart P p i).snd)
    rw [antipodalCycleDart_snd_finRotate,antipodalCycleDart_snd_finRotate,
      ← finRotate_pow_commute,antipodalCycleDart_fst,antipodalCycleDart_fst]
    exact antipodalDoubleWalk_half_turn_rotate p (finRotate (2*p.length) i)

theorem antipodalCycleDart_first (P : LinePacking 3 N)
    {u : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u (liftedAntipode u))
    (i : Fin p.length) :
    antipodalCycleDart P p ⟨i.val,by omega⟩ = contactWalkDart P p i := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext (antipodalDoubleWalk_getVert_first p (Nat.le_of_lt i.isLt))
    (antipodalDoubleWalk_getVert_first p (Nat.succ_le_of_lt i.isLt))

end LinePackings
