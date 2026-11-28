module

public import LinePackings.Geometry.Contact.ContactTrace
public import LinePackings.Geometry.ClosedSequenceCycles
public import LinePackings.Geometry.Topology.CyclicOrderTools
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! # Literal successive contact darts of an actual walk

The i-th dart is formed from that walk's own getVert i and getVert (i+1).
For a closed simple cycle the cyclic vertex family is injective, and no
two indexed occurrences are opposite orientations of the same edge.
-/

public section

namespace LinePackings

variable {N : ℕ}

/-- The actual i-th directed edge, including the last edge of a closed walk. -/
@[expose] noncomputable def contactWalkDart (P : LinePacking 3 N) {u v : LiftedVertex N}
    (p : (liftedContactGraph P.val).Walk u v) (i : Fin p.length) : ContactDart P :=
  ⟨(p.getVert i.val,p.getVert (i.val+1)),p.adj_getVert_succ i.isLt⟩

theorem contactWalkDart_fst (P : LinePacking 3 N) {u v : LiftedVertex N}
    (p : (liftedContactGraph P.val).Walk u v) (i : Fin p.length) :
    (contactWalkDart P p i).fst = p.getVert i.val := rfl

theorem contactWalkDart_snd (P : LinePacking 3 N) {u v : LiftedVertex N}
    (p : (liftedContactGraph P.val).Walk u v) (i : Fin p.length) :
    (contactWalkDart P p i).snd = p.getVert (i.val+1) := rfl

theorem contactWalkDart_eq_getElem (P : LinePacking 3 N) {u v : LiftedVertex N}
    (p : (liftedContactGraph P.val).Walk u v) (i : Fin p.length) :
    contactWalkDart P p i = p.darts[i.val]'(by simpa only [p.length_darts] using i.isLt) :=
  (p.darts_getElem_eq_getVert i.val _).symm

theorem contactWalkDart_snd_finRotate (P : LinePacking 3 N) {u : LiftedVertex N}
    (p : (liftedContactGraph P.val).Walk u u) (i : Fin p.length) :
    (contactWalkDart P p i).snd = p.getVert (finRotate p.length i).val :=
  (closed_walk_getVert_finRotate p i).symm

theorem cycle_getVert_fin_injective {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) :
    Function.Injective (fun i : Fin p.length => p.getVert i.val) := by
  intro i j h
  apply Fin.ext
  exact hp.getVert_injOn' (by change i.val ≤ p.length-1; omega)
    (by change j.val ≤ p.length-1; omega) h

theorem contactCycle_dart_injective (P : LinePacking 3 N) {u : LiftedVertex N}
    (p : (liftedContactGraph P.val).Walk u u) (hp : p.IsCycle) :
    Function.Injective (contactWalkDart P p) := by
  intro i j h
  apply cycle_getVert_fin_injective p hp
  exact congrArg (fun d : ContactDart P => d.fst) h

theorem contactCycle_dart_ne_symm (P : LinePacking 3 N) {u : LiftedVertex N}
    (p : (liftedContactGraph P.val).Walk u u) (hp : p.IsCycle) (i j : Fin p.length) :
    contactWalkDart P p i ≠ (contactWalkDart P p j).symm := by
  intro h
  have hf : p.getVert i.val = p.getVert (finRotate p.length j).val := by
    have he := congrArg (fun d : ContactDart P => d.fst) h
    change p.getVert i.val = (contactWalkDart P p j).snd at he
    rwa [contactWalkDart_snd_finRotate] at he
  have hs : p.getVert (finRotate p.length i).val = p.getVert j.val := by
    have he := congrArg (fun d : ContactDart P => d.snd) h
    change (contactWalkDart P p i).snd = p.getVert j.val at he
    rwa [contactWalkDart_snd_finRotate] at he
  have hij : i = finRotate p.length j := cycle_getVert_fin_injective p hp hf
  have hji : finRotate p.length i = j := cycle_getVert_fin_injective p hp hs
  exact finRotate_twice_ne_self_of_three_le hp.three_le_length i (by rw [hji,← hij])

end LinePackings
