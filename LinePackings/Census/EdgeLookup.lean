module

public import LinePackings.Census.CatalogueRotation
import Mathlib.Data.Nat.Pairing

/-! # Packed signed-edge lookup with the exact first-match semantics -/

@[expose] public section
namespace LinePackings.Census.EdgeLookup

def key (a b : ℕ) := Nat.pair (min a b) (max a b)

structure Table where
  present : ℕ
  signs : ℕ

def Table.get (t : Table) (i : ℕ) : Option Bool :=
  if t.present.testBit i then some (t.signs.testBit i) else none

def Table.insert (t : Table) (i : ℕ) (sign : Bool) : Table :=
  let bit := 1 <<< i
  ⟨t.present ||| bit, if t.signs.testBit i == sign then t.signs else t.signs ^^^ bit⟩

def ofEdges : List SignedEdge → Table
  | [] => ⟨0, 0⟩
  | e :: es => (ofEdges es).insert (key e.first e.second) e.negative

private theorem get_insert (t : Table) (i j : ℕ) (sign : Bool) :
    (t.insert i sign).get j = if i = j then some sign else t.get j := by
  by_cases he : i = j
  · subst j
    cases h : t.signs.testBit i <;> cases sign <;>
      simp [Table.insert, Table.get, Nat.testBit_or, Nat.testBit_xor, Nat.shiftLeft_eq, h]
  · cases h : t.signs.testBit i == sign <;>
      simp [Table.insert, Table.get, Nat.testBit_or, Nat.testBit_xor, Nat.shiftLeft_eq, h, he]

theorem get_ofEdges (es : List SignedEdge) (i j : ℕ) :
    (ofEdges es).get (key i j) =
      (es.find? (fun e => orderedPair e.first e.second == orderedPair i j)).map SignedEdge.negative := by
  induction es with
  | nil => simp [ofEdges, Table.get]
  | cons e es ih =>
    have hk : key e.first e.second = key i j ↔ orderedPair e.first e.second = orderedPair i j := by
      simp only [key, Nat.pair_eq_pair, orderedPair, Prod.mk.injEq]
    by_cases h : orderedPair e.first e.second = orderedPair i j <;>
      simp [ofEdges, get_insert, hk, h, ih]

def Matches {N : ℕ} (s : RawState) (p : Fin N → Fin N → Option Bool) (w : RotationWitness N) : Prop :=
  ∀ i j, (ofEdges s.edges).get (key (w.permutation i) (w.permutation j)) =
    (p i j).map (fun b => (b.xor (w.switches i)).xor (w.switches j))

instance {N : ℕ} (s : RawState) (p : Fin N → Fin N → Option Bool) (w : RotationWitness N) :
    Decidable (Matches s p w) := by unfold Matches; infer_instance

theorem matches_iff {N : ℕ} (s : RawState) (p : Fin N → Fin N → Option Bool) (w : RotationWitness N) :
    Matches s p w ↔ SignedGraphMatches s p w.permutation w.switches := by
  simp only [Matches, SignedGraphMatches, get_ofEdges, edgeSign]

def matchRotation {N : ℕ} (w : RotationWitness N) (e : CatalogueRotation N) (cycle : ℕ) (s : RawState) : Prop :=
  s.nextVertex - cycle = e.order ∧
  (∀ i : Fin N, (w.permutation i).val < s.nextVertex - cycle ↔ i.val < e.order) ∧
  Matches s (fun i j => (ofEdges e.edges).get (key i j)) w ∧
  ((rawLiftedFaces cycle s).map startAtLeast).Perm ((w.mappedFaces e).map startAtLeast)

instance {N : ℕ} (w : RotationWitness N) (e : CatalogueRotation N) (cycle : ℕ) (s : RawState) :
    Decidable (matchRotation w e cycle s) := by unfold matchRotation; infer_instance

theorem matchRotation_iff {N : ℕ} (w : RotationWitness N) (e : CatalogueRotation N) (cycle : ℕ) (s : RawState) :
    matchRotation w e cycle s ↔ w.Matches e cycle s := by
  have ep : (fun i j : Fin N => (ofEdges e.edges).get (key i j)) = e.pattern :=
    funext fun i => funext fun j => get_ofEdges e.edges i j
  simp only [matchRotation, RotationWitness.Matches, ep, matches_iff]

end LinePackings.Census.EdgeLookup
