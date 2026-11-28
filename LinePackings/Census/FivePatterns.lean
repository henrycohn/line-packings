module

public import LinePackings.Census.Peeling
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Pi

/-!
# Signed graph patterns at the five-line leaves

The six matrices are the signed edges of the six printed rotation systems.
`none` denotes a nonedge, `some false` a positive edge, and `some true` a
negative edge. The four-vertex pattern is padded by one isolated vertex so
that all witnesses use permutations of the original five line labels.
The rotations are used by the peeling search; terminal Gram obstructions
need only these signed edges and the strict noncontacts.
-/

@[expose] public section

namespace LinePackings.Census

def fivePattern (which : Fin 6) : Matrix (Fin 5) (Fin 5) (Option Bool) :=
  let o : Option Bool := none
  let p := some false
  let n := some true
  ![!![o,p,p,p,o; p,o,n,n,o; p,n,o,n,o; p,n,n,o,o; o,o,o,o,o],
    !![o,p,p,p,o; p,o,n,n,p; p,n,o,n,p; p,n,n,o,n; o,p,p,n,o],
    !![o,p,p,p,p; p,o,n,n,n; p,n,o,p,n; p,n,p,o,p; p,n,n,p,o],
    !![o,p,p,p,o; p,o,n,n,p; p,n,o,o,p; p,n,o,o,n; o,p,p,n,o],
    !![o,p,p,p,o; p,o,n,n,p; p,n,o,p,p; p,n,p,o,n; o,p,p,n,o],
    !![o,p,p,p,p; p,o,p,n,n; p,p,o,p,n; p,n,p,o,p; p,n,n,p,o]] which

def edgeSign (state : RawState) (u v : ℕ) : Option Bool :=
  (state.edges.find? (fun e =>
    orderedPair e.first e.second == orderedPair u v)).map SignedEdge.negative

structure PatternWitness where
  which : Fin 6
  permutation : Equiv.Perm (Fin 5)
  switches : Fin 5 → Bool

/-- An actual signed permutation, including every edge and every nonedge. -/
def Matches (cycle : ℕ) (state : RawState) (w : PatternWitness) : Prop :=
  state.nextVertex - cycle = (if w.which = 0 then 4 else 5) ∧
  ∀ i j : Fin 5,
    edgeSign state (w.permutation i) (w.permutation j) =
      (fivePattern w.which i j).map (fun sign => (sign.xor (w.switches i)).xor (w.switches j))

instance (cycle : ℕ) (state : RawState) (w : PatternWitness) :
    Decidable (Matches cycle state w) := by
  unfold Matches
  infer_instance

def acceptPatterns (witnesses : List PatternWitness) (cycle : ℕ) (state : RawState) : Bool :=
  witnesses.any (fun w => decide (Matches cycle state w))

theorem exists_matches_of_acceptPatterns {witnesses : List PatternWitness}
    {cycle : ℕ} {state : RawState} (h : acceptPatterns witnesses cycle state = true) :
    ∃ w ∈ witnesses, Matches cycle state w := by
  obtain ⟨w, hw, hmatch⟩ := List.any_eq_true.mp h
  exact ⟨w, hw, of_decide_eq_true hmatch⟩

end LinePackings.Census
