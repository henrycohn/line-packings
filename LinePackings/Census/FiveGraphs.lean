module

public import LinePackings.Census.FivePatterns
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite contact-graph reductions for five vertices

These checks enumerate ordinary signed graphs, without an embedding or a
rotation system. The geometric inputs are minimum nonzero degree three and
the absence of an incident neighbor dominating a whole contact star.
-/

@[expose] public section

namespace LinePackings.Census

def fiveEdgeMatrix {α : Type*} (o : α) (s : Fin 10 → α) : (Fin 5 → Fin 5 → α) :=
  !![o,s 0,s 1,s 2,s 3; s 0,o,s 4,s 5,s 6; s 1,s 4,o,s 7,s 8;
     s 2,s 5,s 7,o,s 9; s 3,s 6,s 8,s 9,o]

def signedNeighbors (S : (Fin 5 → Fin 5 → Option Bool)) (i : Fin 5) : Finset (Fin 5) :=
  {j | S i j ≠ none}

def negativeTriangle (S : (Fin 5 → Fin 5 → Option Bool)) (i j k : Fin 5) : Bool :=
  match S i j, S i k, S j k with
  | some a, some b, some c => (a.xor b).xor c
  | _, _, _ => false

def NoDominatedStar (S : (Fin 5 → Fin 5 → Option Bool)) : Prop :=
  ∀ i j, S i j ≠ none → ∃ k, k ≠ j ∧ S i k ≠ none ∧
    (S j k = none ∨ negativeTriangle S i j k = true)

def DegreeAtLeastThree (S : (Fin 5 → Fin 5 → Option Bool)) : Prop :=
  ∀ i, (signedNeighbors S i).card = 0 ∨ 3 ≤ (signedNeighbors S i).card

instance (S : (Fin 5 → Fin 5 → Option Bool)) : Decidable (NoDominatedStar S) := by
  unfold NoDominatedStar; infer_instance

instance (S : (Fin 5 → Fin 5 → Option Bool)) : Decidable (DegreeAtLeastThree S) := by
  unfold DegreeAtLeastThree; infer_instance

/-- The six free edges after normalizing a vertex of degree four. -/
def fullStarMatrix (s : Fin 6 → Option Bool) : (Fin 5 → Fin 5 → Option Bool) :=
  let o : Option Bool := none
  let p := some false
  !![o,p,p,p,p; p,o,s 0,s 1,s 2; p,s 0,o,s 3,s 4;
     p,s 1,s 3,o,s 5; p,s 2,s 4,s 5,o]

/-- The three free signs of a complete four-vertex core with an isolated vertex. -/
def tetraStarMatrix (s : Fin 3 → Bool) : (Fin 5 → Fin 5 → Option Bool) :=
  let o : Option Bool := none
  let p := some false
  !![o,p,p,p,o; p,o,some (s 0),some (s 1),o;
     p,some (s 0),o,some (s 2),o; p,some (s 1),some (s 2),o,o; o,o,o,o,o]

theorem tetraStar_negative : ∀ s : Fin 3 → Bool,
    NoDominatedStar (tetraStarMatrix s) → s = fun _ => true := by decide +kernel

theorem eq_fullStarMatrix (S : Fin 5 → Fin 5 → Option Bool)
    (hdiag : ∀ i, S i i = none) (hsymm : ∀ i j, S i j = S j i)
    (hrow : ∀ j, j ≠ 0 → S 0 j = some false) :
    S = fullStarMatrix ![S 1 2, S 1 3, S 1 4, S 2 3, S 2 4, S 3 4] := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [fullStarMatrix] <;>
    first | exact hdiag _ | exact hrow _ (by decide) | exact hsymm _ _ |
      exact (hsymm _ _).trans (hrow _ (by decide))

theorem eq_tetraStarMatrix (S : Fin 5 → Fin 5 → Option Bool)
    (hdiag : ∀ i, S i i = none) (hsymm : ∀ i j, S i j = S j i)
    (hrow : ∀ j, j ≠ 0 → j ≠ 4 → S 0 j = some false)
    (hisolate : ∀ j, S 4 j = none) (h12 : S 1 2 ≠ none)
    (h13 : S 1 3 ≠ none) (h23 : S 2 3 ≠ none) :
    ∃ s : Fin 3 → Bool, S = tetraStarMatrix s := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h12
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h13
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h23
  refine ⟨![a,b,c], ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [tetraStarMatrix] <;>
    first | exact hdiag _ | exact hrow _ (by decide) (by decide) |
      exact hisolate _ | exact (hsymm _ _).trans (hisolate _) |
      exact (hsymm _ _).trans (hrow _ (by decide) (by decide)) |
      exact ha | exact hb | exact hc |
      exact (hsymm _ _).trans ha | exact (hsymm _ _).trans hb | exact (hsymm _ _).trans hc

/-- A graph on five vertices with minimum nonzero degree three is empty,
has a vertex adjacent to all the others, or is a complete four-vertex core. -/
theorem five_graph_shape : ∀ s : Fin 10 → Bool,
    (∀ i : Fin 5, ({j | fiveEdgeMatrix false s i j = true} : Finset (Fin 5)).card = 0 ∨
      3 ≤ ({j | fiveEdgeMatrix false s i j = true} : Finset (Fin 5)).card) →
    (∀ i j, fiveEdgeMatrix false s i j = false) ∨
    (∃ i, ∀ j, j ≠ i → fiveEdgeMatrix false s i j = true) ∨
    (∃ r, (∀ j, fiveEdgeMatrix false s r j = false) ∧
      ∀ i j, i ≠ r → j ≠ r → i ≠ j → fiveEdgeMatrix false s i j = true) := by
  decide +kernel

/-- The two additional degree-three graphs absent from the embedded-map list.
The missing edges are 12 and 34; vertex 0 has four positive contacts. -/
def extraFivePattern (which : Fin 2) : (Fin 5 → Fin 5 → Option Bool) :=
  let o : Option Bool := none
  let p := some false
  let n := some true
  ![!![o,p,p,p,p; p,o,o,n,n; p,o,o,n,n; p,n,n,o,o; p,n,n,o,o],
    !![o,p,p,p,p; p,o,o,n,p; p,o,o,p,n; p,n,p,o,o; p,p,n,o,o]] which

def graphPattern (which : Fin 5) : (Fin 5 → Fin 5 → Option Bool) :=
  ![fivePattern 3, fivePattern 4, fivePattern 5, extraFivePattern 0, extraFivePattern 1] which

structure GraphWitness where
  /-- `none` means only the negative tetrahedron on the first four labels is tested. -/
  pattern : Option (Fin 5)
  permutation : Equiv.Perm (Fin 5)
  switches : Fin 5 → Bool

def GraphWitness.Matches (w : GraphWitness) (S : (Fin 5 → Fin 5 → Option Bool)) : Prop :=
  match w.pattern with
  | none => ∀ i j : Fin 4, i ≠ j →
      S (w.permutation i.castSucc) (w.permutation j.castSucc) =
        ((fivePattern 0) i.castSucc j.castSucc).map
          (fun sign => (sign.xor (w.switches i.castSucc)).xor (w.switches j.castSucc))
  | some which => ∀ i j : Fin 5,
      S (w.permutation i) (w.permutation j) =
        (graphPattern which i j).map (fun sign => (sign.xor (w.switches i)).xor (w.switches j))

instance (w : GraphWitness) (S : (Fin 5 → Fin 5 → Option Bool)) : Decidable (w.Matches S) := by
  unfold GraphWitness.Matches
  split <;> infer_instance

end LinePackings.Census
