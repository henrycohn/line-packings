module

public import LinePackings.Geometry.Circles.CircleBoxes
import LinePackings.Optimality.LinePackingBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # A checked seed's three coordinate boxes in one ambient gauge -/

@[expose] public section

namespace LinePackings.CircleEnclosures

open RationalBounds

variable {N : ℕ}

def seedAxis (G : GramCertificates.Box N) (seed : Fin 3 → Fin N) : Interval :=
  rootInterval (parentDenominator (G.entry (seed 0) (seed 1)))

def seedSecond (G : GramCertificates.Box N) (seed : Fin 3 → Fin N) : Interval :=
  divInterval (subInterval (G.entry (seed 1) (seed 2))
    (mulInterval (G.entry (seed 0) (seed 1)) (G.entry (seed 0) (seed 2)))) (seedAxis G seed)

def seedRadicand (G : GramCertificates.Box N) (seed : Fin 3 → Fin N) : Interval :=
  subInterval (subInterval (scalar 1) (squareInterval (G.entry (seed 0) (seed 2))))
    (squareInterval (seedSecond G seed))

def seedBoxes (G : GramCertificates.Box N) (seed : Fin 3 → Fin N) (negative : Bool) :
    Fin 3 → VectorBox :=
  let R := rootInterval (seedRadicand G seed)
  ![![scalar 1,scalar 0,scalar 0],
    ![G.entry (seed 0) (seed 1),seedAxis G seed,scalar 0],
    ![G.entry (seed 0) (seed 2),seedSecond G seed,if negative then negInterval R else R]]

private theorem vector3_mem {A B C : Interval} {a b c : ℝ}
    (ha : Mem A a) (hb : Mem B b) (hc : Mem C c) :
    (show VectorBox from ![A,B,C]).Mem (vector3 a b c) := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem exists_mem_seedBoxes {G : GramCertificates.Box N} {X : Configuration 3 N} {c : ℝ}
    (hX : IsLinePacking X) (hG : G.Mem X c) {seed : Fin 3 → Fin N}
    (hseed : Function.Injective seed) (hden : 0 < (seedAxis G seed).1) :
    0 ≤ (seedRadicand G seed).2 ∧ ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (negative : Bool),
      ∀ i, (seedBoxes G seed negative i).Mem (U (X (seed i))) := by
  have hx := hG.2 (seed 0) (seed 1)
  have hy := hG.2 (seed 0) (seed 2)
  have hz := hG.2 (seed 1) (seed 2)
  let g := inner ℝ (X (seed 0)) (X (seed 1))
  let a := inner ℝ (X (seed 0)) (X (seed 2))
  let b := (inner ℝ (X (seed 1)) (X (seed 2))-g*a)/Real.sqrt (1-g^2)
  let r := 1-a^2-b^2
  change Mem _ g at hx
  change Mem _ a at hy
  change Mem _ (inner ℝ (X (seed 1)) (X (seed 2))) at hz
  have habs : |g| < 1 := hX.abs_inner_lt_one (hseed.ne (by decide : (0:Fin 3) ≠ 1))
  have hDpos : 0 < 1-g^2 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp habs
    have h := mul_pos (sub_pos.mpr hu) (show 0 < 1+g by linarith only [hl])
    linarith only [h]
  have haxis : Mem (seedAxis G seed) (Real.sqrt (1-g^2)) := by
    apply mem_rootInterval _ hDpos.le
    simpa only [parentDenominator,scalar,g,Rat.cast_one] using mem_subInterval (exact_mem 1) (mem_squareInterval hx)
  have hb : Mem (seedSecond G seed) b := mem_divInterval (mem_subInterval hz (mem_mulInterval hx hy)) haxis hden
  have hr : Mem (seedRadicand G seed) r := by
    simpa only [seedRadicand,scalar,r,a,Rat.cast_one] using
      mem_subInterval (mem_subInterval (exact_mem 1) (mem_squareInterval hy)) (mem_squareInterval hb)
  obtain ⟨U,h0,h1,hr0,negative,h2⟩ := exists_seed_coordinates_of_pair
    (X (seed 0)) (X (seed 1)) (X (seed 2)) (hX.1 _) (hX.1 _) (hX.1 _) habs
  have hroot := mem_rootInterval hr hr0
  have hsign : Mem (if negative then negInterval (rootInterval (seedRadicand G seed))
      else rootInterval (seedRadicand G seed)) (if negative then -Real.sqrt r else Real.sqrt r) := by
    cases negative
    · exact hroot
    · exact mem_negInterval hroot
  refine ⟨Rat.cast_nonneg.mp (hr0.trans hr.2),U,negative,?_⟩
  intro i
  have hzero : Mem (scalar 0) (0:ℝ) := by simpa only [scalar,Rat.cast_zero] using exact_mem (0:ℚ)
  have hone : Mem (scalar 1) (1:ℝ) := by simpa only [scalar,Rat.cast_one] using exact_mem (1:ℚ)
  fin_cases i
  · change (seedBoxes G seed negative 0).Mem (U (X (seed 0)))
    rw [h0]
    exact vector3_mem hone hzero hzero
  · change (seedBoxes G seed negative 1).Mem (U (X (seed 1)))
    rw [show U (X (seed 1)) = vector3 g (Real.sqrt (1-g^2)) 0 from h1]
    exact vector3_mem hx haxis hzero
  · change (seedBoxes G seed negative 2).Mem (U (X (seed 2)))
    rw [show U (X (seed 2)) = vector3 a b (if negative then -Real.sqrt r else Real.sqrt r) from h2]
    exact vector3_mem hy hb hsign

end LinePackings.CircleEnclosures
