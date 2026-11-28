module

public import LinePackings.Geometry.Circles.CircleCertificates
public import LinePackings.Arithmetic.ScaledGramReplay
public import LinePackings.Arithmetic.ScaledRoots
import Mathlib.Tactic.FinCases

/-! # Fixed-point seed boxes for circle reconstruction -/

@[expose] public section

namespace LinePackings.ScaledCircleSeed

open ScaledIntervals

abbrev SeedBoxes := Fin 3 → Fin 3 → Bounds

def SeedBoxes.decode (boxes : SeedBoxes) : Fin 3 → CircleEnclosures.VectorBox :=
  fun i j => interval (boxes i j)

/-- Build the three seed boxes using the original multiply-by-reciprocal
rounding and the selected sign of the third coordinate. -/
def seedBoxes {N : ℕ} (G : ScaledGramReplay.GridBox N) (seed : Fin 3 → Fin N)
    (negative : Bool) : Option SeedBoxes := do
  let g := G.entry (seed 0) (seed 1)
  let a := G.entry (seed 0) (seed 2)
  let q := G.entry (seed 1) (seed 2)
  let axis ← root (sub (point 1) (square g))
  if 0 < axis.1 then
    let b := ScaledGramReplay.quotient (sub q (mul g a)) axis
    let height ← root (sub (sub (point 1) (square a)) (square b))
    return ![![point 1, point 0, point 0], ![g, axis, point 0],
      ![a, b, if negative then neg height else height]]
  else none

theorem interval_quotient (a b : Bounds) :
    interval (ScaledGramReplay.quotient a b) =
      CircleEnclosures.divInterval (interval a) (interval b) := by
  simp only [ScaledGramReplay.quotient, interval_mul, interval_recip, CircleEnclosures.divInterval]

/-- Every accepted seed box has the same rational endpoints as the
reference seed box and a strictly positive lower bound for its divisor. -/
theorem decode_seedBoxes {N : ℕ} {G : ScaledGramReplay.GridBox N} {seed : Fin 3 → Fin N}
    {negative : Bool} {boxes : SeedBoxes} (h : seedBoxes G seed negative = some boxes) :
    0 < (CircleEnclosures.seedAxis G.decode seed).1 ∧
      boxes.decode = CircleEnclosures.seedBoxes G.decode seed negative := by
  unfold seedBoxes at h
  dsimp only at h
  obtain ⟨axis, ha, h⟩ := Option.bind_eq_some_iff.mp h
  have haxis : interval axis = CircleEnclosures.seedAxis G.decode seed := by
    rw [interval_root ha]
    simp only [interval_sub, interval_square, interval_point, Int.cast_one, CircleEnclosures.seedAxis,
      CircleEnclosures.parentDenominator, CircleEnclosures.scalar, ScaledGramReplay.GridBox.decode]
  split at h
  next hpos =>
    obtain ⟨height, hh, h⟩ := Option.bind_eq_some_iff.mp h
    have hsecond : interval (ScaledGramReplay.quotient
        (sub (G.entry (seed 1) (seed 2)) (mul (G.entry (seed 0) (seed 1)) (G.entry (seed 0) (seed 2))))
        axis) = CircleEnclosures.seedSecond G.decode seed := by
      simp only [interval_quotient, interval_sub, interval_mul, haxis,
        CircleEnclosures.seedSecond, ScaledGramReplay.GridBox.decode]
    have hheight : interval height = RationalBounds.rootInterval
        (CircleEnclosures.seedRadicand G.decode seed) := by
      rw [interval_root hh]
      simp only [interval_sub, interval_point, Int.cast_one, interval_square, hsecond,
        CircleEnclosures.seedRadicand, CircleEnclosures.scalar, ScaledGramReplay.GridBox.decode]
    have hsign : interval (if negative then neg height else height) =
        if negative then RationalBounds.negInterval (interval height) else interval height := by
      cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true, interval_neg]
    refine ⟨?_, ?_⟩
    · rw [← haxis]
      have hp : value 0 < value axis.1 := value_lt.mpr hpos
      simpa only [interval, value_zero] using hp
    · obtain rfl := Option.some.inj h
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [SeedBoxes.decode, CircleEnclosures.seedBoxes,
          CircleEnclosures.scalar, ScaledGramReplay.GridBox.decode,
          interval_point, haxis, hsecond, hheight, hsign]
  next => contradiction

/-- Both seeds are available for the existing geometric choice of gauge and
the sign of the third coordinate. -/
theorem exists_mem_seedBoxes {N : ℕ} {G : ScaledGramReplay.GridBox N}
    {X : Configuration 3 N} {c : ℝ} {seed : Fin 3 → Fin N} {positive negative : SeedBoxes}
    (hX : IsLinePacking X) (hG : G.decode.Mem X c) (hseed : Function.Injective seed)
    (hp : seedBoxes G seed false = some positive) (hn : seedBoxes G seed true = some negative) :
    ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (s : Bool),
      ∀ i, ((if s then negative else positive).decode i).Mem (U (X (seed i))) := by
  obtain ⟨hden, hpositive⟩ := decode_seedBoxes hp
  have hnegative := (decode_seedBoxes hn).2
  obtain ⟨_, U, sign, hboxes⟩ := CircleEnclosures.exists_mem_seedBoxes hX hG hseed hden
  refine ⟨U, sign, ?_⟩
  cases sign <;> simpa only [Bool.false_eq_true, ite_false, ite_true, hpositive, hnegative] using hboxes

/-- Continue the existing circle replay using the three decoded grid boxes. -/
def checkBranchTo {N : ℕ} (pattern : ScaledGramReplay.Pattern N)
    (next : CircleEnclosures.PackingBox N → Bool) (G : ScaledGramReplay.GridBox N)
    (seed : Fin 3 → Fin N) (boxes : SeedBoxes) : Bool :=
  let V := boxes.decode
  CircleEnclosures.continueWith (fun B₀ =>
    CircleEnclosures.continueWith (fun B₁ =>
      CircleEnclosures.continueWith next (B₁.insert pattern (seed 2) (V 2)))
      (B₀.insert pattern (seed 1) (V 1)))
    ((CircleEnclosures.PackingBox.empty G.decode).insert pattern (seed 0) (V 0))

/-- Check both fixed-point seed signs before continuing the leaf replay. -/
def checkSeedTo {N : ℕ} (pattern : ScaledGramReplay.Pattern N)
    (next : CircleEnclosures.PackingBox N → Bool) (G : ScaledGramReplay.GridBox N)
    (seed : Fin 3 → Fin N) : Bool :=
  if Function.Injective seed then
    match seedBoxes G seed false, seedBoxes G seed true with
    | some positive, some negative =>
      checkBranchTo pattern next G seed positive && checkBranchTo pattern next G seed negative
    | _, _ => false
  else false

theorem rational_check_of_checkSeedTo {N : ℕ} {pattern : ScaledGramReplay.Pattern N}
    {next : CircleEnclosures.PackingBox N → Bool} {G : ScaledGramReplay.GridBox N}
    {seed : Fin 3 → Fin N} (h : checkSeedTo pattern next G seed = true) :
    CircleEnclosures.checkSeedTo pattern next G.decode seed = true := by
  unfold checkSeedTo at h
  split at h
  next hseed =>
    cases hp : seedBoxes G seed false <;> cases hn : seedBoxes G seed true
    all_goals simp only [hp, hn, Bool.false_eq_true] at h
    rename_i positive negative
    obtain ⟨haxis, hp'⟩ := decode_seedBoxes hp
    have hn' := (decode_seedBoxes hn).2
    simp only [CircleEnclosures.checkSeedTo, hseed, haxis, and_self, ite_true]
    split
    · rfl
    · simpa only [checkBranchTo, hp', hn', CircleEnclosures.checkSeedBranchTo] using h
  next => contradiction

end LinePackings.ScaledCircleSeed
