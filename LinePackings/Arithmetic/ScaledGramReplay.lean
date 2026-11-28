module

public import LinePackings.Geometry.Gram.GramCertificates
public import LinePackings.Arithmetic.ScaledIntervals

/-! # Fixed-point replay of signed four-cycle certificates

The integer checker accepts certificates in the existing format. Every accepted
trace also passes the rational checker on the decoded box.
-/

@[expose] public section

namespace LinePackings.ScaledGramReplay

open GramCertificates ScaledIntervals

variable {N : ℕ}
abbrev Pattern (N : ℕ) := Fin N → Fin N → Option Bool

structure GridBox (N : ℕ) where
  coherence : Bounds
  entry : Fin N → Fin N → Bounds

def GridBox.decode (B : GridBox N) : Box N :=
  ⟨interval B.coherence, fun i j => interval (B.entry i j)⟩

def signed (s : Bool) (I : Bounds) : Bounds := if s then neg I else I

private theorem decode_signed (s : Bool) (I : Bounds) :
    interval (signed s I) = signedInterval s (interval I) := by
  cases s <;> simp [signed, signedInterval, interval_neg]

def initialBox (p : Pattern N) (I : Bounds) : GridBox N :=
  ⟨I, fun i j => if i = j then ScaledIntervals.point 1 else match p i j with
    | none => (-I.2, I.2)
    | some s => signed s I⟩

private theorem decode_initial (p : Pattern N) (I : Bounds) :
    (initialBox p I).decode = initial p (interval I) := by
  unfold GridBox.decode initialBox initial
  congr 1
  funext i j
  by_cases h : i = j
  · simp [h, interval_point, GramCertificates.point]
  · simp only [h, ↓reduceIte]
    cases p i j with
    | none => simp only [interval, value_neg]
    | some s => exact decode_signed s I

inductive Outcome (N : ℕ) where
  | invalid
  | excluded
  | refined (B : GridBox N)

def Outcome.decode : Outcome N → Result N
  | .invalid => .invalid
  | .excluded => .excluded
  | .refined B => .refined B.decode

def tightenBox (B : GridBox N) (i j : Fin N) (I : Bounds) : Outcome N :=
  let J := inter (B.entry i j) I
  if J.2 < J.1 then .excluded else .refined
    {B with entry := fun s t => if (s = i ∧ t = j) ∨ (s = j ∧ t = i) then J else B.entry s t}

private theorem decode_tighten (B : GridBox N) (i j : Fin N) (I : Bounds) :
    (tightenBox B i j I).decode = tighten B.decode i j (interval I) := by
  have hw (J : Bounds) : (interval J).2 < (interval J).1 ↔ J.2 < J.1 := value_lt
  simp only [tightenBox, tighten, GridBox.decode, ← interval_inter, hw]
  split
  · rfl
  · simp only [Outcome.decode, GridBox.decode, Result.refined.injEq, Box.mk.injEq, true_and]
    funext s t
    split <;> rfl

def lifted (B : GridBox N) (q : SignedFourCycle N) (i j : Fin 4) : Bounds :=
  signed (q.sheet i) (signed (q.sheet j) (B.entry (q.label i) (q.label j)))

def against (B : GridBox N) (q : SignedFourCycle N) (k : Fin N) (i : Fin 4) : Bounds :=
  signed (q.sheet i) (B.entry (q.label i) k)

def quotient (I J : Bounds) : Bounds := mul I (recip J)

private theorem decode_lifted (B : GridBox N) (q : SignedFourCycle N) (i j : Fin 4) :
    interval (lifted B q i j) = liftedEntry B.decode q i j := by
  simp only [lifted, liftedEntry, decode_signed, GridBox.decode]

private theorem decode_against (B : GridBox N) (q : SignedFourCycle N) (k : Fin N) (i : Fin 4) :
    interval (against B q k i) = testEntry B.decode q k i := by
  simp only [against, testEntry, decode_signed, GridBox.decode]

private theorem decode_quotient (I J : Bounds) :
    interval (quotient I J) = mulQuotient (interval I) (interval J) := by
  simp only [quotient, mulQuotient, interval_mul, interval_recip]

def step (p : Pattern N) (B : GridBox N) : Action N → Outcome N
  | .positiveDiagonal q =>
    let d := add (ScaledIntervals.point 1) (lifted B q 1 3)
    if q.Matches p false ∧ 0 < d.1 then
      let x := sub (quotient (mul (ScaledIntervals.point 4) (square B.coherence)) d) (ScaledIntervals.point 1)
      tightenBox B (q.label 0) (q.label 2) (signed (q.sheet 2) (signed (q.sheet 0) x))
    else .invalid
  | .negativeDiagonal q =>
    if q.Matches p true then
      let r := (sub (ScaledIntervals.point 1) (mul (ScaledIntervals.point 2) (square B.coherence))).2
      tightenBox B (q.label 0) (q.label 2) (-r,r)
    else .invalid
  | .negativeDeterminant q =>
    if q.Matches p true then
      let one := ScaledIntervals.point 1
      let c₂ := square B.coherence
      let x := sub one (square (lifted B q 0 2))
      let y := sub one (square (lifted B q 1 3))
      let I := sub (mul x y) (mul (mul (ScaledIntervals.point 4) c₂) (sub one c₂))
      if I.2 < 0 ∨ 0 < I.1 then .excluded else .refined B
    else .invalid
  | .reflection q k =>
    let d := add (ScaledIntervals.point 1) (lifted B q 0 2)
    if q.Matches p false ∧ 0 < d.1 then
      let f := quotient (mul (ScaledIntervals.point 2) B.coherence) d
      let x := sub (mul f (add (against B q k 0) (against B q k 2))) (against B q k 3)
      tightenBox B (q.label 1) k (signed (q.sheet 1) x)
    else .invalid

private theorem decode_positive (I : Bounds) : 0 < (interval I).1 ↔ 0 < I.1 := by
  change 0 < value I.1 ↔ _
  rw [← value_zero, value_lt]

private theorem decode_negative (I : Bounds) : (interval I).2 < 0 ↔ I.2 < 0 := by
  change value I.2 < 0 ↔ _
  rw [← value_zero, value_lt]

private theorem decode_symmetric (I : Bounds) :
    (-(interval I).2, (interval I).2) = interval (-I.2, I.2) := by
  simp only [interval, value_neg]

private theorem decode_point (n : ℤ) :
    interval (ScaledIntervals.point n) = GramCertificates.point (n : ℚ) := interval_point n

private theorem decode_step (p : Pattern N) (B : GridBox N) (a : Action N) :
    (step p B a).decode = a.apply p B.decode := by
  have h₁ := decode_point 1
  have h₂ := decode_point 2
  have h₄ := decode_point 4
  norm_num only [Int.cast_one, Int.cast_ofNat] at h₁ h₂ h₄
  have hc : B.decode.coherence = interval B.coherence := rfl
  cases a <;>
    simp only [step, Action.apply, diagonalDenominator, positiveDiagonalEnclosure,
      negativeDiagonalEnclosure, negativeDeterminantEnclosure, reflectionDenominator,
      reflectionEnclosure, hc, ← h₁, ← h₂, ← h₄, ← decode_lifted, ← decode_against,
      ← interval_add, ← interval_sub, ← interval_square, ← interval_mul, ← decode_quotient,
      ← decode_signed, decode_symmetric, decode_positive, decode_negative, ← decode_tighten]
  all_goals split <;> (try split) <;> rfl

def replay (p : Pattern N) : List (Action N) → GridBox N → Bool
  | [], _ => false
  | a :: rest, B => match step p B a with
    | .invalid => false
    | .excluded => true
    | .refined next => replay p rest next

private theorem replay_eq (p : Pattern N) (B : GridBox N) (actions : List (Action N)) :
    replay p actions B = GramCertificates.replay p actions B.decode := by
  induction actions generalizing B with
  | nil => rfl
  | cons a rest ih =>
    simp only [replay, GramCertificates.replay, ← decode_step]
    cases step p B a with
    | invalid | excluded => rfl
    | refined next => exact ih next

/-- Reuse the rational certificate's splits only when they lie exactly on the grid. -/
def check (p : Pattern N) : Certificate N → Bounds → Bool
  | .leaf actions, I => replay p actions (initialBox p I)
  | .split m l r, I =>
    let k := ⌊m * RationalBounds.dyadicScale⌋
    (decide (value k = m ∧ I.1 ≤ k ∧ k ≤ I.2) && check p l (I.1,k)) && check p r (k,I.2)

theorem rational_check_of_check {p : Pattern N} {cert : Certificate N} {I : Bounds}
    (h : check p cert I = true) : cert.check p (interval I) = true := by
  induction cert generalizing I with
  | leaf actions =>
    simpa only [check, replay_eq, decode_initial, Certificate.check] using h
  | split m l r ihl ihr =>
    simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm, hlo, hhi⟩, hl⟩, hr⟩ := h
    simp only [Certificate.check, Bool.and_eq_true_iff, decide_eq_true_eq]
    rw [← hm]
    exact ⟨⟨⟨value_le.mpr hlo, value_le.mpr hhi⟩, ihl hl⟩, ihr hr⟩

end LinePackings.ScaledGramReplay
