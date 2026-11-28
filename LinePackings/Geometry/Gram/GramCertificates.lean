module

public import LinePackings.Geometry.CheckedFourCycles
public import LinePackings.Arithmetic.DyadicBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Scalar exclusion certificates on complete signed contact matrices

Each instruction validates its signed four-cycle before updating a Gram
entry. An empty interval or a determinant enclosure omitting zero closes
a branch. A failed hypothesis, failed division guard or missing branch
cannot close a certificate.
-/

@[expose] public section

namespace LinePackings.GramCertificates

open RationalBounds

variable {N : ℕ}

def point (a : ℚ) : Interval := (a,a)

def signedInterval (negative : Bool) (I : Interval) : Interval :=
  if negative then negInterval I else I

theorem mem_signedInterval (negative : Bool) {I : Interval} {x : ℝ} (hx : Mem I x) :
    Mem (signedInterval negative I) (signValue negative*x) := by
  cases negative
  · simpa [signedInterval,signValue] using hx
  · simpa [signedInterval,signValue] using mem_negInterval hx

private theorem mem_unsigned_of_signedInterval (negative : Bool) {I : Interval} {x : ℝ}
    (hx : Mem I (signValue negative*x)) : Mem (signedInterval negative I) x := by
  cases negative
  · simpa [signedInterval,signValue] using hx
  · simpa [signedInterval,signValue] using mem_negInterval hx

structure Box (N : ℕ) where
  coherence : Interval
  entry : Fin N → Fin N → Interval

def Box.Mem (B : Box N) (X : Configuration 3 N) (c : ℝ) : Prop :=
  RationalBounds.Mem B.coherence c ∧ ∀ i j, RationalBounds.Mem (B.entry i j) (gram X i j)

def initial (pattern : Fin N → Fin N → Option Bool) (I : Interval) : Box N :=
  ⟨I,fun i j => if i = j then point 1 else match pattern i j with
     | none => (-I.2,I.2)
     | some sign => signedInterval sign I⟩

theorem mem_initial {pattern : Fin N → Fin N → Option Bool} {I : Interval}
    {X : Configuration 3 N} {c : ℝ} (hunit : ∀ i, ‖X i‖ = 1)
    (hreal : RealizesSignedGraph X c pattern) (hc : Mem I c) : (initial pattern I).Mem X c := by
  refine ⟨hc,?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [initial,ite_true,gram,Matrix.gram_apply,real_inner_self_eq_norm_sq,hunit,one_pow]
    simpa only [Rat.cast_one,point] using exact_mem (1:ℚ)
  · have he := hreal i j hij
    cases h : pattern i j with
    | none =>
      rw [h] at he
      have hbound := abs_le.mp ((show |gram X i j| < c from he).le.trans hc.2)
      simpa only [initial,ite_eq_right hij,h,Mem,Rat.cast_neg] using hbound
    | some sign =>
      rw [h] at he
      simp only [initial,ite_eq_right hij,h]
      have hi := mem_signedInterval sign hc
      cases sign
      · change gram X i j = c at he
        simpa only [he,signValue,ite_false,Bool.false_eq_true,one_mul] using hi
      · change gram X i j = -c at he
        simpa only [he,signValue,ite_true,neg_one_mul] using hi

def liftedEntry (B : Box N) (q : SignedFourCycle N) (i j : Fin 4) : Interval :=
  signedInterval (q.sheet i) (signedInterval (q.sheet j) (B.entry (q.label i) (q.label j)))

def testEntry (B : Box N) (q : SignedFourCycle N) (k : Fin N) (i : Fin 4) : Interval :=
  signedInterval (q.sheet i) (B.entry (q.label i) k)

theorem mem_liftedEntry {B : Box N} {X : Configuration 3 N} {c : ℝ} (h : B.Mem X c)
    (q : SignedFourCycle N) (i j : Fin 4) : Mem (liftedEntry B q i j) (inner ℝ (q.lifts X i) (q.lifts X j)) := by
  rw [q.inner_lifts,mul_assoc]
  exact mem_signedInterval _ (mem_signedInterval _ (h.2 _ _))

private theorem mem_testEntry {B : Box N} {X : Configuration 3 N} {c : ℝ} (h : B.Mem X c)
    (q : SignedFourCycle N) (k : Fin N) (i : Fin 4) :
    Mem (testEntry B q k i) (inner ℝ (q.lifts X i) (X k)) := by
  rw [q.inner_lift_test]
  exact mem_signedInterval _ (h.2 _ _)

def mulQuotient (I J : Interval) : Interval := mulInterval I (reciprocalInterval J)

private theorem mem_mulQuotient {I J : Interval} {x y : ℝ} (hx : Mem I x) (hy : Mem J y)
    (h : 0 < J.1) : Mem (mulQuotient I J) (x/y) := by
  simpa only [mulQuotient,div_eq_mul_inv,one_mul] using mem_mulInterval hx (mem_reciprocalInterval hy h)

private theorem denom_ne_zero {I : Interval} {x : ℝ} (hx : Mem I x) (h : 0 < I.1) : x ≠ 0 :=
  (lt_of_lt_of_le (Rat.cast_pos.mpr h) hx.1).ne'

def diagonalDenominator (B : Box N) (q : SignedFourCycle N) : Interval :=
  addInterval (point 1) (liftedEntry B q 1 3)

-- The relation is solved for the diagonal of the even-numbered vertices.
def positiveDiagonalEnclosure (B : Box N) (q : SignedFourCycle N) : Interval :=
  let signed := subInterval (mulQuotient (mulInterval (point 4) (squareInterval B.coherence))
    (diagonalDenominator B q)) (point 1)
  signedInterval (q.sheet 2) (signedInterval (q.sheet 0) signed)

private theorem mem_positiveDiagonalEnclosure {B : Box N} {X : Configuration 3 N} {c : ℝ}
    (hB : B.Mem X c) (hX : IsLinePacking X) {pattern : Fin N → Fin N → Option Bool}
    (hreal : RealizesSignedGraph X c pattern) {q : SignedFourCycle N}
    (hq : q.Matches pattern false) (hden : 0 < (diagonalDenominator B q).1) :
    Mem (positiveDiagonalEnclosure B q) (gram X (q.label 0) (q.label 2)) := by
  have hy : Mem (diagonalDenominator B q) (1+inner ℝ (q.lifts X 1) (q.lifts X 3)) := by
    simpa only [diagonalDenominator,point,Rat.cast_one] using
      mem_addInterval (exact_mem 1) (mem_liftedEntry hB q 1 3)
  have hx := mem_subInterval (mem_mulQuotient
    (mem_mulInterval (exact_mem 4) (mem_squareInterval hB.1)) hy hden) (exact_mem 1)
  simp only [Rat.cast_ofNat,Rat.cast_one] at hx
  have hquot := (eq_div_iff (denom_ne_zero hy hden)).mpr (hq.positive_diagonal hX hreal)
  have heq : 4*c^2 / (1+inner ℝ (q.lifts X 1) (q.lifts X 3)) - 1 =
      inner ℝ (q.lifts X 0) (q.lifts X 2) := by
    rw [← hquot]
    ring
  rw [heq,q.inner_lifts,mul_assoc] at hx
  exact mem_unsigned_of_signedInterval (q.sheet 2) (mem_unsigned_of_signedInterval (q.sheet 0) hx)

def negativeDiagonalEnclosure (B : Box N) : Interval :=
  let radius := subInterval (point 1) (mulInterval (point 2) (squareInterval B.coherence))
  (-radius.2,radius.2)

private theorem mem_negativeDiagonalEnclosure {B : Box N} {X : Configuration 3 N} {c : ℝ}
    (hB : B.Mem X c) (hX : IsLinePacking X) {pattern : Fin N → Fin N → Option Bool}
    (hreal : RealizesSignedGraph X c pattern) {q : SignedFourCycle N} (hq : q.Matches pattern true) :
    Mem (negativeDiagonalEnclosure B) (gram X (q.label 0) (q.label 2)) := by
  have h := (hq.negative_diagonal_bounds hX.1 hreal).1
  rw [q.inner_lifts,abs_mul,abs_mul] at h
  have habs (b : Bool) : |signValue b| = 1 := by cases b <;> simp [signValue]
  rw [habs,habs,one_mul,one_mul] at h
  have hmem := mem_subInterval (exact_mem 1) (mem_mulInterval (exact_mem 2) (mem_squareInterval hB.1))
  have hle := h.trans (by simpa only [Rat.cast_one,Rat.cast_ofNat] using hmem.2)
  simpa only [negativeDiagonalEnclosure,point,Mem,Rat.cast_neg] using abs_le.mp hle

def negativeDeterminantEnclosure (B : Box N) (q : SignedFourCycle N) : Interval :=
  let x := squareInterval (liftedEntry B q 0 2)
  let y := squareInterval (liftedEntry B q 1 3)
  let c2 := squareInterval B.coherence
  subInterval (mulInterval (subInterval (point 1) x) (subInterval (point 1) y))
    (mulInterval (mulInterval (point 4) c2) (subInterval (point 1) c2))

private theorem mem_negativeDeterminant {B : Box N} {X : Configuration 3 N} {c : ℝ}
    (hB : B.Mem X c) (hX : IsLinePacking X) {pattern : Fin N → Fin N → Option Bool}
    (hreal : RealizesSignedGraph X c pattern) {q : SignedFourCycle N} (hq : q.Matches pattern true) :
    Mem (negativeDeterminantEnclosure B q) 0 := by
  have hx := mem_squareInterval (mem_liftedEntry hB q 0 2)
  have hy := mem_squareInterval (mem_liftedEntry hB q 1 3)
  have hc := mem_squareInterval hB.1
  have h := mem_subInterval (mem_mulInterval (mem_subInterval (exact_mem 1) hx)
    (mem_subInterval (exact_mem 1) hy))
    (mem_mulInterval (mem_mulInterval (exact_mem 4) hc) (mem_subInterval (exact_mem 1) hc))
  simpa only [negativeDeterminantEnclosure,point,Rat.cast_one,Rat.cast_ofNat,
    hq.negative_diagonal hX.1 hreal,sub_self] using h

def reflectionDenominator (B : Box N) (q : SignedFourCycle N) : Interval :=
  addInterval (point 1) (liftedEntry B q 0 2)

def reflectionEnclosure (B : Box N) (q : SignedFourCycle N) (k : Fin N) : Interval :=
  let factor := mulQuotient (mulInterval (point 2) B.coherence) (reflectionDenominator B q)
  let signed := subInterval (mulInterval factor (addInterval (testEntry B q k 0) (testEntry B q k 2)))
    (testEntry B q k 3)
  signedInterval (q.sheet 1) signed

private theorem mem_reflectionEnclosure {B : Box N} {X : Configuration 3 N} {c : ℝ}
    (hB : B.Mem X c) (hX : IsLinePacking X) {pattern : Fin N → Fin N → Option Bool}
    (hreal : RealizesSignedGraph X c pattern) {q : SignedFourCycle N}
    (hq : q.Matches pattern false) (hden : 0 < (reflectionDenominator B q).1) (k : Fin N) :
    Mem (reflectionEnclosure B q k) (gram X (q.label 1) k) := by
  let g := inner ℝ (q.lifts X 0) (q.lifts X 2)
  let t (i : Fin 4) := inner ℝ (q.lifts X i) (X k)
  have hd : Mem (reflectionDenominator B q) (1+g) := by
    simpa only [reflectionDenominator,point,g,Rat.cast_one] using
      mem_addInterval (exact_mem 1) (mem_liftedEntry hB q 0 2)
  have ht (i : Fin 4) : Mem (testEntry B q k i) (t i) := mem_testEntry hB q k i
  have h := mem_subInterval (mem_mulInterval (mem_mulQuotient
    (mem_mulInterval (exact_mem 2) hB.1) hd hden) (mem_addInterval (ht 0) (ht 2))) (ht 3)
  have hrel : (1+g)*(t 1+t 3) = (2*c)*(t 0+t 2) := hq.reflection_inner hX hreal k
  have hquot : t 1+t 3 = ((2:ℝ)*c*(t 0+t 2))/(1+g) := by
    apply (eq_div_iff (denom_ne_zero hd hden)).mpr
    rw [mul_comm (t 1+t 3)]
    exact hrel
  have heq : ((2:ℝ)*c)/(1+g)*(t 0+t 2)-t 3 = t 1 := by
    rw [div_mul_eq_mul_div,← hquot]
    ring
  rw [Rat.cast_ofNat,heq] at h
  change Mem _ (inner ℝ (q.lifts X 1) (X k)) at h
  rw [q.inner_lift_test] at h
  exact mem_unsigned_of_signedInterval _ h

inductive Action (N : ℕ) where
  | positiveDiagonal (cycle : SignedFourCycle N)
  | negativeDiagonal (cycle : SignedFourCycle N)
  | negativeDeterminant (cycle : SignedFourCycle N)
  | reflection (cycle : SignedFourCycle N) (k : Fin N)

inductive Result (N : ℕ) where
  | invalid
  | excluded
  | refined (box : Box N)

def tighten (B : Box N) (i j : Fin N) (I : Interval) : Result N :=
  let J := intersectInterval (B.entry i j) I
  if J.2 < J.1 then .excluded else .refined
    {B with entry := fun u v => if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then J else B.entry u v}

def Result.Sound (result : Result N) (X : Configuration 3 N) (c : ℝ) : Prop :=
  match result with
  | invalid => True
  | excluded => False
  | refined B => B.Mem X c

theorem tighten_sound {B : Box N} {X : Configuration 3 N} {c : ℝ} (hB : B.Mem X c)
    {I : Interval} {i j : Fin N} (hnew : Mem I (gram X i j)) : (tighten B i j I).Sound X c := by
  have h := mem_intersectInterval (hB.2 i j) hnew
  simp only [tighten]
  split
  · rename_i hbad
    exact not_mem_of_width_neg hbad h
  · refine ⟨hB.1,?_⟩
    intro u v
    dsimp only
    split
    · rename_i huv
      rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h
      · simpa only [gram,Matrix.gram_apply,real_inner_comm (X u) (X v)] using h
    · exact hB.2 u v

def Action.apply (action : Action N) (pattern : Fin N → Fin N → Option Bool) (B : Box N) : Result N :=
  match action with
  | .positiveDiagonal q =>
    if q.Matches pattern false ∧ 0 < (diagonalDenominator B q).1 then
      tighten B (q.label 0) (q.label 2) (positiveDiagonalEnclosure B q)
    else .invalid
  | .negativeDiagonal q =>
    if q.Matches pattern true then tighten B (q.label 0) (q.label 2) (negativeDiagonalEnclosure B)
    else .invalid
  | .negativeDeterminant q =>
    if q.Matches pattern true then
      let I := negativeDeterminantEnclosure B q
      if I.2 < 0 ∨ 0 < I.1 then .excluded else .refined B
    else .invalid
  | .reflection q k =>
    if q.Matches pattern false ∧ 0 < (reflectionDenominator B q).1 then
      tighten B (q.label 1) k (reflectionEnclosure B q k)
    else .invalid

theorem Action.sound (action : Action N) {pattern : Fin N → Fin N → Option Bool}
    {X : Configuration 3 N} {c : ℝ} {B : Box N}
    (hX : IsLinePacking X) (hreal : RealizesSignedGraph X c pattern) (hB : B.Mem X c) :
    (action.apply pattern B).Sound X c := by
  cases action with
  | positiveDiagonal q =>
    simp only [Action.apply]
    split
    · rename_i h
      exact tighten_sound hB (mem_positiveDiagonalEnclosure hB hX hreal h.1 h.2)
    · trivial
  | negativeDiagonal q =>
    simp only [Action.apply]
    split
    · rename_i h
      exact tighten_sound hB (mem_negativeDiagonalEnclosure hB hX hreal h)
    · trivial
  | negativeDeterminant q =>
    simp only [Action.apply]
    split
    · rename_i h
      have hm := mem_negativeDeterminant hB hX hreal h
      split
      · rename_i hbad
        rcases hbad with hlo | hhi
        · exact (not_le_of_gt (by exact_mod_cast hlo : ((negativeDeterminantEnclosure B q).2 : ℝ) < 0)) hm.2
        · exact (not_le_of_gt (Rat.cast_pos.mpr hhi)) hm.1
      · exact hB
    · trivial
  | reflection q k =>
    simp only [Action.apply]
    split
    · rename_i h
      exact tighten_sound hB (mem_reflectionEnclosure hB hX hreal h.1 h.2 k)
    · trivial

def replay (pattern : Fin N → Fin N → Option Bool) : List (Action N) → Box N → Bool
  | [], _ => false
  | action :: rest, B => match action.apply pattern B with
    | .invalid => false
    | .excluded => true
    | .refined B' => replay pattern rest B'

theorem false_of_replay {pattern : Fin N → Fin N → Option Bool} {X : Configuration 3 N} {c : ℝ}
    {actions : List (Action N)} {B : Box N} (hX : IsLinePacking X)
    (hreal : RealizesSignedGraph X c pattern) (hB : B.Mem X c)
    (hcheck : replay pattern actions B = true) : False := by
  induction actions generalizing B with
  | nil => exact Bool.false_ne_true hcheck
  | cons action rest ih =>
    have h := action.sound hX hreal hB
    cases hstep : action.apply pattern B with
    | invalid => simp only [replay,hstep,Bool.false_eq_true] at hcheck
    | excluded => simp only [hstep,Result.Sound] at h
    | refined B' =>
      exact ih (by simpa only [hstep,Result.Sound] using h)
        (by simpa only [replay,hstep] using hcheck)

inductive Certificate (N : ℕ) where
  | leaf (actions : List (Action N))
  | split (mid : ℚ) (left right : Certificate N)

def Certificate.check (pattern : Fin N → Fin N → Option Bool) : Certificate N → Interval → Bool
  | .leaf actions, I => replay pattern actions (initial pattern I)
  | .split mid left right, I =>
    (decide (I.1 ≤ mid ∧ mid ≤ I.2) && check pattern left (I.1,mid)) && check pattern right (mid,I.2)

theorem Certificate.false_of_check {pattern : Fin N → Fin N → Option Bool}
    {X : Configuration 3 N} {c : ℝ} {I : Interval} {cert : Certificate N}
    (hX : IsLinePacking X) (hreal : RealizesSignedGraph X c pattern) (hI : Mem I c)
    (hcheck : cert.check pattern I = true) : False := by
  induction cert generalizing I with
  | leaf actions => exact false_of_replay hX hreal (mem_initial hX.1 hreal hI) hcheck
  | split mid left right ihl ihr =>
    simp only [Certificate.check,Bool.and_eq_true_iff] at hcheck
    rcases le_total c (mid : ℝ) with h | h
    · exact ihl (I := (I.1,mid)) ⟨hI.1,h⟩ hcheck.1.2
    · exact ihr (I := (mid,I.2)) ⟨h,hI.2⟩ hcheck.2

end LinePackings.GramCertificates
