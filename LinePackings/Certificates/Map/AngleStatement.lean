module

public import LinePackings.Certificates.Map.Statement
public import LinePackings.Certificates.Map.AngleKernel
public import Mathlib.Basic.Real.Basic

/-!
# The rule of the angle systems: the statement

`AngleSat P t a x` states that the numbers `a` and `x c` satisfy the angle system of the map `t` with the
parameters `P`. Here `a` stands for the angle `alpha` of a triangle and `x c` for the angle at the *corner* of the
dart `c`, between `c` and the dart that follows it in the rotation at its vertex, both in units of `π`. The rule
establishes for a map that no such numbers exist: `Infeasible P t` (`LinePackings.Certificates.Map.AngleSound`).

A *face* (`Face`) is a closed walk of at least three face steps on the cover without repetition. The step from the
dart `D` of the cover to `E` passes the corner `crn D E`: the dart of `E` if `E` lies on the sheet `0`, and the
reverse of the dart of `D` otherwise; `cornersOf f` lists the corners of a closed walk in its order. The two faces
of the cover over a face of the map have the same corners.

The angle inequalities give the following conditions for `AngleSat`.

* the angles at a vertex sum to `2`;
* Each corner of a triangle is `a`, and opposite corners of a quadrilateral agree.
* a corner of a face with at least four sides exceeds `a`; a corner of a face with at least five sides is less
  than `1`; a corner of a quadrilateral is less than `2 a`, and two consecutive corners exceed `3 a`;
* the bounds of `a`, and the secants of the faces, with the constants of `P`;
* the area of a face with at least five sides is positive: `k - 2 < Σ x`;
* the caps: `C (k - 2) ≤ D Σ x` for a face with at most five sides, or for every face if the map has `N` vertices;
* The condition `capAll` sums the bounds for all faces with at least six
  sides. For each such face, let `r` be the number of missing lines it
  contains and let `cap = C / D`. Summing
  `cap (k - 2) ≤ Σ x - 2 (cap - 1) r` over the faces and using
  `N - n ≤ Σ r` eliminates the counts of missing lines. The list `fs`
  contains every face with at least six sides.

The differences `C - D` and `N - n` in `capAll` use natural subtraction.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- The corner that the face step from `D` to `E` passes. -/
noncomputable def crn (D E : Nat) : Nat := if E / 288 = 0 then E % 288 else rev (D % 288)

/-- The corners of the steps of the walk `l` from the dart `D`. -/
noncomputable def cornersFrom : Nat → List Nat → List Nat
  | _, [] => []
  | D, E :: l => crn D E :: cornersFrom E l

/-- The corners of a closed walk, in its order; the first is the corner of the step from the last dart to the
first. -/
noncomputable def cornersOf (f : List Nat) : List Nat := cornersFrom (lastN f) f

/-- A face of the cover: a closed walk of at least three face steps without repetition. -/
def Face (t : Nat) (f : List Nat) : Prop := 3 ≤ f.length ∧ WalkFrom t (lastN f) f ∧ f.Nodup

/-- `x ≤ y`, and `x < y` for a strict row. -/
def Le (s : Bool) (x y : ℝ) : Prop := x ≤ y ∧ (s = true → x < y)

/-- The sum of the angles at the corners of a list. -/
def angSum (x : Nat → ℝ) (cs : List Nat) : ℝ := (cs.map x).sum

/-- The angle system of the map `t` with the parameters `P`, for the angle `a` of a triangle and the angles `x c`
at the corners. -/
structure AngleSat (P : Par) (t : Nat) (a : ℝ) (x : Nat → ℝ) : Prop where
  /-- The angles at a vertex sum to `2`; `l` lists the darts at the vertex `v`. -/
  vertex : ∀ (v : Nat) (l : List Nat), l ≠ [] → l.Nodup → (∀ d, d ∈ l ↔ Dart t d ∧ d / 24 = v) → angSum x l = 2
  /-- A corner of a triangle is `a`. -/
  tri : ∀ f, Face t f → f.length = 3 → ∀ c ∈ cornersOf f, x c = a
  /-- Opposite corners of a quadrilateral agree. -/
  opp : ∀ f, Face t f → ∀ c0 c1 c2 c3, cornersOf f = [c0, c1, c2, c3] → x c0 = x c2 ∧ x c1 = x c3
  /-- A corner of a face with at least four sides exceeds `a`. -/
  ge : ∀ f, Face t f → 4 ≤ f.length → ∀ c ∈ cornersOf f, a < x c
  /-- A corner of a face with at least five sides is less than `1`. -/
  lePi : ∀ f, Face t f → 5 ≤ f.length → ∀ c ∈ cornersOf f, x c < 1
  /-- A corner of a quadrilateral is less than `2 a`. -/
  le2 : ∀ f, Face t f → f.length = 4 → ∀ c ∈ cornersOf f, x c < 2 * a
  /-- Two consecutive corners of a quadrilateral exceed `3 a`. -/
  pair : ∀ f, Face t f → ∀ c0 c1 c2 c3, cornersOf f = [c0, c1, c2, c3] → 3 * a < x c0 + x c1
  /-- The lower bound of `a`. -/
  lo : Le P.strictA (P.loN : ℝ) (P.loD * a)
  /-- The upper bound of `a`. -/
  hi : Le P.strictA (P.hiD * a) (P.hiN : ℝ)
  /-- The second upper bound of `a`. -/
  hi2 : Le P.strictA (P.hi2D * a) (P.hi2N : ℝ)
  /-- The secants: `L Σ x + k In ≤ k S a + k Ip` for a face with `k` sides. -/
  sec : ∀ f, Face t f → ∀ e ∈ P.secs, e.k = f.length →
    Le e.strict (e.L * angSum x (cornersOf f) + f.length * e.In) (f.length * e.S * a + f.length * e.Ip)
  /-- The area of a face with at least five sides is positive. -/
  area : ∀ f, Face t f → 5 ≤ f.length → (f.length : ℝ) - 2 < angSum x (cornersOf f)
  /-- The caps of a face with at most five sides, and of every face if the map has `N` vertices. -/
  cap : ∀ f, Face t f → (f.length ≤ 5 ∨ nv t = P.N) →
    Le P.strictC (P.C * ((f.length : ℝ) - 2)) (P.D * angSum x (cornersOf f))
  /-- The caps of all faces with at least six sides, with the lines that are no vertices of the map. -/
  capAll : ∀ fs : List (List Nat), (∀ f ∈ fs, Face t f ∧ 6 ≤ f.length) → (fs.map cornersOf).flatten.Nodup →
    (∀ c, Dart t c → c ∈ (fs.map cornersOf).flatten ∨ ∃ g, Face t g ∧ g.length ≤ 5 ∧ c ∈ cornersOf g) →
    ((P.C * (fs.map fun f => f.length - 2).sum + 2 * (P.C - P.D) * (P.N - nv t) : Nat) : ℝ)
      ≤ P.D * angSum x (fs.map cornersOf).flatten

/-- The statement of the angle systems: no numbers satisfy the angle system of the map `t` with the parameters
`P`. -/
def Infeasible (P : Par) (t : Nat) : Prop := ¬ ∃ (a : ℝ) (x : Nat → ℝ), AngleSat P t a x

end LinePackings.Certificates.Map
