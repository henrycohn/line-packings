module

public import LinePackings.Certificates.Map.AngleStatement
public import LinePackings.Certificates.Angles.RowFilter

/-! # The geometric rows needed by a particular angle hint

An angle certificate has positive weights only on the rows it reads. The
predicate `allows kind k` records which polygon secants, cap inequalities and
excess inequalities are available. Other rows use the local contact angles.
The unrestricted system remains the mathematical statement for full tables.
-/

@[expose] public section
namespace LinePackings.Certificates.Map

structure AngleSatOn (P : Par) (t : Nat) (a : ℝ) (x : Nat → ℝ) (allows : Nat → Nat → Bool) : Prop where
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
    allows 8 f.length = true → Le e.strict (e.L * angSum x (cornersOf f) + f.length * e.In) (f.length * e.S * a + f.length * e.Ip)
  /-- The area of a face with at least five sides is positive. -/
  area : ∀ f, Face t f → 5 ≤ f.length → allows 14 f.length = true → (f.length : ℝ) - 2 < angSum x (cornersOf f)
  /-- The caps of a face with at most five sides, and of every face if the map has `N` vertices. -/
  cap : ∀ f, Face t f → (f.length ≤ 5 ∨ nv t = P.N) →
    allows 13 f.length = true → Le P.strictC (P.C * ((f.length : ℝ) - 2)) (P.D * angSum x (cornersOf f))
  /-- The caps of all faces with at least six sides, with the lines that are no vertices of the map. -/
  capAll : allows 15 0 = true → ∀ fs : List (List Nat), (∀ f ∈ fs, Face t f ∧ 6 ≤ f.length) → (fs.map cornersOf).flatten.Nodup →
    (∀ c, Dart t c → c ∈ (fs.map cornersOf).flatten ∨ ∃ g, Face t g ∧ g.length ≤ 5 ∧ c ∈ cornersOf g) →
    ((P.C * (fs.map fun f => f.length - 2).sum + 2 * (P.C - P.D) * (P.N - nv t) : Nat) : ℝ)
      ≤ P.D * angSum x (fs.map cornersOf).flatten

theorem AngleSat.onRows {P : Par} {t : Nat} {a : ℝ} {x : Nat → ℝ}
    (h : AngleSat P t a x) (allows : Nat → Nat → Bool) : AngleSatOn P t a x allows :=
  ⟨h.vertex, h.tri, h.opp, h.ge, h.lePi, h.le2, h.pair, h.lo, h.hi, h.hi2,
    fun f hf e he hk _ => h.sec f hf e he hk, fun f hf hk _ => h.area f hf hk,
    fun f hf hk _ => h.cap f hf hk, fun _ => h.capAll⟩

end LinePackings.Certificates.Map
