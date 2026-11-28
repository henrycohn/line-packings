module

public import LinePackings.Certificates.Map.OrientStatement
public import LinePackings.Certificates.Map.GramKernel
public import Mathlib.Basic.Real.Basic

/-!
# Trees for inner products: the statement

`GramSat P t c g` states that the numbers `c` and `g i j` satisfy the system of the map `t` for inner products.
Here `c` stands for the coherence of a configuration and `g i j`, for vertices `i < j`, for the inner product of
the vectors of the two vertices; `gg g i j` is the inner product of two vertices in any order, with `1` for
`i = j`. The rule establishes for a map that no such numbers exist: `GramInfeasible P t`
(`LinePackings.Certificates.Map.GramSound`).

The map determines the following constraints. The dart sign `sgnR` is
`1` on positive edges and `-1` on negative edges.

* `c` lies in the range of the parameters `P`, and `|g i j| ≤ c`.
* *Edges*: `g = ± c` for the two ends of a dart, with the sign of the dart.
* *Fans*: let `a` be a dart, and let `1 ≤ j ≤ 4` consecutive steps in its star have all the signed
  spoke and rim edges of a chain of contact triangles. Then the ends of `a` and of `nxt^j a` have
  the inner product `± fanF j c`, with the product of the signs of the two darts. The functions are
  `f_1 = c`, `f_2 = (4c² - c - 1)/(c + 1)`, `f_3 = c (9c² - 2c - 3)/(c + 1)²` and
  `f_4 = (16c⁴ - 7c³ - 5c² + 3c + 1)/(c + 1)³`.
* *Sectors*: for a dart `a` and `1 ≤ m < deg`, with `j = min(m, deg - m)` and `o = deg - j ≤ 4`, the inner product
  of the ends of `a` and of `nxt^m a`, times the product of the signs, lies between `lowerF o c` and `fanF j c`;
  `lowerF o` is `f_o` for `o ≥ 3` and `2c² - 1` otherwise.
* *Positive quadrilaterals* (`PosQuad`): darts `a` from `v` to `u` and `b` from `v` to `w`, and a further vertex
  `tt` that is joined to `u` and to `w` with the signs of `a` and `b`, both changed by the flip `fl`. Then
  `(1 ± g_uw)(1 ± g_v,tt) = 4c²`, with the product of the signs of `a` and `b` and with the sign of the flip, and
  for every vertex `k` the reflection `(1 ± g_uw)(g_vk ± g_tt,k) = 2c (± g_uk ± g_wk)`.
* *Minors*: `1 + 2 g_ij g_ik g_jk - g_ij² - g_ik² - g_jk² ≥ 0` for three vertices.

The geometric proof in `LinePackings.Certificates.Geometry.GramRealization` establishes these conditions
for the actual unit representatives of a selected packing whose signed rotation matches the packed row.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- `1` for an even and `-1` for an odd number: the sign of a dart, or of a sum of darts. -/
noncomputable def sgnR (s : Nat) : ℝ := if s % 2 = 0 then 1 else -1

/-- The inner product of the vertices `i` and `j`: `1` for `i = j`, and `g` at the pair in increasing order. -/
noncomputable def gg (g : Nat → Nat → ℝ) (i j : Nat) : ℝ := if i = j then 1 else if i < j then g i j else g j i

theorem sgnR_sq (s : Nat) : sgnR s * sgnR s = 1 := by
  unfold sgnR
  split <;> simp

/-- A number is its product with a sign, times the sign. -/
theorem sgn_cancel (s : Nat) (x : ℝ) : sgnR s * (sgnR s * x) = x := by
  rw [← mul_assoc, sgnR_sq, one_mul]

theorem gg_self (g : Nat → Nat → ℝ) (i : Nat) : gg g i i = 1 := ite_eq_left rfl

theorem gg_lt (g : Nat → Nat → ℝ) {i j : Nat} (h : i < j) : gg g i j = g i j := by
  unfold gg
  rw [ite_eq_right (Nat.ne_of_lt h), ite_eq_left h]

theorem gg_comm (g : Nat → Nat → ℝ) (i j : Nat) : gg g i j = gg g j i := by
  unfold gg
  rcases Nat.lt_trichotomy i j with h | h | h
  · rw [ite_eq_right (Nat.ne_of_lt h), ite_eq_left h, ite_eq_right (Nat.ne_of_gt h), ite_eq_right (Nat.lt_asymm h)]
  · subst h; rfl
  · rw [ite_eq_right (Nat.ne_of_gt h), ite_eq_right (Nat.lt_asymm h), ite_eq_right (Nat.ne_of_lt h), ite_eq_left h]

theorem sgnR_add (a b : Nat) : sgnR (a + b) = sgnR a * sgnR b := by
  unfold sgnR
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

theorem sgnR_congr {m n : Nat} (h : m % 2 = n % 2) : sgnR m = sgnR n := by
  unfold sgnR
  rw [h]

theorem sgnR_cases (s : Nat) : sgnR s = 1 ∨ sgnR s = -1 := by
  unfold sgnR; split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The inner product across a fan of `j` triangles of side `c`. -/
noncomputable def fanF (j : Nat) (c : ℝ) : ℝ :=
  if j = 1 then c
  else if j = 2 then (4 * c ^ 2 - c - 1) / (c + 1)
  else if j = 3 then c * (9 * c ^ 2 - 2 * c - 3) / (c + 1) ^ 2
  else (16 * c ^ 4 - 7 * c ^ 3 - 5 * c ^ 2 + 3 * c + 1) / (c + 1) ^ 3

/-- The lower bound of a sector opposite to `o` sectors. -/
noncomputable def lowerF (o : Nat) (c : ℝ) : ℝ := if 3 ≤ o then fanF o c else 2 * c ^ 2 - 1

/-- The list `l` holds the darts at the vertex `v`, each once; its length is the degree of `v`. -/
def DartsAt (t v : Nat) (l : List Nat) : Prop := l.Nodup ∧ ∀ d, d ∈ l ↔ Dart t d ∧ d / 24 = v

/-- A positive quadrilateral: the darts `a` and `b` begin at one vertex and end at different vertices, and the
vertex `tt`, another one, is joined to these two ends with the signs of `a` and `b`, both changed by `fl`. -/
def PosQuad (t a b tt fl : Nat) : Prop :=
  Dart t a ∧ Dart t b ∧ b / 24 = a / 24 ∧ hd a ≠ hd b ∧ a / 24 ≠ tt ∧
    Dart t (24 * tt + 2 * hd a + (a % 2 + fl) % 2) ∧ Dart t (24 * tt + 2 * hd b + (b % 2 + fl) % 2)

/-- The system of the map `t` for the coherence `c` and the inner products `g`, with the range `P` of `c`. -/
structure GramSat (P : GPar) (t : Nat) (c : ℝ) (g : Nat → Nat → ℝ) : Prop where
  /-- The lower end of the range of `c`. -/
  lo : (P.loN : ℝ) ≤ P.loD * c
  /-- The upper end of the range of `c`. -/
  hi : (P.hiD : ℝ) * c ≤ P.hiN
  /-- An inner product of two vertices is at most `c` in absolute value. -/
  abs : ∀ i j, i < j → j < nv t → -c ≤ g i j ∧ g i j ≤ c
  /-- The ends of an edge. -/
  edge : ∀ a, Dart t a → gg g (a / 24) (hd a) = sgnR a * c
  /-- Inner product across a chain of up to four contact triangles. -/
  fan : ∀ a j, 1 ≤ j → j ≤ 4 → ContactFan t a j →
    gg g (hd a) (hd (nxtK t j a)) = sgnR (a + nxtK t j a) * fanF j c
  /-- The ends of two darts, `m` steps apart, at a vertex with the darts `l`. -/
  sec : ∀ a m l, Dart t a → DartsAt t (a / 24) l → 1 ≤ m → m < l.length →
    l.length - min m (l.length - m) ≤ 4 →
    lowerF (l.length - min m (l.length - m)) c
        ≤ sgnR (a + nxtK t m a) * gg g (hd a) (hd (nxtK t m a)) ∧
      sgnR (a + nxtK t m a) * gg g (hd a) (hd (nxtK t m a)) ≤ fanF (min m (l.length - m)) c
  /-- The two diagonals of a positive quadrilateral. -/
  quad : ∀ a b tt fl, PosQuad t a b tt fl →
    (1 + sgnR (a + b) * gg g (hd a) (hd b)) * (1 + sgnR fl * gg g (a / 24) tt) = 4 * c ^ 2
  /-- The reflection of a positive quadrilateral, against the vertex `k`. -/
  refl : ∀ a b tt fl k, PosQuad t a b tt fl → k < nv t →
    (1 + sgnR (a + b) * gg g (hd a) (hd b)) * (gg g (a / 24) k + sgnR fl * gg g tt k)
      = 2 * c * (sgnR a * gg g (hd a) k + sgnR b * gg g (hd b) k)
  /-- The Gram minor of three vertices. -/
  minor : ∀ i j k, i < j → j < k → k < nv t →
    0 ≤ 1 + 2 * g i j * g i k * g j k - g i j ^ 2 - g i k ^ 2 - g j k ^ 2

/-- The statement of a tree for inner products: no numbers satisfy the system of the map `t` with the range `P`
of the coherence. -/
def GramInfeasible (P : GPar) (t : Nat) : Prop := ¬ ∃ (c : ℝ) (g : Nat → Nat → ℝ), GramSat P t c g

end LinePackings.Certificates.Map
