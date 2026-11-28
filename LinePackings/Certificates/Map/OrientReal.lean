module

public import LinePackings.Certificates.Map.OrientStatement
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The rule of the orientations: no realization

For vectors `x_v` of `ℝ³`, `Realizes nc t x` states that the determinants of the triples of the map `t` have the
signs that its constraints prescribe (`OC`). The theorem `conflict_unrealizable` states that a map with a
conflict has no such vectors. Its proof is the three-term Plücker relation for determinants of order three
(`plucker`), which makes every derived sign (`Der`) a sign of the determinants (`der_sign`).
-/

public section

namespace LinePackings.Certificates.Map

/-- The determinant of three vectors of `ℝ³`. -/
@[expose] def det3 (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- The three-term Plücker relation. -/
theorem plucker (a b c d e : Fin 3 → ℝ) :
    det3 a b c * det3 a d e - det3 a b d * det3 a c e + det3 a b e * det3 a c d = 0 := by
  unfold det3; ring

theorem det3_rot (a b c : Fin 3 → ℝ) : det3 b c a = det3 a b c := by
  unfold det3; ring

theorem det3_swap (a b c : Fin 3 → ℝ) : det3 b a c = -det3 a b c := by
  unfold det3; ring

/-- The number `d` has the sign `(-1)^s`: it is positive for `s = 0` and negative for `s = 1`. -/
@[expose] def SignIs (s : Nat) (d : ℝ) : Prop := (s = 0 ∧ 0 < d) ∨ (s = 1 ∧ d < 0)

/-- The vectors realize the constraints of the map: every prescribed determinant has its sign. -/
@[expose] def Realizes (nc : Bool) (t : Nat) (x : Nat → Fin 3 → ℝ) : Prop :=
  ∀ a b c s, OC nc t a b c s → SignIs s (det3 (x a) (x b) (x c))

theorem SignIs.neg {s : Nat} {d : ℝ} (h : SignIs s d) : SignIs (1 - s) (-d) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, by linarith⟩
  · exact Or.inl ⟨rfl, by linarith⟩

theorem SignIs.mul {s s' : Nat} {d d' : ℝ} (h : SignIs s d) (h' : SignIs s' d') :
    SignIs ((s + s') % 2) (d * d') := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · exact Or.inl ⟨rfl, mul_pos h h'⟩
  · exact Or.inr ⟨rfl, mul_neg_of_pos_of_neg h h'⟩
  · exact Or.inr ⟨rfl, mul_neg_of_neg_of_pos h h'⟩
  · exact Or.inl ⟨rfl, mul_pos_of_neg_of_neg h h'⟩

/-- If a product and its first factor have signs, the second factor has the sign of their quotient. -/
theorem SignIs.of_mul {s s' : Nat} {e f : ℝ} (h : SignIs s (e * f)) (he : SignIs s' e) :
    SignIs ((s + s') % 2) f := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases he with ⟨rfl, he⟩ | ⟨rfl, he⟩
  · refine Or.inl ⟨rfl, ?_⟩
    by_contra hf
    have := mul_nonpos_of_nonneg_of_nonpos he.le (not_lt.mp hf)
    linarith
  · refine Or.inr ⟨rfl, ?_⟩
    by_contra hf
    have := mul_nonpos_of_nonpos_of_nonneg he.le (not_lt.mp hf)
    linarith
  · refine Or.inr ⟨rfl, ?_⟩
    by_contra hf
    have := mul_nonneg he.le (not_lt.mp hf)
    linarith
  · refine Or.inl ⟨rfl, ?_⟩
    by_contra hf
    have := mul_nonneg_of_nonpos_of_nonpos he.le (not_lt.mp hf)
    linarith

/-- A sign that follows from the constraints is the sign of the determinant, for vectors that realize the
constraints. -/
theorem der_sign {nc : Bool} {t : Nat} {x : Nat → Fin 3 → ℝ} (hx : Realizes nc t x) {a b c s : Nat}
    (h : Der nc t a b c s) : SignIs s (det3 (x a) (x b) (x c)) := by
  induction h with
  | init h => exact hx _ _ _ _ h
  | rot _ ih => rw [det3_rot]; exact ih
  | swap _ ih => rw [det3_swap]; exact ih.neg
  | @plucker a b c d e s1 s2 s3 s4 s5 _ _ _ _ _ hs ih1 ih2 ih3 ih4 ih5 =>
    have hid := plucker (x a) (x b) (x c) (x d) (x e)
    -- the first two terms of the relation have the same sign
    have t1 := ih1.mul ih2
    have t2 := (ih3.mul ih4).neg
    have e2 : 1 - (s3 + s4) % 2 = (s1 + s2) % 2 := by omega
    rw [e2] at t2
    -- hence their sum has this sign, and the third term has the opposite sign
    have t3 : SignIs (1 - (s1 + s2) % 2)
        (det3 (x a) (x b) (x e) * det3 (x a) (x c) (x d)) := by
      rcases t1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rcases t2 with ⟨_, h2⟩ | ⟨h3, _⟩
        · rw [h0]; exact Or.inr ⟨rfl, by linarith⟩
        · omega
      · rcases t2 with ⟨h3, _⟩ | ⟨_, h2⟩
        · omega
        · rw [h0]; exact Or.inl ⟨rfl, by linarith⟩
    have t4 := t3.of_mul ih5
    have e4 : (1 - (s1 + s2) % 2 + s5) % 2 = (s1 + s2 + s5 + 1) % 2 := by omega
    rw [e4] at t4
    exact t4

/-- A map with a conflict has no vectors that realize its constraints. -/
theorem conflict_unrealizable {nc : Bool} {t : Nat} (h : Conflict nc t) :
    ¬ ∃ x : Nat → Fin 3 → ℝ, Realizes nc t x := by
  rintro ⟨x, hx⟩
  obtain ⟨a, b, c, h0, h1⟩ := h
  have s0 := der_sign hx h0
  have s1 := der_sign hx h1
  rcases s0 with ⟨_, p⟩ | ⟨e, _⟩
  · rcases s1 with ⟨e, _⟩ | ⟨_, q⟩
    · omega
    · linarith
  · omega

end LinePackings.Certificates.Map
