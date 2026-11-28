module

public import LinePackings.Certificates.Map.GramRoomStatement
public import LinePackings.Certificates.Map.Frame
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fin.VecNotation

/-!
# Room for a further line: the vertices of a polytope

For unit vectors `x_i`, `i < n`, of `ℝ³` and `c > 0` the set `P = {z : |⟨z, x_i⟩| ≤ c for all i}` is a polytope,
and it is bounded if three of the vectors are independent. A unit vector `y` with `|⟨y, x_i⟩| < c` for all `i`
is an interior point of `P`, so that the largest norm on `P` exceeds one. `no_room`: this is impossible if
every vertex has a norm of at most one or violates a constraint, where a vertex is given by three independent
vectors `x_u`, `x_v`, `x_w`, `u < v < w`, and signs: the point `z` with `⟨z, x_u⟩ = c`, `⟨z, x_v⟩ = ± c`,
`⟨z, x_w⟩ = ± c`.

The proof. The square of the norm has a largest value on the compact set `P`, at a point `z`. The vectors `x_i`
with `|⟨z, x_i⟩| = c` contain three independent ones: otherwise a vector `d ≠ 0` is orthogonal to all of them,
`z ± s d` lie in `P` for a small `s > 0`, and one of them has a larger norm. For three independent active
vectors the point `z` is the vertex, and `vertex_identities` expresses its norm and its inner products by the
Gram determinant `gdet` and the row sums `grow0`, `grow1`, `grow2` of the adjugate of the Gram matrix.
-/

public section

namespace LinePackings.Certificates.Map

/-! ## Determinants and cross products -/

/-- The cross product. -/
@[expose] def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem cross3_0 (a b : Fin 3 → ℝ) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

theorem cross3_1 (a b : Fin 3 → ℝ) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

theorem cross3_2 (a b : Fin 3 → ℝ) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

theorem dot3_cross (a b c : Fin 3 → ℝ) : dot3 (cross3 a b) c = det3 a b c := by
  unfold dot3 det3
  rw [cross3_0, cross3_1, cross3_2]
  ring

theorem det3_swap12 (a b c : Fin 3 → ℝ) : det3 b a c = -det3 a b c := by unfold det3; ring

theorem det3_swap23 (a b c : Fin 3 → ℝ) : det3 a c b = -det3 a b c := by unfold det3; ring

theorem det3_self12 (a c : Fin 3 → ℝ) : det3 a a c = 0 := by unfold det3; ring

theorem det3_self23 (a b : Fin 3 → ℝ) : det3 a b b = 0 := by unfold det3; ring

theorem det3_self13 (a b : Fin 3 → ℝ) : det3 a b a = 0 := by unfold det3; ring

/-- Cramer's rule for the coordinates of a vector. -/
theorem cramer3 (U V W z : Fin 3 → ℝ) (k : Fin 3) :
    det3 U V W * z k = dot3 z U * cross3 V W k + dot3 z V * cross3 W U k + dot3 z W * cross3 U V k := by
  fin_cases k
  · show det3 U V W * z 0 = dot3 z U * cross3 V W 0 + dot3 z V * cross3 W U 0 + dot3 z W * cross3 U V 0
    rw [cross3_0, cross3_0, cross3_0]
    unfold det3 dot3
    ring
  · show det3 U V W * z 1 = dot3 z U * cross3 V W 1 + dot3 z V * cross3 W U 1 + dot3 z W * cross3 U V 1
    rw [cross3_1, cross3_1, cross3_1]
    unfold det3 dot3
    ring
  · show det3 U V W * z 2 = dot3 z U * cross3 V W 2 + dot3 z V * cross3 W U 2 + dot3 z W * cross3 U V 2
    rw [cross3_2, cross3_2, cross3_2]
    unfold det3 dot3
    ring

/-- A vector that is orthogonal to three independent vectors is zero. -/
theorem orth_three_zero {U V W z : Fin 3 → ℝ} (hd : det3 U V W ≠ 0) (h1 : dot3 z U = 0) (h2 : dot3 z V = 0)
    (h3 : dot3 z W = 0) (k : Fin 3) : z k = 0 := by
  have h := cramer3 U V W z k
  rw [h1, h2, h3] at h
  have : det3 U V W * z k = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp this).resolve_left hd

theorem dot3_of_zero {w : Fin 3 → ℝ} (A : Fin 3 → ℝ) (h : ∀ k, w k = 0) : dot3 w A = 0 := by
  unfold dot3
  rw [h 0, h 1, h 2]
  ring

/-- The Gram determinant of three unit vectors with the inner products `X`, `Y`, `Z`. -/
@[expose] def gdet (X Y Z : ℝ) : ℝ := 1 + 2 * X * Y * Z - X ^ 2 - Y ^ 2 - Z ^ 2

/-- The sums of the rows of the adjugate of the Gram matrix. -/
@[expose] def grow0 (X Y Z : ℝ) : ℝ := (1 - Z ^ 2) + (Y * Z - X) + (X * Z - Y)

@[expose] def grow1 (X Y Z : ℝ) : ℝ := (Y * Z - X) + (1 - Y ^ 2) + (X * Y - Z)

@[expose] def grow2 (X Y Z : ℝ) : ℝ := (X * Z - Y) + (X * Y - Z) + (1 - X ^ 2)

theorem gdet_eq_sq {U V W : Fin 3 → ℝ} (hU : dot3 U U = 1) (hV : dot3 V V = 1) (hW : dot3 W W = 1) :
    gdet (dot3 U V) (dot3 U W) (dot3 V W) = det3 U V W ^ 2 := by
  have e : dot3 U U * dot3 V V * dot3 W W + 2 * dot3 U V * dot3 U W * dot3 V W
      - dot3 U U * dot3 V W ^ 2 - dot3 V V * dot3 U W ^ 2 - dot3 W W * dot3 U V ^ 2 = det3 U V W ^ 2 := by
    unfold dot3 det3
    ring
  rw [hU, hV, hW] at e
  unfold gdet
  linarith

/-- The vertex of three independent unit vectors with equal inner products `c`. -/
theorem vertex_core {U V W z : Fin 3 → ℝ} {c : ℝ} (hdet : det3 U V W ≠ 0) (hU : dot3 U U = 1)
    (hV : dot3 V V = 1) (hW : dot3 W W = 1) (hu : dot3 z U = c) (hv : dot3 z V = c) (hw : dot3 z W = c)
    (A : Fin 3 → ℝ) :
    gdet (dot3 U V) (dot3 U W) (dot3 V W) * dot3 z A
      = c * (grow0 (dot3 U V) (dot3 U W) (dot3 V W) * dot3 U A + grow1 (dot3 U V) (dot3 U W) (dot3 V W) * dot3 V A
        + grow2 (dot3 U V) (dot3 U W) (dot3 V W) * dot3 W A) := by
  have lin : ∀ B : Fin 3 → ℝ,
      dot3 (fun k => gdet (dot3 U V) (dot3 U W) (dot3 V W) * z k
        - c * (grow0 (dot3 U V) (dot3 U W) (dot3 V W) * U k + grow1 (dot3 U V) (dot3 U W) (dot3 V W) * V k
          + grow2 (dot3 U V) (dot3 U W) (dot3 V W) * W k)) B
      = gdet (dot3 U V) (dot3 U W) (dot3 V W) * dot3 z B
        - c * (grow0 (dot3 U V) (dot3 U W) (dot3 V W) * dot3 U B + grow1 (dot3 U V) (dot3 U W) (dot3 V W) * dot3 V B
          + grow2 (dot3 U V) (dot3 U W) (dot3 V W) * dot3 W B) := by
    intro B
    unfold dot3
    ring
  have z1 := lin U
  have z2 := lin V
  have z3 := lin W
  rw [hu, hU, dot3_comm V U, dot3_comm W U] at z1
  rw [hv, hV, dot3_comm W V] at z2
  rw [hw, hW] at z3
  have o1 : dot3 (fun k => gdet (dot3 U V) (dot3 U W) (dot3 V W) * z k
      - c * (grow0 (dot3 U V) (dot3 U W) (dot3 V W) * U k + grow1 (dot3 U V) (dot3 U W) (dot3 V W) * V k
        + grow2 (dot3 U V) (dot3 U W) (dot3 V W) * W k)) U = 0 := by
    rw [z1]
    unfold gdet grow0 grow1 grow2
    ring
  have o2 : dot3 (fun k => gdet (dot3 U V) (dot3 U W) (dot3 V W) * z k
      - c * (grow0 (dot3 U V) (dot3 U W) (dot3 V W) * U k + grow1 (dot3 U V) (dot3 U W) (dot3 V W) * V k
        + grow2 (dot3 U V) (dot3 U W) (dot3 V W) * W k)) V = 0 := by
    rw [z2]
    unfold gdet grow0 grow1 grow2
    ring
  have o3 : dot3 (fun k => gdet (dot3 U V) (dot3 U W) (dot3 V W) * z k
      - c * (grow0 (dot3 U V) (dot3 U W) (dot3 V W) * U k + grow1 (dot3 U V) (dot3 U W) (dot3 V W) * V k
        + grow2 (dot3 U V) (dot3 U W) (dot3 V W) * W k)) W = 0 := by
    rw [z3]
    unfold gdet grow0 grow1 grow2
    ring
  have zero := orth_three_zero hdet o1 o2 o3
  have t := lin A
  have e : dot3 (fun k => gdet (dot3 U V) (dot3 U W) (dot3 V W) * z k
      - c * (grow0 (dot3 U V) (dot3 U W) (dot3 V W) * U k + grow1 (dot3 U V) (dot3 U W) (dot3 V W) * V k
        + grow2 (dot3 U V) (dot3 U W) (dot3 V W) * W k)) A = 0 := dot3_of_zero A zero
  rw [e] at t
  linarith

/-- The squared norm of the vertex. -/
theorem vertex_core_norm {U V W z : Fin 3 → ℝ} {c : ℝ} (hdet : det3 U V W ≠ 0) (hU : dot3 U U = 1)
    (hV : dot3 V V = 1) (hW : dot3 W W = 1) (hu : dot3 z U = c) (hv : dot3 z V = c) (hw : dot3 z W = c) :
    gdet (dot3 U V) (dot3 U W) (dot3 V W) * dot3 z z
      = c ^ 2 * (grow0 (dot3 U V) (dot3 U W) (dot3 V W) + grow1 (dot3 U V) (dot3 U W) (dot3 V W)
        + grow2 (dot3 U V) (dot3 U W) (dot3 V W)) := by
  have t := vertex_core hdet hU hV hW hu hv hw z
  rw [dot3_comm U z, dot3_comm V z, dot3_comm W z, hu, hv, hw] at t
  rw [t]
  ring

theorem gdet_signed {b d : ℝ} (hb : b * b = 1) (hd : d * d = 1) (X Y Z : ℝ) :
    gdet (b * X) (d * Y) (b * d * Z) = gdet X Y Z := by
  unfold gdet
  linear_combination ((2 * X * Y * Z - Z ^ 2) * d ^ 2 - X ^ 2) * hb + ((2 * X * Y * Z - Z ^ 2) - Y ^ 2) * hd

/-- The vertex of three independent unit vectors with the inner products `c`, `b c`, `d c` for signs `b`,
`d`: its squared norm and its inner products, times the Gram determinant. -/
theorem vertex_identities {U V W z : Fin 3 → ℝ} {c b d : ℝ} (hb : b * b = 1) (hd : d * d = 1)
    (hdet : det3 U V W ≠ 0) (hU : dot3 U U = 1) (hV : dot3 V V = 1) (hW : dot3 W W = 1) (hu : dot3 z U = c)
    (hv : dot3 z V = b * c) (hw : dot3 z W = d * c) :
    0 < gdet (b * dot3 U V) (d * dot3 U W) (b * d * dot3 V W) ∧
    gdet (b * dot3 U V) (d * dot3 U W) (b * d * dot3 V W) * dot3 z z
      = c ^ 2 * (grow0 (b * dot3 U V) (d * dot3 U W) (b * d * dot3 V W)
        + grow1 (b * dot3 U V) (d * dot3 U W) (b * d * dot3 V W)
        + grow2 (b * dot3 U V) (d * dot3 U W) (b * d * dot3 V W)) ∧
    ∀ A : Fin 3 → ℝ, gdet (b * dot3 U V) (d * dot3 U W) (b * d * dot3 V W) * dot3 z A
      = c * (grow0 (b * dot3 U V) (d * dot3 U W) (b * d * dot3 V W) * dot3 U A
        + grow1 (b * dot3 U V) (d * dot3 U W) (b * d * dot3 V W) * b * dot3 V A
        + grow2 (b * dot3 U V) (d * dot3 U W) (b * d * dot3 V W) * d * dot3 W A) := by
  have lV : ∀ B : Fin 3 → ℝ, dot3 (fun k => b * V k) B = b * dot3 V B := fun B => by unfold dot3; ring
  have rV : ∀ B : Fin 3 → ℝ, dot3 B (fun k => b * V k) = b * dot3 B V := fun B => by unfold dot3; ring
  have lW : ∀ B : Fin 3 → ℝ, dot3 (fun k => d * W k) B = d * dot3 W B := fun B => by unfold dot3; ring
  have rW : ∀ B : Fin 3 → ℝ, dot3 B (fun k => d * W k) = d * dot3 B W := fun B => by unfold dot3; ring
  have hb0 : b ≠ 0 := by
    rintro rfl
    norm_num at hb
  have hd0 : d ≠ 0 := by
    rintro rfl
    norm_num at hd
  have hdet' : det3 U (fun k => b * V k) (fun k => d * W k) ≠ 0 := by
    have e : det3 U (fun k => b * V k) (fun k => d * W k) = b * d * det3 U V W := by unfold det3; ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero hb0 hd0) hdet
  have hV' : dot3 (fun k => b * V k) (fun k => b * V k) = 1 := by
    rw [lV, rV, hV]
    linarith
  have hW' : dot3 (fun k => d * W k) (fun k => d * W k) = 1 := by
    rw [lW, rW, hW]
    linarith
  have hv' : dot3 z (fun k => b * V k) = c := by
    rw [rV, hv]
    linear_combination c * hb
  have hw' : dot3 z (fun k => d * W k) = c := by
    rw [rW, hw]
    linear_combination c * hd
  have e1 : dot3 U (fun k => b * V k) = b * dot3 U V := rV U
  have e2 : dot3 U (fun k => d * W k) = d * dot3 U W := rW U
  have e3 : dot3 (fun k => b * V k) (fun k => d * W k) = b * d * dot3 V W := by
    rw [lV, rW]
    ring
  have key := vertex_core hdet' hU hV' hW' hu hv' hw'
  have keyn := vertex_core_norm hdet' hU hV' hW' hu hv' hw'
  rw [e1, e2, e3] at keyn
  refine ⟨?_, keyn, fun A => ?_⟩
  · rw [gdet_signed hb hd, gdet_eq_sq hU hV hW]
    positivity
  · have t := key A
    rw [e1, e2, e3, lV, lW] at t
    linear_combination t

/-! ## The polytope -/

/-- The vectors whose inner products with the `x_i`, `i < n`, are at most `c` in absolute value. -/
def poly (n : Nat) (c : ℝ) (x : Nat → Fin 3 → ℝ) : Set (Fin 3 → ℝ) := {z | ∀ i, i < n → |dot3 z (x i)| ≤ c}

theorem continuous_dot3 (a : Fin 3 → ℝ) : Continuous fun z : Fin 3 → ℝ => dot3 z a := by
  unfold dot3
  exact (((continuous_apply 0).mul continuous_const).add ((continuous_apply 1).mul continuous_const)).add
    ((continuous_apply 2).mul continuous_const)

theorem continuous_norm3 : Continuous fun z : Fin 3 → ℝ => dot3 z z := by
  unfold dot3
  exact (((continuous_apply 0).mul (continuous_apply 0)).add ((continuous_apply 1).mul (continuous_apply 1))).add
    ((continuous_apply 2).mul (continuous_apply 2))

theorem poly_closed (n : Nat) (c : ℝ) (x : Nat → Fin 3 → ℝ) : IsClosed (poly n c x) := by
  have e : poly n c x = ⋂ i, ⋂ (_ : i < n), {z : Fin 3 → ℝ | |dot3 z (x i)| ≤ c} := by
    ext z
    simp [poly]
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (continuous_dot3 (x i)).abs continuous_const

theorem abs_le_sum3 (a : Fin 3 → ℝ) (k : Fin 3) : |a k| ≤ |a 0| + |a 1| + |a 2| := by
  have h0 := abs_nonneg (a 0)
  have h1 := abs_nonneg (a 1)
  have h2 := abs_nonneg (a 2)
  fin_cases k
  · show |a 0| ≤ _
    linarith
  · show |a 1| ≤ _
    linarith
  · show |a 2| ≤ _
    linarith

/-- The polytope is compact if three of the vectors are independent. -/
theorem poly_compact {n : Nat} {c : ℝ} {x : Nat → Fin 3 → ℝ} {u v w : Nat} (hu : u < n) (hv : v < n) (hw : w < n)
    (hdet : det3 (x u) (x v) (x w) ≠ 0) : IsCompact (poly n c x) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (|cross3 (x v) (x w) 0| + |cross3 (x v) (x w) 1| + |cross3 (x v) (x w) 2|)
      + (|cross3 (x w) (x u) 0| + |cross3 (x w) (x u) 1| + |cross3 (x w) (x u) 2|)
      + (|cross3 (x u) (x v) 0| + |cross3 (x u) (x v) 1| + |cross3 (x u) (x v) 2|) := ⟨_, rfl⟩
  have hD : 0 < |det3 (x u) (x v) (x w)| := abs_pos.mpr hdet
  have hsub : poly n c x ⊆ Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-(|c| * M / |det3 (x u) (x v) (x w)|))
      (|c| * M / |det3 (x u) (x v) (x w)|) := by
    intro z hz k _
    have h := cramer3 (x u) (x v) (x w) z k
    have a1 := le_trans (hz u hu) (le_abs_self c)
    have a2 := le_trans (hz v hv) (le_abs_self c)
    have a3 := le_trans (hz w hw) (le_abs_self c)
    have q1 := abs_le_sum3 (cross3 (x v) (x w)) k
    have q2 := abs_le_sum3 (cross3 (x w) (x u)) k
    have q3 := abs_le_sum3 (cross3 (x u) (x v)) k
    have b : |det3 (x u) (x v) (x w) * z k| ≤ |c| * M := by
      rw [h]
      have t := abs_add_three (dot3 z (x u) * cross3 (x v) (x w) k) (dot3 z (x v) * cross3 (x w) (x u) k)
        (dot3 z (x w) * cross3 (x u) (x v) k)
      rw [abs_mul, abs_mul, abs_mul] at t
      have m1 := mul_le_mul a1 q1 (abs_nonneg _) (abs_nonneg c)
      have m2 := mul_le_mul a2 q2 (abs_nonneg _) (abs_nonneg c)
      have m3 := mul_le_mul a3 q3 (abs_nonneg _) (abs_nonneg c)
      rw [hM]
      linarith
    rw [abs_mul] at b
    have hk : |z k| ≤ |c| * M / |det3 (x u) (x v) (x w)| := by
      rw [le_div_iff₀ hD]
      linarith [mul_comm |z k| |det3 (x u) (x v) (x w)|]
    exact Set.mem_Icc.mpr (abs_le.mp hk)
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) (poly_closed n c x) hsub

theorem exists_scale (c : ℝ) (hc : 0 < c) (a : Nat → ℝ) :
    ∀ n, (∀ i, i < n → |a i| < c) → ∃ ε : ℝ, 0 < ε ∧ ∀ i, i < n → (1 + ε) * |a i| ≤ c
  | 0, _ => ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, h => by
    obtain ⟨ε, hε, hall⟩ := exists_scale c hc a n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    have m1 : min ε ((c - |a n|) / c) ≤ ε := min_le_left _ _
    have m2 : min ε ((c - |a n|) / c) ≤ (c - |a n|) / c := min_le_right _ _
    have mp : 0 < min ε ((c - |a n|) / c) := lt_min hε (div_pos (by linarith) hc)
    refine ⟨min ε ((c - |a n|) / c), mp, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · have t := hall i hi'
      have t2 := mul_le_mul_of_nonneg_right m1 (abs_nonneg (a i))
      linarith
    · rw [hi']
      have t1 := mul_le_mul_of_nonneg_right m2 (abs_nonneg (a n))
      have t2 : (c - |a n|) / c * |a n| ≤ c - |a n| := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc]
        nlinarith [abs_nonneg (a n)]
      linarith

theorem exists_step (c : ℝ) (p q : Nat → ℝ) :
    ∀ n, (∀ i, i < n → |p i| ≤ c) → (∀ i, i < n → |p i| < c ∨ q i = 0) →
      ∃ s : ℝ, 0 < s ∧ ∀ i, i < n → |p i| + s * |q i| ≤ c
  | 0, _, _ => ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, hp, h => by
    obtain ⟨s, hs, hall⟩ := exists_step c p q n (fun i hi => hp i (Nat.lt_succ_of_lt hi))
      (fun i hi => h i (Nat.lt_succ_of_lt hi))
    by_cases hq0 : q n = 0
    · refine ⟨s, hs, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
      · exact hall i hi'
      · rw [hi', hq0, abs_zero, mul_zero, add_zero]
        exact hp n (Nat.lt_succ_self n)
    · have hlt : |p n| < c := (h n (Nat.lt_succ_self n)).resolve_right hq0
      have hqp : 0 < |q n| := abs_pos.mpr hq0
      have m1 : min s ((c - |p n|) / |q n|) ≤ s := min_le_left _ _
      have m2 : min s ((c - |p n|) / |q n|) ≤ (c - |p n|) / |q n| := min_le_right _ _
      refine ⟨min s ((c - |p n|) / |q n|), lt_min hs (div_pos (by linarith) hqp), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
      · have t := hall i hi'
        have t2 := mul_le_mul_of_nonneg_right m1 (abs_nonneg (q i))
        linarith
      · rw [hi']
        have t := mul_le_mul_of_nonneg_right m2 hqp.le
        rw [div_mul_cancel₀ _ hqp.ne'] at t
        linarith

theorem dot3_self_nonneg (a : Fin 3 → ℝ) : 0 ≤ dot3 a a := by
  unfold dot3
  nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]

theorem dot3_self_eq_zero {a : Fin 3 → ℝ} (h : dot3 a a = 0) (k : Fin 3) : a k = 0 := by
  unfold dot3 at h
  have h0 := mul_self_nonneg (a 0)
  have h1 := mul_self_nonneg (a 1)
  have h2 := mul_self_nonneg (a 2)
  fin_cases k
  · show a 0 = 0
    exact mul_self_eq_zero.mp (by linarith)
  · show a 1 = 0
    exact mul_self_eq_zero.mp (by linarith)
  · show a 2 = 0
    exact mul_self_eq_zero.mp (by linarith)

/-- A unit vector has a nonzero cross product with a vector of the standard basis. -/
theorem exists_cross_pos {a : Fin 3 → ℝ} (ha : dot3 a a = 1) :
    ∃ e : Fin 3 → ℝ, 0 < dot3 (cross3 a e) (cross3 a e) := by
  unfold dot3 at ha
  by_cases h : a 0 = 0 ∧ a 1 = 0
  · refine ⟨![1, 0, 0], ?_⟩
    unfold dot3
    rw [cross3_0, cross3_1, cross3_2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [h.1, h.2] at ha
    nlinarith [mul_self_nonneg (a 1)]
  · refine ⟨![0, 0, 1], ?_⟩
    unfold dot3
    rw [cross3_0, cross3_1, cross3_2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rcases not_and_or.mp h with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (a 1)]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (a 0)]

/-- A nonzero vector has a nonzero cross product with a vector of the standard basis. -/
theorem exists_cross_pos' {a : Fin 3 → ℝ} (ha : 0 < dot3 a a) :
    ∃ e : Fin 3 → ℝ, 0 < dot3 (cross3 a e) (cross3 a e) := by
  unfold dot3 at ha
  by_cases h : a 0 = 0 ∧ a 1 = 0
  · refine ⟨![1, 0, 0], ?_⟩
    unfold dot3
    rw [cross3_0, cross3_1, cross3_2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [h.1, h.2] at ha
    nlinarith [mul_self_nonneg (a 1)]
  · refine ⟨![0, 0, 1], ?_⟩
    unfold dot3
    rw [cross3_0, cross3_1, cross3_2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rcases not_and_or.mp h with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (a 1)]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (a 0)]

/-- A determinant that vanishes on the increasing triples of a set of indices vanishes on all triples. -/
theorem det3_all_of_sorted {x : Nat → Fin 3 → ℝ} {A : Nat → Prop}
    (h : ∀ a b c, a < b → b < c → A a → A b → A c → det3 (x a) (x b) (x c) = 0) :
    ∀ u v w, A u → A v → A w → det3 (x u) (x v) (x w) = 0 := by
  intro u v w hu hv hw
  rcases lt_trichotomy u v with h1 | h1 | h1
  · rcases lt_trichotomy v w with h2 | h2 | h2
    · exact h u v w h1 h2 hu hv hw
    · rw [h2]
      exact det3_self23 _ _
    · rcases lt_trichotomy u w with h3 | h3 | h3
      · rw [det3_swap23 (x u) (x w) (x v), h u w v h3 h2 hu hw hv, neg_zero]
      · rw [h3]
        exact det3_self13 _ _
      · have e : det3 (x u) (x v) (x w) = det3 (x w) (x u) (x v) := by unfold det3; ring
        rw [e, h w u v h3 h1 hw hu hv]
  · rw [h1]
    exact det3_self12 _ _
  · rcases lt_trichotomy u w with h2 | h2 | h2
    · rw [det3_swap12 (x v) (x u) (x w), h v u w h1 h2 hv hu hw, neg_zero]
    · rw [h2]
      exact det3_self13 _ _
    · rcases lt_trichotomy v w with h3 | h3 | h3
      · have e : det3 (x u) (x v) (x w) = det3 (x v) (x w) (x u) := by unfold det3; ring
        rw [e, h v w u h3 h2 hv hw hu]
      · rw [h3]
        exact det3_self23 _ _
      · have e : det3 (x u) (x v) (x w) = -det3 (x w) (x v) (x u) := by unfold det3; ring
        rw [e, h w v u h3 h1 hw hv hu, neg_zero]

/-! ## The criterion -/

/-- The condition on the vertex of the triple `(u, v, w)` with the signs `(1, b, d)`, for the inner products
`g`: the three vectors are dependent, or the vertex has a norm of at most one, or it violates the constraint of
a vector `j`. -/
@[expose] def VertexOk (n : Nat) (c : ℝ) (g : Nat → Nat → ℝ) (u v w : Nat) (b d : ℝ) : Prop :=
  gdet (b * g u v) (d * g u w) (b * d * g v w) ≤ 0 ∨
    c ^ 2 * (grow0 (b * g u v) (d * g u w) (b * d * g v w) + grow1 (b * g u v) (d * g u w) (b * d * g v w)
      + grow2 (b * g u v) (d * g u w) (b * d * g v w)) ≤ gdet (b * g u v) (d * g u w) (b * d * g v w) ∨
    ∃ j, j < n ∧ gdet (b * g u v) (d * g u w) (b * d * g v w)
      < |grow0 (b * g u v) (d * g u w) (b * d * g v w) * g u j
        + grow1 (b * g u v) (d * g u w) (b * d * g v w) * b * g v j
        + grow2 (b * g u v) (d * g u w) (b * d * g v w) * d * g w j|

/-- **No room for a further line.** Let `x_i`, `i < n`, be unit vectors of `ℝ³`, three of them independent,
and `c > 0`. If every vertex of the polytope `|⟨z, x_i⟩| ≤ c` passes `VertexOk`, then no unit vector has
inner products of an absolute value below `c` with all `x_i`. -/
theorem no_room {n : Nat} {c : ℝ} {x : Nat → Fin 3 → ℝ} (hc : 0 < c) (hx : ∀ i, i < n → dot3 (x i) (x i) = 1)
    (hind : ∃ u v w, u < n ∧ v < n ∧ w < n ∧ det3 (x u) (x v) (x w) ≠ 0)
    (hB : ∀ u v w, u < v → v < w → w < n → ∀ b d : ℝ, (b = 1 ∨ b = -1) → (d = 1 ∨ d = -1) →
      VertexOk n c (fun i j => dot3 (x i) (x j)) u v w b d) : ¬ HasRoom n c x := by
  rintro ⟨y, hy1, hy⟩
  obtain ⟨u0, v0, w0, hu0, hv0, hw0, hd0⟩ := hind
  have hcomp := poly_compact (c := c) hu0 hv0 hw0 hd0
  have hyP : y ∈ poly n c x := fun i hi => (hy i hi).le
  obtain ⟨zs, hzP, hmax⟩ := hcomp.exists_isMaxOn ⟨y, hyP⟩ continuous_norm3.continuousOn
  have hmax' : ∀ z ∈ poly n c x, dot3 z z ≤ dot3 zs zs := fun z hz => isMaxOn_iff.mp hmax z hz
  -- the largest value exceeds one
  have hgt : 1 < dot3 zs zs := by
    obtain ⟨ε, hε, hall⟩ := exists_scale c hc (fun i => dot3 y (x i)) n hy
    have hin : (fun k => (1 + ε) * y k) ∈ poly n c x := by
      intro i hi
      have e : dot3 (fun k => (1 + ε) * y k) (x i) = (1 + ε) * dot3 y (x i) := by unfold dot3; ring
      rw [e, abs_mul, abs_of_pos (by linarith)]
      exact hall i hi
    have h := hmax' _ hin
    have e : dot3 (fun k => (1 + ε) * y k) (fun k => (1 + ε) * y k) = (1 + ε) ^ 2 * dot3 y y := by
      unfold dot3; ring
    rw [e, hy1] at h
    nlinarith
  by_cases hT : ∃ u v w, u < v ∧ v < w ∧ w < n ∧ |dot3 zs (x u)| = c ∧ |dot3 zs (x v)| = c ∧
      |dot3 zs (x w)| = c ∧ det3 (x u) (x v) (x w) ≠ 0
  · -- the point is a vertex
    obtain ⟨u, v, w, huv, hvw, hw, au, av, aw, hdet⟩ := hT
    have sgn : ∀ {a : ℝ}, |a| = c → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ a = σ * c := by
      intro a ha
      rcases (abs_eq hc.le).mp ha with h | h
      · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
    obtain ⟨σ, hσ, eu⟩ := sgn au
    obtain ⟨εv, hεv, ev⟩ := sgn av
    obtain ⟨εw, hεw, ew⟩ := sgn aw
    have sq : ∀ {a : ℝ}, (a = 1 ∨ a = -1) → a * a = 1 := by
      intro a ha
      rcases ha with rfl | rfl <;> norm_num
    have pm : ∀ {a a' : ℝ}, (a = 1 ∨ a = -1) → (a' = 1 ∨ a' = -1) → (a * a' = 1 ∨ a * a' = -1) := by
      intro a a' ha ha'
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> norm_num
    have lin : ∀ A : Fin 3 → ℝ, dot3 (fun k => σ * zs k) A = σ * dot3 zs A := fun A => by unfold dot3; ring
    have hzu : dot3 (fun k => σ * zs k) (x u) = c := by
      rw [lin, eu]
      linear_combination c * sq hσ
    have hzv : dot3 (fun k => σ * zs k) (x v) = σ * εv * c := by
      rw [lin, ev]
      ring
    have hzw : dot3 (fun k => σ * zs k) (x w) = σ * εw * c := by
      rw [lin, ew]
      ring
    have hzz : dot3 (fun k => σ * zs k) (fun k => σ * zs k) = dot3 zs zs := by
      have e : dot3 (fun k => σ * zs k) (fun k => σ * zs k) = σ * σ * dot3 zs zs := by unfold dot3; ring
      rw [e, sq hσ, one_mul]
    have hzin : ∀ j, j < n → |dot3 (fun k => σ * zs k) (x j)| ≤ c := by
      intro j hj
      rw [lin, abs_mul]
      have : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [this, one_mul]
      exact hzP j hj
    have hv' : v < n := lt_trans hvw hw
    have hu' : u < n := lt_trans huv hv'
    obtain ⟨hgpos, hnorm, hdot⟩ := vertex_identities (sq (pm hσ hεv)) (sq (pm hσ hεw)) hdet (hx u hu')
      (hx v hv') (hx w hw) hzu hzv hzw
    rcases hB u v w huv hvw hw (σ * εv) (σ * εw) (pm hσ hεv) (pm hσ hεw) with h1 | h2 | ⟨j, hj, h3⟩
    · exact absurd hgpos (not_lt.mpr h1)
    · rw [hzz] at hnorm
      have t : gdet (σ * εv * dot3 (x u) (x v)) (σ * εw * dot3 (x u) (x w)) (σ * εv * (σ * εw) * dot3 (x v) (x w))
          * dot3 zs zs ≤ gdet (σ * εv * dot3 (x u) (x v)) (σ * εw * dot3 (x u) (x w))
            (σ * εv * (σ * εw) * dot3 (x v) (x w)) * 1 := by
        rw [hnorm, mul_one]
        exact h2
      have := le_of_mul_le_mul_left t hgpos
      linarith
    · have t := congrArg abs (hdot (x j))
      rw [abs_mul, abs_mul, abs_of_pos hgpos, abs_of_pos hc] at t
      have t1 := mul_le_mul_of_nonneg_left (hzin j hj) hgpos.le
      have t2 := mul_lt_mul_of_pos_left h3 hc
      linarith
  · -- a direction that is orthogonal to all active vectors
    have hall := det3_all_of_sorted (x := x) (A := fun i => i < n ∧ |dot3 zs (x i)| = c)
      (fun a b c' hab hbc ha hb hc' => by
        by_contra hne
        exact hT ⟨a, b, c', hab, hbc, hc'.1, ha.2, hb.2, hc'.2, hne⟩)
    obtain ⟨dv, hdpos, hdorth⟩ : ∃ dv : Fin 3 → ℝ, 0 < dot3 dv dv ∧
        ∀ i, i < n → |dot3 zs (x i)| = c → dot3 dv (x i) = 0 := by
      by_cases h1 : ∃ u, u < n ∧ |dot3 zs (x u)| = c
      · obtain ⟨u, hu, au⟩ := h1
        by_cases h2 : ∃ v, v < n ∧ |dot3 zs (x v)| = c ∧
            0 < dot3 (cross3 (x u) (x v)) (cross3 (x u) (x v))
        · obtain ⟨v, hv, av, hpos⟩ := h2
          refine ⟨cross3 (x u) (x v), hpos, fun i hi ai => ?_⟩
          rw [dot3_cross]
          exact hall u v i ⟨hu, au⟩ ⟨hv, av⟩ ⟨hi, ai⟩
        · obtain ⟨e, he⟩ := exists_cross_pos (hx u hu)
          refine ⟨cross3 (x u) e, he, fun i hi ai => ?_⟩
          have hz : dot3 (cross3 (x u) (x i)) (cross3 (x u) (x i)) = 0 := by
            by_contra hne
            exact h2 ⟨i, hi, ai, lt_of_le_of_ne (dot3_self_nonneg _) (Ne.symm hne)⟩
          have e2 : det3 (x u) e (x i) = -dot3 (cross3 (x u) (x i)) e := by
            rw [dot3_cross]
            exact det3_swap23 (x u) (x i) e
          rw [dot3_cross, e2, dot3_of_zero e (dot3_self_eq_zero hz), neg_zero]
      · refine ⟨![1, 0, 0], ?_, fun i hi ai => absurd ⟨i, hi, ai⟩ h1⟩
        unfold dot3
        simp
    obtain ⟨s, hs, hstep⟩ := exists_step c (fun i => dot3 zs (x i)) (fun i => dot3 dv (x i)) n hzP
      (fun i hi => by
        by_cases ha : |dot3 zs (x i)| = c
        · exact Or.inr (hdorth i hi ha)
        · exact Or.inl (lt_of_le_of_ne (hzP i hi) ha))
    have hplus : (fun k => zs k + s * dv k) ∈ poly n c x := by
      intro i hi
      have e : dot3 (fun k => zs k + s * dv k) (x i) = dot3 zs (x i) + s * dot3 dv (x i) := by
        unfold dot3; ring
      rw [e]
      have t := abs_add_le (dot3 zs (x i)) (s * dot3 dv (x i))
      rw [abs_mul, abs_of_pos hs] at t
      exact le_trans t (hstep i hi)
    have hminus : (fun k => zs k - s * dv k) ∈ poly n c x := by
      intro i hi
      have e : dot3 (fun k => zs k - s * dv k) (x i) = dot3 zs (x i) + -(s * dot3 dv (x i)) := by
        unfold dot3; ring
      rw [e]
      have t := abs_add_le (dot3 zs (x i)) (-(s * dot3 dv (x i)))
      rw [abs_neg, abs_mul, abs_of_pos hs] at t
      exact le_trans t (hstep i hi)
    have f1 := hmax' _ hplus
    have f2 := hmax' _ hminus
    have e1 : dot3 (fun k => zs k + s * dv k) (fun k => zs k + s * dv k)
        = dot3 zs zs + 2 * s * dot3 zs dv + s * s * dot3 dv dv := by unfold dot3; ring
    have e2 : dot3 (fun k => zs k - s * dv k) (fun k => zs k - s * dv k)
        = dot3 zs zs - 2 * s * dot3 zs dv + s * s * dot3 dv dv := by unfold dot3; ring
    rw [e1] at f1
    rw [e2] at f2
    have := mul_pos (mul_pos hs hs) hdpos
    linarith

/-! ## A unit vector with room lies near a vertex

The places of a further line: a unit vector `y` with `|⟨y, x_i⟩| < c` for all `i` lies near a vertex of the
polytope whose norm exceeds one. The function `⟨y, z⟩ + |z|²` has a largest value on the polytope, above two, at
a point `z` with three independent active vectors, by the argument of `no_room`; then `|z|² > 1` and
`|y - z|² < 3 (|z|² - 1)`. -/

/-- The inequality of Cauchy and Schwarz. -/
theorem dot3_sq_le (a b : Fin 3 → ℝ) : dot3 a b ^ 2 ≤ dot3 a a * dot3 b b := by
  have e : dot3 a a * dot3 b b - dot3 a b ^ 2
      = (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 := by
    unfold dot3
    ring
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1)]

/-- A unit vector with room beside the vectors `x_i`: a point `z` of the polytope with three independent active
vectors `x_u`, `x_v`, `x_w`, `u < v < w`, and signs, such that `⟨y, z⟩ + |z|² > 2`. -/
theorem near_vertex {n : Nat} {c : ℝ} {x : Nat → Fin 3 → ℝ} (hc : 0 < c)
    (hind : ∃ u v w, u < n ∧ v < n ∧ w < n ∧ det3 (x u) (x v) (x w) ≠ 0) {y : Fin 3 → ℝ} (hy1 : dot3 y y = 1)
    (hy : ∀ i, i < n → |dot3 y (x i)| < c) :
    ∃ (z : Fin 3 → ℝ) (u v w : Nat) (σ b d : ℝ), u < v ∧ v < w ∧ w < n ∧ (σ = 1 ∨ σ = -1) ∧ (b = 1 ∨ b = -1) ∧
      (d = 1 ∨ d = -1) ∧ det3 (x u) (x v) (x w) ≠ 0 ∧ dot3 z (x u) = σ * c ∧ dot3 z (x v) = σ * b * c ∧
      dot3 z (x w) = σ * d * c ∧ (∀ j, j < n → |dot3 z (x j)| ≤ c) ∧ 2 < dot3 z y + dot3 z z := by
  obtain ⟨u0, v0, w0, hu0, hv0, hw0, hd0⟩ := hind
  have hcomp := poly_compact (c := c) hu0 hv0 hw0 hd0
  have hyP : y ∈ poly n c x := fun i hi => (hy i hi).le
  have hcont : Continuous fun z : Fin 3 → ℝ => dot3 z y + dot3 z z := (continuous_dot3 y).add continuous_norm3
  obtain ⟨zs, hzP, hmax⟩ := hcomp.exists_isMaxOn ⟨y, hyP⟩ hcont.continuousOn
  have hmax' : ∀ z ∈ poly n c x, dot3 z y + dot3 z z ≤ dot3 zs y + dot3 zs zs := fun z hz => isMaxOn_iff.mp hmax z hz
  -- the largest value exceeds two
  have hgt : 2 < dot3 zs y + dot3 zs zs := by
    obtain ⟨ε, hε, hall⟩ := exists_scale c hc (fun i => dot3 y (x i)) n hy
    have hin : (fun k => (1 + ε) * y k) ∈ poly n c x := by
      intro i hi
      have e : dot3 (fun k => (1 + ε) * y k) (x i) = (1 + ε) * dot3 y (x i) := by unfold dot3; ring
      rw [e, abs_mul, abs_of_pos (by linarith)]
      exact hall i hi
    have h := hmax' _ hin
    have e1 : dot3 (fun k => (1 + ε) * y k) y = (1 + ε) * dot3 y y := by unfold dot3; ring
    have e2 : dot3 (fun k => (1 + ε) * y k) (fun k => (1 + ε) * y k) = (1 + ε) ^ 2 * dot3 y y := by
      unfold dot3; ring
    rw [e1, e2, hy1] at h
    nlinarith
  by_cases hT : ∃ u v w, u < v ∧ v < w ∧ w < n ∧ |dot3 zs (x u)| = c ∧ |dot3 zs (x v)| = c ∧
      |dot3 zs (x w)| = c ∧ det3 (x u) (x v) (x w) ≠ 0
  · obtain ⟨u, v, w, huv, hvw, hw, au, av, aw, hdet⟩ := hT
    have sgn : ∀ {a : ℝ}, |a| = c → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ a = σ * c := by
      intro a ha
      rcases (abs_eq hc.le).mp ha with h | h
      · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
    obtain ⟨σ, hσ, eu⟩ := sgn au
    obtain ⟨εv, hεv, ev⟩ := sgn av
    obtain ⟨εw, hεw, ew⟩ := sgn aw
    have sq : ∀ {a : ℝ}, (a = 1 ∨ a = -1) → a * a = 1 := by
      intro a ha
      rcases ha with rfl | rfl <;> norm_num
    have pm : ∀ {a a' : ℝ}, (a = 1 ∨ a = -1) → (a' = 1 ∨ a' = -1) → (a * a' = 1 ∨ a * a' = -1) := by
      intro a a' ha ha'
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> norm_num
    refine ⟨zs, u, v, w, σ, σ * εv, σ * εw, huv, hvw, hw, hσ, pm hσ hεv, pm hσ hεw, hdet, eu, ?_, ?_, hzP, hgt⟩
    · rw [ev]
      linear_combination (-(εv * c)) * sq hσ
    · rw [ew]
      linear_combination (-(εw * c)) * sq hσ
  · -- a direction that is orthogonal to all active vectors
    exfalso
    have hall := det3_all_of_sorted (x := x) (A := fun i => i < n ∧ |dot3 zs (x i)| = c)
      (fun a b c' hab hbc ha hb hc' => by
        by_contra hne
        exact hT ⟨a, b, c', hab, hbc, hc'.1, ha.2, hb.2, hc'.2, hne⟩)
    have hxu : ∀ i, i < n → |dot3 zs (x i)| = c → dot3 (x i) (x i) ≠ 0 := by
      intro i _ hi h0
      have hz : dot3 zs (x i) = 0 := dot3_comm (x i) zs ▸ dot3_of_zero zs (dot3_self_eq_zero h0)
      rw [hz, abs_zero] at hi
      linarith
    obtain ⟨dv, hdpos, hdorth⟩ : ∃ dv : Fin 3 → ℝ, 0 < dot3 dv dv ∧
        ∀ i, i < n → |dot3 zs (x i)| = c → dot3 dv (x i) = 0 := by
      by_cases h1 : ∃ u, u < n ∧ |dot3 zs (x u)| = c
      · obtain ⟨u, hu, au⟩ := h1
        by_cases h2 : ∃ v, v < n ∧ |dot3 zs (x v)| = c ∧
            0 < dot3 (cross3 (x u) (x v)) (cross3 (x u) (x v))
        · obtain ⟨v, hv, av, hpos⟩ := h2
          refine ⟨cross3 (x u) (x v), hpos, fun i hi ai => ?_⟩
          rw [dot3_cross]
          exact hall u v i ⟨hu, au⟩ ⟨hv, av⟩ ⟨hi, ai⟩
        · obtain ⟨e, he⟩ := exists_cross_pos' (lt_of_le_of_ne (dot3_self_nonneg _) (Ne.symm (hxu u hu au)))
          refine ⟨cross3 (x u) e, he, fun i hi ai => ?_⟩
          have hz : dot3 (cross3 (x u) (x i)) (cross3 (x u) (x i)) = 0 := by
            by_contra hne
            exact h2 ⟨i, hi, ai, lt_of_le_of_ne (dot3_self_nonneg _) (Ne.symm hne)⟩
          have e2 : det3 (x u) e (x i) = -dot3 (cross3 (x u) (x i)) e := by
            rw [dot3_cross]
            exact det3_swap23 (x u) (x i) e
          rw [dot3_cross, e2, dot3_of_zero e (dot3_self_eq_zero hz), neg_zero]
      · refine ⟨![1, 0, 0], ?_, fun i hi ai => absurd ⟨i, hi, ai⟩ h1⟩
        unfold dot3
        simp
    obtain ⟨s, hs, hstep⟩ := exists_step c (fun i => dot3 zs (x i)) (fun i => dot3 dv (x i)) n hzP
      (fun i hi => by
        by_cases ha : |dot3 zs (x i)| = c
        · exact Or.inr (hdorth i hi ha)
        · exact Or.inl (lt_of_le_of_ne (hzP i hi) ha))
    have hplus : (fun k => zs k + s * dv k) ∈ poly n c x := by
      intro i hi
      have e : dot3 (fun k => zs k + s * dv k) (x i) = dot3 zs (x i) + s * dot3 dv (x i) := by
        unfold dot3; ring
      rw [e]
      have t := abs_add_le (dot3 zs (x i)) (s * dot3 dv (x i))
      rw [abs_mul, abs_of_pos hs] at t
      exact le_trans t (hstep i hi)
    have hminus : (fun k => zs k - s * dv k) ∈ poly n c x := by
      intro i hi
      have e : dot3 (fun k => zs k - s * dv k) (x i) = dot3 zs (x i) + -(s * dot3 dv (x i)) := by
        unfold dot3; ring
      rw [e]
      have t := abs_add_le (dot3 zs (x i)) (-(s * dot3 dv (x i)))
      rw [abs_neg, abs_mul, abs_of_pos hs] at t
      exact le_trans t (hstep i hi)
    have f1 := hmax' _ hplus
    have f2 := hmax' _ hminus
    have e1 : dot3 (fun k => zs k + s * dv k) y + dot3 (fun k => zs k + s * dv k) (fun k => zs k + s * dv k)
        = dot3 zs y + dot3 zs zs + s * (dot3 dv y + 2 * dot3 zs dv) + s * s * dot3 dv dv := by unfold dot3; ring
    have e2 : dot3 (fun k => zs k - s * dv k) y + dot3 (fun k => zs k - s * dv k) (fun k => zs k - s * dv k)
        = dot3 zs y + dot3 zs zs - s * (dot3 dv y + 2 * dot3 zs dv) + s * s * dot3 dv dv := by unfold dot3; ring
    rw [e1] at f1
    rw [e2] at f2
    have := mul_pos (mul_pos hs hs) hdpos
    linarith

/-! ## The criterion in the form of the test

The test of `LinePackings.Certificates.Map.GramRoomKernel` works with the inner products `X`, `Y`, `Z` of a triple without
signs: the signs `(1, b, d)` enter through the adjugate of the Gram matrix, applied to them. Its numbers are
scaled by a number `T > 0`, and it evaluates polynomials at the middles of ranges: `Ap B x m r` states that `x`
lies within `r` of `m` and that both are at most `B` in absolute value. A product of such numbers moves by at
most the sum of the radii, each times the bounds of the other factors (`Ap.mul`). -/

/-- The first entry of the adjugate of the Gram matrix with the inner products `X`, `Y`, `Z`, applied to the
signs `(1, b, d)`. -/
@[expose] def adj0 (X Y Z b d : ℝ) : ℝ := (1 - Z ^ 2) + b * (Y * Z - X) + d * (X * Z - Y)

/-- The second entry. -/
@[expose] def adj1 (X Y Z b d : ℝ) : ℝ := (Y * Z - X) + b * (1 - Y ^ 2) + d * (X * Y - Z)

/-- The third entry. -/
@[expose] def adj2 (X Y Z b d : ℝ) : ℝ := (X * Z - Y) + b * (X * Y - Z) + d * (1 - X ^ 2)

theorem signed_forms {b d : ℝ} (hb : b = 1 ∨ b = -1) (hd : d = 1 ∨ d = -1) (X Y Z : ℝ) :
    gdet (b * X) (d * Y) (b * d * Z) = gdet X Y Z ∧
    grow0 (b * X) (d * Y) (b * d * Z) = adj0 X Y Z b d ∧
    grow1 (b * X) (d * Y) (b * d * Z) * b = adj1 X Y Z b d ∧
    grow2 (b * X) (d * Y) (b * d * Z) * d = adj2 X Y Z b d ∧
    grow0 (b * X) (d * Y) (b * d * Z) + grow1 (b * X) (d * Y) (b * d * Z) + grow2 (b * X) (d * Y) (b * d * Z)
      = adj0 X Y Z b d + b * adj1 X Y Z b d + d * adj2 X Y Z b d := by
  rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [gdet, grow0, grow1, grow2, adj0, adj1, adj2] <;> ring

/-- `VertexOk` in terms of the inner products without signs. -/
theorem vertexOk_of {n : Nat} {c : ℝ} {g : Nat → Nat → ℝ} {u v w : Nat} {b d : ℝ} (hb : b = 1 ∨ b = -1)
    (hd : d = 1 ∨ d = -1)
    (h : gdet (g u v) (g u w) (g v w) ≤ 0 ∨
      c ^ 2 * (adj0 (g u v) (g u w) (g v w) b d + b * adj1 (g u v) (g u w) (g v w) b d
        + d * adj2 (g u v) (g u w) (g v w) b d) ≤ gdet (g u v) (g u w) (g v w) ∨
      ∃ j, j < n ∧ gdet (g u v) (g u w) (g v w)
        < |adj0 (g u v) (g u w) (g v w) b d * g u j + adj1 (g u v) (g u w) (g v w) b d * g v j
          + adj2 (g u v) (g u w) (g v w) b d * g w j|) :
    VertexOk n c g u v w b d := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := signed_forms hb hd (g u v) (g u w) (g v w)
  unfold VertexOk
  rw [e0, e4, e1, e2, e3]
  exact h

/-- The Gram determinant of three vectors of the length `T`. -/
@[expose] def gdetH (T x y z : ℝ) : ℝ := T ^ 3 + 2 * x * y * z - T * (x ^ 2 + y ^ 2 + z ^ 2)

/-- The first entry of the adjugate for vectors of the length `T`. -/
@[expose] def adj0H (T x y z b d : ℝ) : ℝ := (T ^ 2 - z ^ 2) + b * (y * z - T * x) + d * (x * z - T * y)

/-- The second entry. -/
@[expose] def adj1H (T x y z b d : ℝ) : ℝ := (y * z - T * x) + b * (T ^ 2 - y ^ 2) + d * (x * y - T * z)

/-- The third entry. -/
@[expose] def adj2H (T x y z b d : ℝ) : ℝ := (x * z - T * y) + b * (x * y - T * z) + d * (T ^ 2 - x ^ 2)

theorem gdetH_scale (T X Y Z : ℝ) : gdetH T (T * X) (T * Y) (T * Z) = T ^ 3 * gdet X Y Z := by
  unfold gdetH gdet
  ring

theorem adj0H_scale (T X Y Z b d : ℝ) : adj0H T (T * X) (T * Y) (T * Z) b d = T ^ 2 * adj0 X Y Z b d := by
  unfold adj0H adj0
  ring

theorem adj1H_scale (T X Y Z b d : ℝ) : adj1H T (T * X) (T * Y) (T * Z) b d = T ^ 2 * adj1 X Y Z b d := by
  unfold adj1H adj1
  ring

theorem adj2H_scale (T X Y Z b d : ℝ) : adj2H T (T * X) (T * Y) (T * Z) b d = T ^ 2 * adj2 X Y Z b d := by
  unfold adj2H adj2
  ring

/-- `VertexOk` from inequalities for the inner products times `T`. -/
theorem vertexOk_scaled {n : Nat} {c T : ℝ} {g : Nat → Nat → ℝ} {u v w : Nat} {b d : ℝ} (hT : 0 < T)
    (hb : b = 1 ∨ b = -1) (hd : d = 1 ∨ d = -1)
    (h : gdetH T (T * g u v) (T * g u w) (T * g v w) ≤ 0 ∨
      c ^ 2 * (T * (adj0H T (T * g u v) (T * g u w) (T * g v w) b d
        + b * adj1H T (T * g u v) (T * g u w) (T * g v w) b d
        + d * adj2H T (T * g u v) (T * g u w) (T * g v w) b d))
          ≤ gdetH T (T * g u v) (T * g u w) (T * g v w) ∨
      ∃ j, j < n ∧ gdetH T (T * g u v) (T * g u w) (T * g v w)
        < |adj0H T (T * g u v) (T * g u w) (T * g v w) b d * (T * g u j)
          + adj1H T (T * g u v) (T * g u w) (T * g v w) b d * (T * g v j)
          + adj2H T (T * g u v) (T * g u w) (T * g v w) b d * (T * g w j)|) :
    VertexOk n c g u v w b d := by
  have h3 : 0 < T ^ 3 := pow_pos hT 3
  have key : ∀ a0 a1 a2 p q r : ℝ, T ^ 2 * a0 * (T * p) + T ^ 2 * a1 * (T * q) + T ^ 2 * a2 * (T * r)
      = T ^ 3 * (a0 * p + a1 * q + a2 * r) := fun _ _ _ _ _ _ => by ring
  rw [gdetH_scale, adj0H_scale, adj1H_scale, adj2H_scale] at h
  refine vertexOk_of hb hd ?_
  rcases h with h | h | ⟨j, hj, h⟩
  · left
    by_contra hn
    have := mul_pos h3 (not_le.mp hn)
    linarith
  · right
    left
    by_contra hn
    have := mul_lt_mul_of_pos_left (not_le.mp hn) h3
    linarith
  · right
    right
    refine ⟨j, hj, ?_⟩
    rw [key, abs_mul, abs_of_pos h3] at h
    exact lt_of_mul_lt_mul_left h h3.le

/-- **The places of a further line.** A unit vector `y` with `|⟨y, x_i⟩| < c` for all `i` belongs to a vertex of
the polytope: a triple `u < v < w` and signs `σ`, `b`, `d` such that, with the inner products `g` of the vectors,
the Gram determinant `Δ` of the triple is positive, the vertex satisfies the conditions of all vectors, its norm
exceeds one, and `Δ ⟨y, x_j⟩` differs from `σ c (a₀ g_uj + a₁ g_vj + a₂ g_wj)` by at most the root of
`3 Δ (c² (a₀ + b a₁ + d a₂) - Δ)`: the vector lies near the vertex. -/
theorem room_places {n : Nat} {c : ℝ} {x : Nat → Fin 3 → ℝ} (hc : 0 < c) (hx : ∀ i, i < n → dot3 (x i) (x i) = 1)
    (hind : ∃ u v w, u < n ∧ v < n ∧ w < n ∧ det3 (x u) (x v) (x w) ≠ 0) {y : Fin 3 → ℝ} (hy1 : dot3 y y = 1)
    (hy : ∀ i, i < n → |dot3 y (x i)| < c) :
    ∃ u v w, u < v ∧ v < w ∧ w < n ∧ ∃ σ b d : ℝ, (σ = 1 ∨ σ = -1) ∧ (b = 1 ∨ b = -1) ∧ (d = 1 ∨ d = -1) ∧
      0 < gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) ∧
      (∀ j, j < n →
        |adj0 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x u) (x j)
          + adj1 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x v) (x j)
          + adj2 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x w) (x j)|
          ≤ gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w))) ∧
      gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w))
        < c ^ 2 * (adj0 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d
          + b * adj1 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d
          + d * adj2 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d) ∧
      ∀ j, j < n →
        (gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) * dot3 y (x j)
          - σ * c * (adj0 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x u) (x j)
            + adj1 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x v) (x j)
            + adj2 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x w) (x j))) ^ 2
          ≤ 3 * gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w))
            * (c ^ 2 * (adj0 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d
              + b * adj1 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d
              + d * adj2 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d)
              - gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w))) := by
  obtain ⟨z, u, v, w, σ, b, d, huv, hvw, hw, hσ, hb, hd, hdet, eu, ev, ew, hzP, hgt⟩ := near_vertex hc hind hy1 hy
  have hv' : v < n := lt_trans hvw hw
  have hu' : u < n := lt_trans huv hv'
  have sq : ∀ {a : ℝ}, (a = 1 ∨ a = -1) → a * a = 1 := by
    intro a ha
    rcases ha with rfl | rfl <;> norm_num
  have hσ2 := sq hσ
  have lin : ∀ A : Fin 3 → ℝ, dot3 (fun k => σ * z k) A = σ * dot3 z A := fun A => by unfold dot3; ring
  have hzz : dot3 (fun k => σ * z k) (fun k => σ * z k) = dot3 z z := by
    have e : dot3 (fun k => σ * z k) (fun k => σ * z k) = σ * σ * dot3 z z := by unfold dot3; ring
    rw [e, hσ2, one_mul]
  obtain ⟨hgpos, hnorm, hdot⟩ := vertex_identities (z := fun k => σ * z k) (c := c) (sq hb) (sq hd) hdet (hx u hu')
    (hx v hv') (hx w hw) (by rw [lin, eu]; linear_combination c * hσ2)
    (by rw [lin, ev]; linear_combination (b * c) * hσ2) (by rw [lin, ew]; linear_combination (d * c) * hσ2)
  obtain ⟨e0, e1, e2, e3, e4⟩ := signed_forms hb hd (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w))
  rw [e0] at hgpos
  rw [e0, e4, hzz] at hnorm
  -- the inner products of the vertex
  have hdot' : ∀ A : Fin 3 → ℝ, gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) * dot3 z A
      = σ * c * (adj0 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x u) A
        + adj1 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x v) A
        + adj2 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x w) A) := by
    intro A
    have t := hdot A
    rw [e0, e1, e2, e3, lin] at t
    linear_combination σ * t + (-(gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) * dot3 z A)) * hσ2
  -- the norm of the vertex exceeds one
  have hz1 : 1 < dot3 z z := by
    by_contra hn
    have hle := not_lt.mp hn
    have cs := dot3_sq_le z y
    rw [hy1, mul_one] at cs
    have : dot3 z y ≤ 1 := by nlinarith [sq_nonneg (dot3 z y - 1), dot3_self_nonneg z]
    linarith
  refine ⟨u, v, w, huv, hvw, hw, σ, b, d, hσ, hb, hd, hgpos, fun j hj => ?_, ?_, fun j hj => ?_⟩
  · -- the vertex satisfies the condition of `x_j`
    have t := congrArg abs (hdot' (x j))
    have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hgpos, hσa, one_mul, abs_of_pos hc] at t
    have t1 := mul_le_mul_of_nonneg_left (hzP j hj) hgpos.le
    have : c * |adj0 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x u) (x j)
        + adj1 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x v) (x j)
        + adj2 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x w) (x j)|
        ≤ c * gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) := by linarith
    exact le_of_mul_le_mul_left this hc
  · have := mul_lt_mul_of_pos_left hz1 hgpos
    linarith
  · -- the vector lies near the vertex
    have e : gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) * dot3 y (x j)
        - σ * c * (adj0 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x u) (x j)
          + adj1 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x v) (x j)
          + adj2 (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) b d * dot3 (x w) (x j))
        = gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) * dot3 (fun k => y k - z k) (x j) := by
      rw [← hdot' (x j)]
      unfold dot3
      ring
    rw [e, mul_pow]
    have cs := dot3_sq_le (fun k => y k - z k) (x j)
    rw [hx j hj, mul_one] at cs
    have en : dot3 (fun k => y k - z k) (fun k => y k - z k) = dot3 y y - 2 * dot3 z y + dot3 z z := by
      unfold dot3
      ring
    rw [en, hy1] at cs
    have hG2 : 0 ≤ gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) ^ 2 := sq_nonneg _
    have b1 : dot3 (fun k => y k - z k) (x j) ^ 2 ≤ 3 * (dot3 z z - 1) := by linarith
    have b2 := mul_le_mul_of_nonneg_left b1 hG2
    have e3' : gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) ^ 2 * (3 * (dot3 z z - 1))
        = 3 * gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w))
          * (gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w)) * dot3 z z
            - gdet (dot3 (x u) (x v)) (dot3 (x u) (x w)) (dot3 (x v) (x w))) := by ring
    rw [e3', hnorm] at b2
    exact b2

/-- `x` lies within `r` of `m`, and both have an absolute value of at most `B`. -/
@[expose] def Ap (B x m r : ℝ) : Prop := |x - m| ≤ r ∧ |x| ≤ B ∧ |m| ≤ B

theorem Ap.mul {B B' x m r y m' r' : ℝ} (h : Ap B x m r) (h' : Ap B' y m' r') :
    Ap (B * B') (x * y) (m * m') (B' * r + B * r') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hB : 0 ≤ B := le_trans (abs_nonneg _) h2
  have hr : 0 ≤ r := le_trans (abs_nonneg _) h1
  refine ⟨?_, ?_, ?_⟩
  · have e : x * y - m * m' = (x - m) * y + m * (y - m') := by ring
    rw [e]
    have t1 := abs_add_le ((x - m) * y) (m * (y - m'))
    rw [abs_mul, abs_mul] at t1
    have t2 := mul_le_mul h1 h2' (abs_nonneg y) hr
    have t3 := mul_le_mul h3 h1' (abs_nonneg (y - m')) hB
    linarith
  · rw [abs_mul]
    exact mul_le_mul h2 h2' (abs_nonneg y) hB
  · rw [abs_mul]
    exact mul_le_mul h3 h3' (abs_nonneg m') hB

/-- A nonnegative number with itself as its middle. -/
theorem Ap.const {T : ℝ} (hT : 0 ≤ T) : Ap T T T 0 :=
  ⟨by rw [sub_self, abs_zero], by rw [abs_of_nonneg hT], by rw [abs_of_nonneg hT]⟩

/-- The Gram determinant at the middles. -/
theorem gdetH_ap {B T x a r y b s z c t : ℝ} (hT : 0 ≤ T) (hx : Ap B x a r) (hy : Ap B y b s) (hz : Ap B z c t) :
    |gdetH T x y z - gdetH T a b c| ≤ (2 * B ^ 2 + 2 * T * B) * (r + s + t) := by
  have hT' := Ap.const hT
  obtain ⟨m1, m1'⟩ := abs_le.mp ((hx.mul hy).mul hz).1
  obtain ⟨m2, m2'⟩ := abs_le.mp ((hT'.mul hx).mul hx).1
  obtain ⟨m3, m3'⟩ := abs_le.mp ((hT'.mul hy).mul hy).1
  obtain ⟨m4, m4'⟩ := abs_le.mp ((hT'.mul hz).mul hz).1
  unfold gdetH
  rw [abs_le]
  constructor <;> linarith

/-- The square of the norm of a vertex, times the Gram determinant, at the middles. -/
theorem sigH_ap {B T x a r y b s z c t β δ : ℝ} (hT : 0 ≤ T) (hβ : β = 1 ∨ β = -1) (hδ : δ = 1 ∨ δ = -1)
    (hx : Ap B x a r) (hy : Ap B y b s) (hz : Ap B z c t) :
    |(adj0H T x y z β δ + β * adj1H T x y z β δ + δ * adj2H T x y z β δ)
      - (adj0H T a b c β δ + β * adj1H T a b c β δ + δ * adj2H T a b c β δ)|
      ≤ (6 * B + 2 * T) * (r + s + t) := by
  have hT' := Ap.const hT
  obtain ⟨xx1, xx2⟩ := abs_le.mp (hx.mul hx).1
  obtain ⟨yy1, yy2⟩ := abs_le.mp (hy.mul hy).1
  obtain ⟨zz1, zz2⟩ := abs_le.mp (hz.mul hz).1
  obtain ⟨yz1, yz2⟩ := abs_le.mp (hy.mul hz).1
  obtain ⟨xz1, xz2⟩ := abs_le.mp (hx.mul hz).1
  obtain ⟨xy1, xy2⟩ := abs_le.mp (hx.mul hy).1
  obtain ⟨tx1, tx2⟩ := abs_le.mp (hT'.mul hx).1
  obtain ⟨ty1, ty2⟩ := abs_le.mp (hT'.mul hy).1
  obtain ⟨tz1, tz2⟩ := abs_le.mp (hT'.mul hz).1
  unfold adj0H adj1H adj2H
  rw [abs_le]
  rcases hβ with rfl | rfl <;> rcases hδ with rfl | rfl <;> constructor <;> linarith

/-- The inner product of a vertex with a further vector, times the Gram determinant, at the middles. -/
theorem numH_ap {B T x a r y b s z c t g1 e1 r1 g2 e2 r2 g3 e3 r3 β δ : ℝ} (hT : 0 ≤ T)
    (hβ : β = 1 ∨ β = -1) (hδ : δ = 1 ∨ δ = -1) (hx : Ap B x a r) (hy : Ap B y b s) (hz : Ap B z c t)
    (h1 : Ap B g1 e1 r1) (h2 : Ap B g2 e2 r2) (h3 : Ap B g3 e3 r3) :
    |(adj0H T x y z β δ * g1 + adj1H T x y z β δ * g2 + adj2H T x y z β δ * g3)
      - (adj0H T a b c β δ * e1 + adj1H T a b c β δ * e2 + adj2H T a b c β δ * e3)|
      ≤ (T ^ 2 + 3 * B ^ 2 + 2 * T * B) * (r1 + r2 + r3) + (6 * B ^ 2 + 2 * T * B) * (r + s + t) := by
  have hT' := Ap.const hT
  obtain ⟨a1, a1'⟩ := abs_le.mp ((hT'.mul hT').mul h1).1
  obtain ⟨a2, a2'⟩ := abs_le.mp ((hz.mul hz).mul h1).1
  obtain ⟨a3, a3'⟩ := abs_le.mp ((hy.mul hz).mul h1).1
  obtain ⟨a4, a4'⟩ := abs_le.mp ((hT'.mul hx).mul h1).1
  obtain ⟨a5, a5'⟩ := abs_le.mp ((hx.mul hz).mul h1).1
  obtain ⟨a6, a6'⟩ := abs_le.mp ((hT'.mul hy).mul h1).1
  obtain ⟨b1, b1'⟩ := abs_le.mp ((hy.mul hz).mul h2).1
  obtain ⟨b2, b2'⟩ := abs_le.mp ((hT'.mul hx).mul h2).1
  obtain ⟨b3, b3'⟩ := abs_le.mp ((hT'.mul hT').mul h2).1
  obtain ⟨b4, b4'⟩ := abs_le.mp ((hy.mul hy).mul h2).1
  obtain ⟨b5, b5'⟩ := abs_le.mp ((hx.mul hy).mul h2).1
  obtain ⟨b6, b6'⟩ := abs_le.mp ((hT'.mul hz).mul h2).1
  obtain ⟨c1, c1'⟩ := abs_le.mp ((hx.mul hz).mul h3).1
  obtain ⟨c2, c2'⟩ := abs_le.mp ((hT'.mul hy).mul h3).1
  obtain ⟨c3, c3'⟩ := abs_le.mp ((hx.mul hy).mul h3).1
  obtain ⟨c4, c4'⟩ := abs_le.mp ((hT'.mul hz).mul h3).1
  obtain ⟨c5, c5'⟩ := abs_le.mp ((hT'.mul hT').mul h3).1
  obtain ⟨c6, c6'⟩ := abs_le.mp ((hx.mul hx).mul h3).1
  unfold adj0H adj1H adj2H
  rw [abs_le]
  rcases hβ with rfl | rfl <;> rcases hδ with rfl | rfl <;> constructor <;> linarith

/-- The norm of a vertex is at most one, from bounds at the middles: `S` is the square of the norm times the
Gram determinant `D`, both scaled, and `κ` bounds `c`. -/
theorem short_real {c κ T S Sp D Dm : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (hk : T * c ≤ 2 * κ) (h1 : 16 * S ≤ Sp)
    (h2 : 4 * κ ^ 2 * Sp ≤ T * Dm) (h3 : 0 ≤ Dm) (h4 : Dm ≤ 16 * D) : c ^ 2 * (T * S) ≤ D := by
  have a : c ^ 2 * (T * (16 * S)) ≤ c ^ 2 * (T * Sp) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hT.le) (sq_nonneg c)
  have key : c ^ 2 * (T * Sp) ≤ Dm := by
    by_cases hS : 0 ≤ Sp
    · have c1 : (T * c) ^ 2 ≤ (2 * κ) ^ 2 := pow_le_pow_left₀ (mul_nonneg hT.le hc) hk 2
      have c2 := mul_le_mul_of_nonneg_right c1 hS
      have c3 : T * (c ^ 2 * (T * Sp)) ≤ T * Dm := by
        have e : T * (c ^ 2 * (T * Sp)) = (T * c) ^ 2 * Sp := by ring
        rw [e]
        linarith
      exact le_of_mul_le_mul_left c3 hT
    · have : c ^ 2 * (T * Sp) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) (mul_nonpos_of_nonneg_of_nonpos hT.le (not_le.mp hS).le)
      linarith
  have e : c ^ 2 * (T * (16 * S)) = 16 * (c ^ 2 * (T * S)) := by ring
  rw [e] at a
  linarith

end LinePackings.Certificates.Map
