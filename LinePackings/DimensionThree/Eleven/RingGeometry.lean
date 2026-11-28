module

public import LinePackings.DimensionThree.Eleven.RingParameters
public import LinePackings.DimensionThree.Eleven.Construction
public import LinePackings.Geometry.Circles.TwoCircleReconstruction
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import LinePackings.Geometry.EquilateralQuadrilaterals
import LinePackings.Geometry.Gram.GramCongruence
import LinePackings.DimensionThree.Eleven.PentagonCosineValues
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Reconstruction of the regular pentagon at the pole

Fix the pole and the first two neighbors by an orthogonal transformation.
Every subsequent neighbor is the other intersection of two circles, one
about the pole and one about the preceding vertex.
-/

@[expose] public section

namespace LinePackings.ElevenRing

/-- On the unit sphere, two prescribed scalar products with independent unit
vectors leave at most two choices. Once one of the choices is excluded,
the other is unique. -/
theorem second_intersection_unique {u v : Space 3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : |inner ℝ u v| < 1) {p q : ℝ} {a b x : Space 3}
    (ha : ‖a‖ = 1 ∧ inner ℝ u a = p ∧ inner ℝ v a = q)
    (hb : ‖b‖ = 1 ∧ inner ℝ u b = p ∧ inner ℝ v b = q)
    (hx : ‖x‖ = 1 ∧ inner ℝ u x = p ∧ inner ℝ v x = q)
    (hna : a ≠ b) (hnx : a ≠ x) : b = x := by
  let g := inner ℝ u v
  let d := 1-g^2
  let r := 1-p^2-((q-g*p)/Real.sqrt d)^2
  let points (s : Bool) := ((p-g*q)/d) • u + ((q-g*p)/d) • v +
    (if s then -Real.sqrt (r/d) else Real.sqrt (r/d)) • spaceCross u v
  have cover (w : Space 3) (hw : ‖w‖ = 1 ∧ inner ℝ u w = p ∧ inner ℝ v w = q) :
      ∃ s, w = points s := by
    obtain ⟨_, s, hs, _⟩ := exists_eq_two_circle_reconstruction hw.1 hu hv huv
    rw [(real_inner_comm u w).trans hw.2.1, (real_inner_comm v w).trans hw.2.2] at hs
    exact ⟨s, hs⟩
  obtain ⟨i, hi⟩ := cover a ha
  obtain ⟨j, hj⟩ := cover b hb
  obtain ⟨k, hk⟩ := cover x hx
  have hij (e : i = j) : False := hna (hi.trans ((congrArg points e).trans hj.symm))
  have hik (e : i = k) : False := hnx (hi.trans ((congrArg points e).trans hk.symm))
  have hjk : j = k := by cases i <;> cases j <;> cases k <;> simp_all
  exact hj.trans ((congrArg points hjk).trans hk.symm)

abbrev innerIndex (i : Fin 5) : Fin 11 := (Fin.natAdd 5 i).succ
abbrev outerIndex (i : Fin 5) : Fin 11 := (Fin.castAdd 5 i).succ

noncomputable def gapDot (c : ℝ) : ℝ := (1-c^2)*((Real.sqrt 5-1)/4) + c^2

theorem inner_vertex_unit {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) (i : Fin 5) :
    ‖elevenLines c (innerIndex i)‖ = 1 := by
  rw [innerIndex, elevenLines_inner]
  apply norm_latitude
  linarith only [Real.sq_sqrt (one_sub_sq_pos hc).le]

private theorem inner_pair {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) (i j : Fin 5) :
    inner ℝ (elevenLines c (innerIndex i)) (elevenLines c (innerIndex j)) =
      (1-c^2)*pentagonEvenCosines i j + c^2 := by
  simp only [innerIndex, elevenLines_inner, inner_latitude, ← pow_two, Real.sq_sqrt (one_sub_sq_pos hc).le]
  rw [show (2*(i : ℝ)+1)*Real.pi/5-(2*(j : ℝ)+1)*Real.pi/5 =
      2*(i : ℝ)*Real.pi/5-2*(j : ℝ)*Real.pi/5 by ring, pentagon_even_cosine_values]

theorem inner_succ {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) (i : Fin 5) :
    inner ℝ (elevenLines c (innerIndex i)) (elevenLines c (innerIndex (i+1))) = gapDot c := by
  have h : pentagonEvenCosines i (i+1) = (Real.sqrt 5-1)/4 := by fin_cases i <;> rfl
  rw [inner_pair hc, h]
  rfl

theorem abs_gapDot_lt_one {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) :
    |gapDot c| < 1 := by
  have hs := sqrt_five_bounds
  have h := one_sub_sq_pos hc
  change |(1-c^2)*((Real.sqrt 5-1)/4) + c^2| < 1
  rw [abs_of_nonneg (add_nonneg (mul_nonneg h.le (by linarith only [hs.1])) (sq_nonneg _))]
  linarith only [mul_lt_mul_of_pos_left (show (Real.sqrt 5-1)/4 < 1 by linarith only [hs.2]) h]

private theorem inner_skip_ne {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) (i : Fin 5) :
    elevenLines c (innerIndex i) ≠ elevenLines c (innerIndex (i+2)) := by
  have h : pentagonEvenCosines i (i+2) = -halfGapCos := by fin_cases i <;> rfl
  have hpair := inner_pair hc i (i+2)
  intro heq
  rw [← heq, real_inner_self_eq_norm_sq, inner_vertex_unit hc, one_pow, h] at hpair
  have hh := one_sub_sq_pos hc
  linarith only [hpair, hh, mul_pos hh halfGapCos_pos]

/-- The cosine of a pole angle gives the inner product of its two neighbors. -/
theorem gapDot_of_pole_angle {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1)
    {p y z : Space 3} (hp : ‖p‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hpy : inner ℝ p y = c) (hpz : inner ℝ p z = c)
    (hgap : InnerProductGeometry.angle (y-c • p) (z-c • p) = 2*Real.pi/5) :
    inner ℝ y z = gapDot c := by
  have h := cos_equal_contact_corner hp hy hz hpy hpz
  rw [hgap, cos_two_pi_div_five] at h
  have he := (eq_div_iff (one_sub_sq_pos hc).ne').mp h
  unfold gapDot
  linarith only [he]

theorem pole_unit (c : ℝ) : ‖elevenLines c 0‖ = 1 := by
  rw [elevenLines_pole]
  exact norm_vector3_eq_one (by norm_num)

private theorem align_pair {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1)
    {p : Space 3} {y : Fin 5 → Space 3} (hp : ‖p‖ = 1) (hy : ∀ i, ‖y i‖ = 1)
    (hpy : ∀ i, inner ℝ p (y i) = c) (h01 : inner ℝ (y 0) (y 1) = gapDot c) :
    ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3, U p = elevenLines c 0 ∧
      U (y 0) = elevenLines c (innerIndex 0) ∧ U (y 1) = elevenLines c (innerIndex 1) := by
  let A : Configuration 3 3 := ![p, y 0, y 1]
  let B : Configuration 3 3 := ![elevenLines c 0, elevenLines c (innerIndex 0), elevenLines c (innerIndex 1)]
  have hnormA (i : Fin 3) : ‖A i‖ = 1 := by
    fin_cases i
    · exact hp
    · exact hy 0
    · exact hy 1
  have hnormB (i : Fin 3) : ‖B i‖ = 1 := by
    fin_cases i
    · exact pole_unit c
    · exact inner_vertex_unit hc 0
    · exact inner_vertex_unit hc 1
  have hpair (i : Fin 5) := (hpy i).trans (elevenLines_pole_inner (c := c) i).symm
  have hinner : inner ℝ (y 0) (y 1) = inner ℝ (elevenLines c (innerIndex 0))
      (elevenLines c (innerIndex 1)) := h01.trans (inner_succ hc 0).symm
  have diag (i : Fin 3) : inner ℝ (A i) (A i) = inner ℝ (B i) (B i) := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnormA, hnormB]
  have flip {a b u v : Space 3} (h : inner ℝ a b = inner ℝ u v) :
      inner ℝ b a = inner ℝ v u := (real_inner_comm a b).trans (h.trans (real_inner_comm v u))
  have hgram (i j : Fin 3) : inner ℝ (A i) (A j) = inner ℝ (B i) (B j) := by
    fin_cases i <;> fin_cases j
    · exact diag 0
    · exact hpair 0
    · exact hpair 1
    · exact flip (hpair 0)
    · exact diag 1
    · exact hinner
    · exact flip (hpair 1)
    · exact flip hinner
    · exact diag 2
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_gram_eq A B hgram
  exact ⟨U, hU 0, hU 1, hU 2⟩

/-- A five-cycle of distinct neighbors with equal pole angles is the regular
inner pentagon, with a single orthogonal map for all six vectors. -/
theorem isometry_inner_of_equal_angles {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1)
    {p : Space 3} {y : Fin 5 → Space 3} (hp : ‖p‖ = 1) (hy : ∀ i, ‖y i‖ = 1)
    (hinj : Function.Injective y) (hpy : ∀ i, inner ℝ p (y i) = c)
    (hgap : ∀ i, InnerProductGeometry.angle (y i-c • p) (y (i+1)-c • p) = 2*Real.pi/5) :
    ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3, U p = elevenLines c 0 ∧
      ∀ i, U (y i) = elevenLines c (innerIndex i) := by
  have hyAdj (i : Fin 5) := gapDot_of_pole_angle hc hp (hy i) (hy (i+1)) (hpy i) (hpy (i+1)) (hgap i)
  obtain ⟨U, hpU, h0, h1⟩ := align_pair hc hp hy hpy (hyAdj 0)
  let I (i : Fin 5) := U (y i) = elevenLines c (innerIndex i)
  have step (i : Fin 5) (hprev : I i) (hcur : I (i+1)) : I (i+2) := by
    let R := fun j : Fin 5 => elevenLines c (innerIndex j)
    have hP : |inner ℝ (elevenLines c 0) (R (i+1))| < 1 := by
      rw [show inner ℝ (elevenLines c 0) (R (i+1)) = c from elevenLines_pole_inner _]
      exact abs_lt.mpr ⟨by linarith only [hc.1], hc.2⟩
    have succ2 : (i+1)+1 = i+2 := add_assoc i 1 1
    apply second_intersection_unique (pole_unit c) (inner_vertex_unit hc (i+1)) hP
      (p := c) (q := gapDot c) (a := R i)
    · exact ⟨inner_vertex_unit hc i, elevenLines_pole_inner _, (real_inner_comm _ _).trans (inner_succ hc i)⟩
    · refine ⟨(U.norm_map _).trans (hy _), ?_, ?_⟩
      · rw [← hpU, U.inner_map_map, hpy]
      · change inner ℝ (R (i+1)) (U (y (i+2))) = gapDot c
        rw [← show U (y (i+1)) = R (i+1) from hcur, U.inner_map_map, ← succ2, hyAdj]
    · exact ⟨inner_vertex_unit hc _, elevenLines_pole_inner _, succ2 ▸ inner_succ hc (i+1)⟩
    · rw [← show U (y i) = R i from hprev]
      exact U.injective.ne (hinj.ne ((by decide : ∀ j : Fin 5, j ≠ j+2) i))
    · exact inner_skip_ne hc i
  have h2 := step 0 h0 h1
  have h3 := step 1 h1 h2
  have h4 := step 2 h2 h3
  refine ⟨U, hpU, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end LinePackings.ElevenRing
