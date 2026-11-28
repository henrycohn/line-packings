module

public import LinePackings.DimensionThree.Eleven.RingGeometry
import LinePackings.DimensionThree.Eleven.PentagonCosineValues
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The eleven-line terminal realization after pentagonal symmetry

The two inner neighbors of an outer vertex already meet the pole at the
prescribed angle. Their other common contact is the point at the intervening
azimuth and latitude `height c`. One negative outer diagonal now forces
`c` to be the prescribed root. The same isometry identifies the entire code.
-/

@[expose] public section

namespace LinePackings.ElevenRing

private noncomputable def outerPoint (c : ℝ) (i : Fin 5) : Space 3 :=
  vector3 (Real.sqrt (1-(height c)^2) * Real.cos (2*(i : ℝ)*Real.pi/5))
    (Real.sqrt (1-(height c)^2) * Real.sin (2*(i : ℝ)*Real.pi/5)) (height c)

private theorem outer_unit {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) (i : Fin 5) :
    ‖outerPoint c i‖ = 1 := norm_latitude (by linarith only [radius_sq hc]) _

private theorem outer_ne_pole {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) (i : Fin 5) :
    elevenLines c 0 ≠ outerPoint c i := by
  have h : inner ℝ (elevenLines c 0) (outerPoint c i) = height c := by
    rw [elevenLines_pole, outerPoint, inner_vector3]
    ring
  intro heq
  rw [← heq, real_inner_self_eq_norm_sq, pole_unit, one_pow] at h
  exact (height_lt_one hc).ne h.symm

private theorem nearest {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) {i j : Fin 5}
    (hij : pentagonOddCosines i j = halfGapCos) :
    inner ℝ (elevenLines c (innerIndex j)) (outerPoint c i) = c := by
  rw [real_inner_comm (outerPoint c i), outerPoint, innerIndex, elevenLines_inner,
    inner_latitude, pentagon_odd_cosine_values, hij]
  linarith only [nearest_contact hc]

private theorem outer_diagonal {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) (i : Fin 5) :
    inner ℝ (outerPoint c i) (outerPoint c (i+2)) =
      (height c)^2 - (1-(height c)^2)*halfGapCos := by
  have h : pentagonEvenCosines i (i+2) = -halfGapCos := by fin_cases i <;> rfl
  simp only [outerPoint, inner_latitude, ← pow_two, radius_sq hc, pentagon_even_cosine_values, h]
  ring

/-- The signed terminal labeling lists the pole, the five inner vertices
and the five outer vertices. The coordinates of `elevenLines` start their outer ring
half a step before inner vertex zero. -/
private def modelOrder : Equiv.Perm (Fin 11) where
  toFun := Fin.cons 0 (Fin.append innerIndex (fun i => outerIndex (i+1)))
  invFun := Fin.cons 0 (Fin.append (fun i => innerIndex (i-1)) outerIndex)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem congruent_of_isometry {r : ℝ} {p : Space 3} {y z : Fin 5 → Space 3}
    (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (hp : U p = elevenLines r 0)
    (hy : ∀ i, U (y i) = elevenLines r (innerIndex i))
    (hz : ∀ i, U (z i) = elevenLines r (outerIndex (i+1))) :
    Congruent (Fin.cons p (Fin.append y z)) (elevenLines r) := by
  let X : Configuration 3 11 := Fin.cons p (Fin.append y z)
  have h (j : Fin 11) : U (X j) = elevenLines r (modelOrder j) := by
    refine Fin.cases hp (fun k => ?_) j
    refine Fin.addCases (m := 5) (n := 5) (fun i => ?_) (fun i => ?_) k
    · simpa only [X, modelOrder, Equiv.coe_fn_mk, Fin.cons_succ, Fin.append_left] using hy i
    · simpa only [X, modelOrder, Equiv.coe_fn_mk, Fin.cons_succ, Fin.append_right] using hz i
  refine ⟨U, modelOrder.symm, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
  change elevenLines r j = (1 : ℝ) • U (X (modelOrder.symm j))
  rw [one_smul, h, Equiv.apply_symm_apply]

/-- Reconstruction for the eleven-line terminal map in its signed cyclic
labeling. Its two positive contacts determine each outer vertex after the
pole angles have been identified. Only one outer diagonal is needed. -/
theorem realization_of_equal_pole_angles {c r : ℝ} (hr : IsRoot11 r)
    (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) {p : Space 3} {y z : Fin 5 → Space 3}
    (hp : ‖p‖ = 1) (hy : ∀ i, ‖y i‖ = 1) (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective y) (hpz : ∀ i, p ≠ z i)
    (hpy : ∀ i, inner ℝ p (y i) = c)
    (hyz : ∀ i, inner ℝ (y i) (z i) = c)
    (hyzNext : ∀ i, inner ℝ (y (i+1)) (z i) = c)
    (hzz : inner ℝ (z 0) (z 2) = -c)
    (hgap : ∀ i, InnerProductGeometry.angle (y i-c • p) (y (i+1)-c • p) = 2*Real.pi/5) :
    c = r ∧ Congruent (Fin.cons p (Fin.append y z)) (elevenLines r) := by
  obtain ⟨U, hpU, hyU⟩ := isometry_inner_of_equal_angles hc hp hy hinj hpy hgap
  have hzU (i : Fin 5) : U (z i) = outerPoint c (i+1) := by
    have habs := abs_gapDot_lt_one hc
    rw [← inner_succ hc i] at habs
    apply second_intersection_unique (inner_vertex_unit hc i) (inner_vertex_unit hc (i+1))
      habs (a := elevenLines c 0) (p := c) (q := c)
    · exact ⟨pole_unit c, (real_inner_comm _ _).trans (elevenLines_pole_inner _),
        (real_inner_comm _ _).trans (elevenLines_pole_inner _)⟩
    · rw [← hyU, ← hyU, U.norm_map, U.inner_map_map, U.inner_map_map]
      exact ⟨hz i, hyz i, hyzNext i⟩
    · refine ⟨outer_unit hc _, nearest hc ?_, nearest hc ?_⟩ <;> fin_cases i <;> rfl
    · rw [← hpU]
      exact U.injective.ne (hpz i)
    · exact outer_ne_pole hc _
  have h23 : inner ℝ (outerPoint c 1) (outerPoint c 3) = -c := by
    calc
      _ = inner ℝ (U (z 0)) (U (z 2)) := by rw [hzU 0, hzU 2]; rfl
      _ = -c := (U.inner_map_map _ _).trans hzz
  have hroot := eq_root_of_outer_diagonal hr hc ((outer_diagonal hc 1).symm.trans h23)
  refine ⟨hroot, ?_⟩
  subst c
  apply congruent_of_isometry U hpU hyU
  intro i
  rw [hzU, outerPoint, height_eq_elevenLatitude hr, outerIndex, elevenLines_outer]

end LinePackings.ElevenRing
