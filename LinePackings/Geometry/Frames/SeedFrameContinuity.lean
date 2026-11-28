module

public import LinePackings.Geometry.Frames.SeedFrames
import Mathlib.Tactic.FunProp

/-! # Continuity of the positive-height seed coordinates on their full valid domain -/

public section

namespace LinePackings.SeedGram

theorem continuous_a : Continuous (a : SeedGram → ℝ) :=
  (continuous_apply 0).comp continuous_subtype_val

theorem continuous_b : Continuous (b : SeedGram → ℝ) :=
  (continuous_apply 1).comp continuous_subtype_val

theorem continuous_c : Continuous (c : SeedGram → ℝ) :=
  (continuous_apply 2).comp continuous_subtype_val

theorem continuous_q : Continuous (q : SeedGram → ℝ) :=
  (continuous_const.sub (continuous_a.pow 2)).sqrt

theorem continuous_h : Continuous (h : SeedGram → ℝ) :=
  (continuous_c.sub (continuous_a.mul continuous_b)).div continuous_q (fun g => g.q_pos.ne')

theorem continuous_t : Continuous (t : SeedGram → ℝ) :=
  ((continuous_const.sub (continuous_b.pow 2)).sub (continuous_h.pow 2)).sqrt

private theorem continuous_vector3 {α : Type*} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun x => vector3 (f₀ x) (f₁ x) (f₂ x)) := by
  unfold vector3
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

theorem continuous_points : Continuous (points : SeedGram → Configuration 3 3) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_vector3 continuous_a continuous_q continuous_const
  · exact continuous_vector3 continuous_b continuous_h continuous_t

theorem continuous_coordinates :
    Continuous (fun p : SeedGram × (Fin 3 → ℝ) => p.1.coordinates p.2) := by
  simp only [coordinates_eq_formula]
  have ha : Continuous (fun p : SeedGram × (Fin 3 → ℝ) => p.1.a) := continuous_a.comp continuous_fst
  have hb : Continuous (fun p : SeedGram × (Fin 3 → ℝ) => p.1.b) := continuous_b.comp continuous_fst
  have hq : Continuous (fun p : SeedGram × (Fin 3 → ℝ) => p.1.q) := continuous_q.comp continuous_fst
  have hh : Continuous (fun p : SeedGram × (Fin 3 → ℝ) => p.1.h) := continuous_h.comp continuous_fst
  have ht : Continuous (fun p : SeedGram × (Fin 3 → ℝ) => p.1.t) := continuous_t.comp continuous_fst
  have hr (i : Fin 3) : Continuous (fun p : SeedGram × (Fin 3 → ℝ) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have h₁ : Continuous (fun p : SeedGram × (Fin 3 → ℝ) => (p.2 1-p.1.a*p.2 0)/p.1.q) :=
    ((hr 1).sub (ha.mul (hr 0))).div hq (fun p => p.1.q_pos.ne')
  have h₂ : Continuous (fun p : SeedGram × (Fin 3 → ℝ) =>
      (p.2 2-p.1.b*p.2 0-p.1.h*((p.2 1-p.1.a*p.2 0)/p.1.q))/p.1.t) :=
    (((hr 2).sub (hb.mul (hr 0))).sub (hh.mul h₁)).div ht (fun p => p.1.t_pos.ne')
  exact continuous_vector3 (hr 0) h₁ h₂

end LinePackings.SeedGram
