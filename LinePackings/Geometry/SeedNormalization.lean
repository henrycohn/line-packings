module

public import LinePackings.Geometry.Frames.SeedFrameContinuity
public import LinePackings.Congruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Continuous normalization of an actual independent unit seed

The carrier consists of configurations whose designated three vectors are
unit and have positive leading Gram minors. The seed values are computed
from those same vectors. Normalization preserves the entire configuration's
Gram matrix and is induced by an actual ambient orthogonal map.
-/

@[expose] public section

namespace LinePackings

noncomputable def seedGramData {N : ℕ} (e : Fin 3 → Fin N) (X : Configuration 3 N) :
    Fin 3 → ℝ := ![inner ℝ (X (e 0)) (X (e 1)), inner ℝ (X (e 0)) (X (e 2)),
      inner ℝ (X (e 1)) (X (e 2))]

abbrev SeededConfiguration {N : ℕ} (e : Fin 3 → Fin N) :=
  {X : Configuration 3 N // (∀ i : Fin 3, ‖X (e i)‖ = 1) ∧
    0 < 1-(seedGramData e X 0)^2 ∧
    0 < 1+2*(seedGramData e X 0)*(seedGramData e X 1)*(seedGramData e X 2)-
      (seedGramData e X 0)^2-(seedGramData e X 1)^2-(seedGramData e X 2)^2}

noncomputable def seedParameters {N : ℕ} {e : Fin 3 → Fin N}
    (X : SeededConfiguration e) : SeedGram := ⟨seedGramData e X.val, X.property.2⟩

theorem seedParameters_inner {N : ℕ} {e : Fin 3 → Fin N}
    (X : SeededConfiguration e) (i j : Fin 3) :
    inner ℝ (X.val (e i)) (X.val (e j)) = (seedParameters X).matrix i j := by
  have hnorm (k : Fin 3) : inner ℝ (X.val (e k)) (X.val (e k)) = 1 := by
    rw [real_inner_self_eq_norm_sq, X.property.1 k, one_pow]
  fin_cases i <;> fin_cases j <;>
    norm_num only [seedParameters, SeedGram.matrix, SeedGram.a, SeedGram.b, SeedGram.c,
      seedGramData, Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, hnorm, real_inner_comm]
  all_goals exact real_inner_comm _ _

noncomputable def seedNormalize {N : ℕ} {e : Fin 3 → Fin N}
    (X : SeededConfiguration e) : Configuration 3 N :=
  fun i => (seedParameters X).coordinates (fun j => inner ℝ (X.val (e j)) (X.val i))

theorem exists_seedNormalize_isometry {N : ℕ} {e : Fin 3 → Fin N}
    (X : SeededConfiguration e) :
    ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3, ∀ i, U (X.val i) = seedNormalize X i := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_gram_eq
    (fun i : Fin 3 => X.val (e i)) (seedParameters X).points
    (fun i j => (seedParameters_inner X i j).trans ((seedParameters X).points_inner i j).symm)
  refine ⟨U, fun i => ?_⟩
  symm
  apply ((seedParameters X).coordinates_eq_iff _ _).mpr
  intro j
  rw [← hU j, U.inner_map_map]

theorem seedNormalize_seed {N : ℕ} {e : Fin 3 → Fin N}
    (X : SeededConfiguration e) (i : Fin 3) :
    seedNormalize X (e i) = (seedParameters X).points i := by
  apply ((seedParameters X).coordinates_eq_iff _ _).mpr
  intro j
  rw [(seedParameters X).points_inner, seedParameters_inner]

theorem seedNormalize_gauge {N : ℕ} {e : Fin 3 → Fin N}
    (X : SeededConfiguration e) :
    seedNormalize X (e 0) 1 = 0 ∧ seedNormalize X (e 0) 2 = 0 ∧
      seedNormalize X (e 1) 2 = 0 := by
  rw [seedNormalize_seed X 0, seedNormalize_seed X 1, SeedGram.points_zero, SeedGram.points_one]
  exact ⟨rfl, rfl, rfl⟩

theorem congruent_seedNormalize {N : ℕ} {e : Fin 3 → Fin N}
    (X : SeededConfiguration e) : Congruent X.val (seedNormalize X) := by
  obtain ⟨U, hU⟩ := exists_seedNormalize_isometry X
  refine ⟨U, Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
  simpa only [Equiv.refl_apply, one_smul] using (hU i).symm

theorem gram_seedNormalize {N : ℕ} {e : Fin 3 → Fin N}
    (X : SeededConfiguration e) : gram (seedNormalize X) = gram X.val := by
  obtain ⟨U, hU⟩ := exists_seedNormalize_isometry X
  ext i j
  change inner ℝ (seedNormalize X i) (seedNormalize X j) = inner ℝ (X.val i) (X.val j)
  rw [← hU i, ← hU j, U.inner_map_map]

theorem coherence_seedNormalize {N : ℕ} {e : Fin 3 → Fin N}
    (X : SeededConfiguration e) : coherence (seedNormalize X) = coherence X.val :=
  (congruent_seedNormalize X).coherence_eq.symm

theorem continuous_seedGramData {N : ℕ} (e : Fin 3 → Fin N) :
    Continuous (seedGramData e : Configuration 3 N → Fin 3 → ℝ) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [seedGramData, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> fun_prop

theorem continuous_seedParameters {N : ℕ} (e : Fin 3 → Fin N) :
    Continuous (seedParameters : SeededConfiguration e → SeedGram) :=
  ((continuous_seedGramData e).comp continuous_subtype_val).subtype_mk (fun X => X.property.2)

theorem continuous_seedNormalize {N : ℕ} (e : Fin 3 → Fin N) :
    Continuous (seedNormalize : SeededConfiguration e → Configuration 3 N) := by
  apply continuous_pi
  intro i
  have hx (k : Fin N) : Continuous (fun X : SeededConfiguration e => X.val k) :=
    (continuous_apply k).comp continuous_subtype_val
  have hr : Continuous (fun X : SeededConfiguration e =>
      fun j : Fin 3 => inner ℝ (X.val (e j)) (X.val i)) := by
    apply continuous_pi
    intro j
    exact (hx (e j)).inner (hx i)
  have hp : Continuous (fun X : SeededConfiguration e =>
      (seedParameters X, fun j : Fin 3 => inner ℝ (X.val (e j)) (X.val i))) :=
    (continuous_seedParameters e).prodMk hr
  simpa only [seedNormalize, Function.comp_def] using SeedGram.continuous_coordinates.comp hp

end LinePackings
