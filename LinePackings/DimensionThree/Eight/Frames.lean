module

public import LinePackings.Geometry.SeedNormalization
public import LinePackings.DimensionThree.Eight.Stress
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The actual eight-line configuration in the positive seed frame

The parameter is the prescribed root, so every denominator and square root
is proved valid on the complete public carrier. The reference is the unique
solution of the three displayed Gram-column equations. Its feasibility and
entire Gram matrix are obtained from the already proved realization and an
actual orthogonal normalization, not assumed as certificate inputs.
-/

@[expose] public section

namespace LinePackings

abbrev EightRoot := {c : ℝ // IsRoot8 c}

def eightSeedIndex : Fin 3 → Fin 8 := Fin.castLE (by decide : 3 ≤ 8)

noncomputable def eightSeedInner (r : EightRoot) : ℝ := gram8 r.val 0 1

theorem eightSeedInner_eq_value (r : EightRoot) :
    eightSeedInner r = PolynomialCertificate.value (EightPolynomialData.coefficients 0) r.val := by
  simpa only [eightSeedInner, EightPolynomialData.gramCoefficients, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using gram8_eq_value r.property 0 1

theorem eightSeedInner_bounds (r : EightRoot) : 0 < eightSeedInner r ∧ eightSeedInner r < 17/100 := by
  open PolynomialCertificate in
  have hb := value_mem_interval (EightPolynomialData.coefficients 0)
    (647588978734/1000000000000) (647588978735/1000000000000) r.val (by norm_num)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root8_narrow r.property).1])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root8_narrow r.property).2])
  have hlo : 0 < (PolynomialCertificate.interval (EightPolynomialData.coefficients 0)
      (647588978734/1000000000000) (647588978735/1000000000000)).1 := by decide +kernel
  have hhi : (PolynomialCertificate.interval (EightPolynomialData.coefficients 0)
      (647588978734/1000000000000) (647588978735/1000000000000)).2 < (17/100:ℚ) := by decide +kernel
  rw [eightSeedInner_eq_value]
  exact ⟨lt_of_lt_of_le (by exact_mod_cast hlo) hb.1,
    lt_of_le_of_lt hb.2 (by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hhi)⟩

noncomputable def eightSeedGram (r : EightRoot) : SeedGram := by
  let a := eightSeedInner r
  have ha := eightSeedInner_bounds r
  have ha2 : a^2 < (1/5:ℝ)^2 :=
    (sq_lt_sq₀ ha.1.le (by norm_num)).mpr (lt_trans ha.2 (by norm_num))
  have hc0 : 0 ≤ r.val := by linarith only [r.property.1]
  have hc1 : r.val < 2/3 := by linarith only [r.property.2.1]
  have hc2 : r.val^2 < (2/3:ℝ)^2 := (sq_lt_sq₀ hc0 (by norm_num)).mpr hc1
  have hprod : a^2*r.val ≤ a^2 := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show r.val ≤ 1 by linarith only [hc1]) (sq_nonneg a)
  refine ⟨![a, a, -r.val], ?_, ?_⟩
  · change 0 < 1-a^2
    linarith only [ha2]
  · change 0 < 1+2*a*a*(-r.val)-a^2-a^2-(-r.val)^2
    nlinarith only [ha2, hc2, hprod]

theorem eightSeedGram_matrix (r : EightRoot) (i j : Fin 3) :
    gram8 r.val (eightSeedIndex i) (eightSeedIndex j) = (eightSeedGram r).matrix i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem eight_seed_data {r : EightRoot} (P : Configuration 3 8) (hP : gram P = gram8 r.val) :
    seedGramData eightSeedIndex P = (eightSeedGram r).val := by
  have hi (i j : Fin 8) : inner ℝ (P i) (P j) = gram8 r.val i j :=
    congrArg (fun G => G i j) hP
  ext k
  fin_cases k <;> simp only [seedGramData, Matrix.cons_val_zero', Matrix.cons_val_succ',
    hi] <;> rfl

noncomputable def eightFrame (r : EightRoot) : Configuration 3 8 :=
  fun i => (eightSeedGram r).coordinates (fun j => gram8 r.val (eightSeedIndex j) i)

theorem eightFrame_inner (r : EightRoot) (i : Fin 8) (j : Fin 3) :
    inner ℝ ((eightSeedGram r).points j) (eightFrame r i) = gram8 r.val (eightSeedIndex j) i :=
  (eightSeedGram r).coordinates_inner _ j

theorem eightFrame_eq_iff (r : EightRoot) (X : Configuration 3 8) :
    eightFrame r = X ↔ ∀ i j, inner ℝ ((eightSeedGram r).points j) (X i) =
      gram8 r.val (eightSeedIndex j) i := by
  constructor
  · intro h
    rw [← h]
    exact eightFrame_inner r
  · intro h
    funext i
    exact ((eightSeedGram r).coordinates_eq_iff _ _).mpr (h i)

theorem eightFrame_eq_formula (r : EightRoot) (i : Fin 8) :
    eightFrame r i = vector3 (gram8 r.val 0 i)
      ((gram8 r.val 1 i-(eightSeedGram r).a*gram8 r.val 0 i)/(eightSeedGram r).q)
      ((gram8 r.val 2 i-(eightSeedGram r).b*gram8 r.val 0 i-
        (eightSeedGram r).h*((gram8 r.val 1 i-(eightSeedGram r).a*gram8 r.val 0 i)/
          (eightSeedGram r).q))/(eightSeedGram r).t) :=
  (eightSeedGram r).coordinates_eq_formula _

theorem eightFrame_seed (r : EightRoot) (i : Fin 3) :
    eightFrame r (eightSeedIndex i) = (eightSeedGram r).points i := by
  apply ((eightSeedGram r).coordinates_eq_iff _ _).mpr
  intro j
  rw [(eightSeedGram r).points_inner, eightSeedGram_matrix]

theorem eightFrame_zero (r : EightRoot) : eightFrame r 0 = vector3 1 0 0 :=
  (eightFrame_seed r 0).trans (SeedGram.points_zero _)

theorem eightFrame_one (r : EightRoot) :
    eightFrame r 1 = vector3 (eightSeedGram r).a (eightSeedGram r).q 0 :=
  (eightFrame_seed r 1).trans (SeedGram.points_one _)

theorem eightFrame_two (r : EightRoot) :
    eightFrame r 2 = vector3 (eightSeedGram r).b (eightSeedGram r).h (eightSeedGram r).t :=
  (eightFrame_seed r 2).trans (SeedGram.points_two _)

theorem seedNormalize_of_gram8 (r : EightRoot) (X : SeededConfiguration eightSeedIndex)
    (hX : gram X.val = gram8 r.val) : seedNormalize X = eightFrame r := by
  have hp : seedParameters X = eightSeedGram r := by
    apply Subtype.ext
    exact eight_seed_data X.val hX
  funext i
  unfold seedNormalize eightFrame
  rw [hp]
  apply congrArg (fun z : Fin 3 → ℝ => (eightSeedGram r).coordinates z)
  funext j
  exact congrArg (fun G => G (eightSeedIndex j) i) hX

theorem eightFrame_realization (r : EightRoot) :
    IsLinePacking (eightFrame r) ∧ gram (eightFrame r) = gram8 r.val ∧
      coherence (eightFrame r) = r.val := by
  obtain ⟨P, hP, hg, hc⟩ := exists_eightLines r.property
  let X : SeededConfiguration eightSeedIndex := ⟨P, (fun k => hP.1 _), by
    rw [eight_seed_data P hg]
    exact (eightSeedGram r).property⟩
  have hn : seedNormalize X = eightFrame r := seedNormalize_of_gram8 r X hg
  have hcong : Congruent P (eightFrame r) := by
    simpa only [hn] using congruent_seedNormalize X
  have hcoh : coherence (eightFrame r) = r.val := hcong.coherence_eq.symm.trans hc
  have hunit : ∀ i, ‖eightFrame r i‖ = 1 := by
    obtain ⟨U, hU⟩ := exists_seedNormalize_isometry X
    intro i
    rw [← hn, ← hU i, U.norm_map]
    exact hP.1 i
  have hgram : gram (eightFrame r) = gram8 r.val := by
    have h := gram_seedNormalize X
    change gram (seedNormalize X) = gram P at h
    rwa [hn, hg] at h
  exact ⟨isLinePacking_of_coherence_lt_one _ hunit
    (by rw [hcoh]; linarith only [r.property.2.1]), hgram, hcoh⟩

theorem gramMatches_eightFrame_iff (r : EightRoot) (X : Configuration 3 8) :
    GramMatches X (gram8 r.val) ↔ Congruent X (eightFrame r) := by
  rw [← (eightFrame_realization r).2.1]
  exact gramMatches_gram_iff_congruent X (eightFrame r)

end LinePackings
