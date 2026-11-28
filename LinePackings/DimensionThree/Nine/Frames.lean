module

public import LinePackings.DimensionThree.Nine.Forms
public import LinePackings.Geometry.SeedNormalization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Positive-height reference frames for both nine-line classes

Both source Gram forms use the same first-three label convention. Their
seed minors are derived from the actual root bounds. The existing actual
realizations and orthogonal normalization produce all frame properties.
-/

@[expose] public section

namespace LinePackings

def nineSeedIndex : Fin 3 → Fin 9 := Fin.castLE (by decide : 3 ≤ 9)

noncomputable def nineSeedGram (second : Bool) (r : NineRoot) : SeedGram := by
  let a := (13*r.val^2-4*r.val-3)/2
  obtain ⟨hc0,hc1⟩ := root9_bounds r.property
  obtain ⟨ha,hab,hb,hD⟩ := nine_parameter_bounds r.property
  have hq : 0 < 1-r.val^2 := by
    have h := mul_pos (show 0 < 1-r.val by linarith only [hc1])
      (show 0 < 1+r.val by linarith only [hc0])
    nlinarith only [h]
  have hp : 0 < (1-a)*(1+a-2*r.val^2) :=
    mul_pos (by dsimp [a]; linarith only [hab,hb]) hD
  cases second
  · refine ⟨![-r.val,-a,r.val], ?_, ?_⟩
    · change 0 < 1-(-r.val)^2
      simpa only [neg_sq] using hq
    · change 0 < 1+2*(-r.val)*(-a)*r.val-(-r.val)^2-(-a)^2-r.val^2
      nlinarith only [hp]
  · refine ⟨![r.val,r.val,a], hq, ?_⟩
    change 0 < 1+2*r.val*r.val*a-r.val^2-r.val^2-a^2
    nlinarith only [hp]

theorem nineSeedGram_matrix (second : Bool) (r : NineRoot) (i j : Fin 3) :
    nineGram second r.val (nineSeedIndex i) (nineSeedIndex j) =
      (nineSeedGram second r).matrix i j := by
  cases second <;> fin_cases i <;> fin_cases j <;> rfl

theorem nine_seed_data {second : Bool} {r : NineRoot} (P : Configuration 3 9)
    (hP : gram P = nineGram second r.val) :
    seedGramData nineSeedIndex P = (nineSeedGram second r).val := by
  have hi (i j : Fin 9) : inner ℝ (P i) (P j) = nineGram second r.val i j :=
    congrArg (fun G => G i j) hP
  ext k
  cases second <;> fin_cases k <;>
    simp only [seedGramData, Matrix.cons_val_zero', Matrix.cons_val_succ',hi] <;> rfl

noncomputable def nineFrame (second : Bool) (r : NineRoot) : Configuration 3 9 :=
  fun i => (nineSeedGram second r).coordinates (fun j => nineGram second r.val (nineSeedIndex j) i)

theorem nineFrame_inner (second : Bool) (r : NineRoot) (i : Fin 9) (j : Fin 3) :
    inner ℝ ((nineSeedGram second r).points j) (nineFrame second r i) =
      nineGram second r.val (nineSeedIndex j) i :=
  (nineSeedGram second r).coordinates_inner _ j

theorem nineFrame_eq_iff (second : Bool) (r : NineRoot) (X : Configuration 3 9) :
    nineFrame second r = X ↔ ∀ i j, inner ℝ ((nineSeedGram second r).points j) (X i) =
      nineGram second r.val (nineSeedIndex j) i := by
  constructor
  · intro h
    rw [← h]
    exact nineFrame_inner second r
  · intro h
    funext i
    exact ((nineSeedGram second r).coordinates_eq_iff _ _).mpr (h i)

theorem nineFrame_eq_formula (second : Bool) (r : NineRoot) (i : Fin 9) :
    nineFrame second r i = vector3 (nineGram second r.val 0 i)
      ((nineGram second r.val 1 i-(nineSeedGram second r).a*nineGram second r.val 0 i)/(nineSeedGram second r).q)
      ((nineGram second r.val 2 i-(nineSeedGram second r).b*nineGram second r.val 0 i-
        (nineSeedGram second r).h*((nineGram second r.val 1 i-(nineSeedGram second r).a*nineGram second r.val 0 i)/
          (nineSeedGram second r).q))/(nineSeedGram second r).t) :=
  (nineSeedGram second r).coordinates_eq_formula _

theorem nineFrame_seed (second : Bool) (r : NineRoot) (i : Fin 3) :
    nineFrame second r (nineSeedIndex i) = (nineSeedGram second r).points i := by
  apply ((nineSeedGram second r).coordinates_eq_iff _ _).mpr
  intro j
  rw [(nineSeedGram second r).points_inner, nineSeedGram_matrix]

theorem nineFrame_zero (second : Bool) (r : NineRoot) : nineFrame second r 0 = vector3 1 0 0 :=
  (nineFrame_seed second r 0).trans (SeedGram.points_zero _)

theorem nineFrame_one (second : Bool) (r : NineRoot) :
    nineFrame second r 1 = vector3 (nineSeedGram second r).a (nineSeedGram second r).q 0 :=
  (nineFrame_seed second r 1).trans (SeedGram.points_one _)

theorem nineFrame_two (second : Bool) (r : NineRoot) :
    nineFrame second r 2 = vector3 (nineSeedGram second r).b (nineSeedGram second r).h (nineSeedGram second r).t :=
  (nineFrame_seed second r 2).trans (SeedGram.points_two _)

theorem seedNormalize_of_nineGram (second : Bool) (r : NineRoot) (X : SeededConfiguration nineSeedIndex)
    (hX : gram X.val = nineGram second r.val) : seedNormalize X = nineFrame second r := by
  have hp : seedParameters X = nineSeedGram second r := by
    apply Subtype.ext
    exact nine_seed_data X.val hX
  funext i
  unfold seedNormalize nineFrame
  rw [hp]
  apply congrArg (fun z : Fin 3 → ℝ => (nineSeedGram second r).coordinates z)
  funext j
  exact congrArg (fun G => G (nineSeedIndex j) i) hX

theorem nineFrame_realization (second : Bool) (r : NineRoot) :
    IsLinePacking (nineFrame second r) ∧ gram (nineFrame second r) = nineGram second r.val ∧
      coherence (nineFrame second r) = r.val := by
  obtain ⟨P,hP,hg,hc⟩ := exists_nineLines second r.property
  let X : SeededConfiguration nineSeedIndex := ⟨P,(fun k => hP.1 _),by
    rw [nine_seed_data P hg]
    exact (nineSeedGram second r).property⟩
  have hn := seedNormalize_of_nineGram second r X hg
  have hcong : Congruent P (nineFrame second r) := by simpa only [hn] using congruent_seedNormalize X
  have hcoh : coherence (nineFrame second r) = r.val := hcong.coherence_eq.symm.trans hc
  have hunit : ∀ i, ‖nineFrame second r i‖ = 1 := by
    obtain ⟨U,hU⟩ := exists_seedNormalize_isometry X
    intro i
    rw [← hn, ← hU i, U.norm_map]
    exact hP.1 i
  have hgram : gram (nineFrame second r) = nineGram second r.val := by
    have h := gram_seedNormalize X
    change gram (seedNormalize X) = gram P at h
    rwa [hn,hg] at h
  exact ⟨isLinePacking_of_coherence_lt_one _ hunit
    (by rw [hcoh]; linarith only [r.property.2.1]),hgram,hcoh⟩

theorem gramMatches_nineFrame_iff (second : Bool) (r : NineRoot) (X : Configuration 3 9) :
    GramMatches X (nineGram second r.val) ↔ Congruent X (nineFrame second r) := by
  rw [← (nineFrame_realization second r).2.1]
  exact gramMatches_gram_iff_congruent X (nineFrame second r)

theorem nineFrames_not_congruent (r : NineRoot) : ¬Congruent (nineFrame false r) (nineFrame true r) :=
  not_congruent_nine_grams r.property (nineFrame_realization false r).2.1 (nineFrame_realization true r).2.1

end LinePackings
