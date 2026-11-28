module

public import LinePackings.DimensionThree.Eleven.Gram
public import LinePackings.Geometry.Frames.FrameNeighborhoods
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The actual eleven-line construction in the positive-height source frame -/

@[expose] public section

namespace LinePackings

open Filter Topology

def elevenSeedIndex : Fin 3 → Fin 11 := Fin.castLE (by decide : 3 ≤ 11)

noncomputable def elevenSeedGram (r : ElevenRoot) : SeedGram := by
  let a := elevenLatitude r.val
  have ha := elevenLatitude_bounds r.property
  have hc := root11_bounds r.property
  have hq : 0 < 1-a^2 := by dsimp [a]; nlinarith only [ha.1,ha.2]
  have hD : 0 < (1+r.val)*(1-r.val-2*a^2) := by
    apply mul_pos
    · linarith only [hc.1]
    · dsimp [a]
      nlinarith only [ha.1,ha.2,hc.2]
  refine ⟨![a,a,-r.val],hq,?_⟩
  change 0 < 1+2*a*a*(-r.val)-a^2-a^2-(-r.val)^2
  nlinarith only [hD]

theorem eleven_seed_data {c : ℝ} (hc : IsRoot11 c) :
    seedGramData elevenSeedIndex (elevenOrderedLines c) = ![elevenLatitude c,elevenLatitude c,-c] := by
  have hg (i j : Fin 11) : inner ℝ (elevenOrderedLines c i) (elevenOrderedLines c j) =
      elevenGram c i j := congrArg (fun G => G i j) (gram_elevenOrderedLines c)
  have hs := elevenGram_seed hc
  ext i
  fin_cases i <;>
    simp only [seedGramData,elevenSeedIndex,Matrix.cons_val_zero',Matrix.cons_val_succ']
  · exact (hg 0 1).trans hs.1
  · exact (hg 0 2).trans hs.2.1
  · exact (hg 1 2).trans hs.2.2

noncomputable def elevenSeededLines (r : ElevenRoot) : SeededConfiguration elevenSeedIndex :=
  ⟨elevenOrderedLines r.val,fun i => elevenOrderedLines_unit r.property (elevenSeedIndex i),by
    rw [eleven_seed_data r.property]
    exact (elevenSeedGram r).property⟩

theorem seedParameters_elevenSeededLines (r : ElevenRoot) :
    seedParameters (elevenSeededLines r) = elevenSeedGram r := by
  apply Subtype.ext
  exact eleven_seed_data r.property

noncomputable def elevenFrame (r : ElevenRoot) : Configuration 3 11 :=
  seedNormalize (elevenSeededLines r)

theorem elevenFrame_inner (r : ElevenRoot) (i : Fin 11) (j : Fin 3) :
    inner ℝ ((elevenSeedGram r).points j) (elevenFrame r i) =
      elevenGram r.val (elevenSeedIndex j) i := by
  have hg := congrArg (fun G => G (elevenSeedIndex j) i) (gram_elevenOrderedLines r.val)
  unfold elevenFrame seedNormalize
  rw [seedParameters_elevenSeededLines,SeedGram.coordinates_inner]
  exact hg

theorem elevenFrame_eq_iff (r : ElevenRoot) (X : Configuration 3 11) :
    elevenFrame r = X ↔ ∀ i j, inner ℝ ((elevenSeedGram r).points j) (X i) =
      elevenGram r.val (elevenSeedIndex j) i := by
  constructor
  · intro h
    rw [← h]
    exact elevenFrame_inner r
  · intro h
    funext i
    apply (elevenSeedGram r).inner_injective
    funext j
    exact (elevenFrame_inner r i j).trans (h i j).symm

theorem elevenFrame_eq_formula (r : ElevenRoot) (i : Fin 11) :
    elevenFrame r i = vector3 (elevenGram r.val 0 i)
      ((elevenGram r.val 1 i-(elevenSeedGram r).a*elevenGram r.val 0 i)/(elevenSeedGram r).q)
      ((elevenGram r.val 2 i-(elevenSeedGram r).b*elevenGram r.val 0 i-
        (elevenSeedGram r).h*((elevenGram r.val 1 i-(elevenSeedGram r).a*elevenGram r.val 0 i)/
          (elevenSeedGram r).q))/(elevenSeedGram r).t) := by
  have hg (j : Fin 3) : inner ℝ ((elevenSeededLines r).val (elevenSeedIndex j))
      ((elevenSeededLines r).val i) = elevenGram r.val (elevenSeedIndex j) i :=
    congrArg (fun G => G (elevenSeedIndex j) i) (gram_elevenOrderedLines r.val)
  unfold elevenFrame seedNormalize
  rw [seedParameters_elevenSeededLines,SeedGram.coordinates_eq_formula,hg 0,hg 1,hg 2]
  rfl

theorem elevenFrame_seed (r : ElevenRoot) (i : Fin 3) :
    elevenFrame r (elevenSeedIndex i) = (elevenSeedGram r).points i := by
  change seedNormalize (elevenSeededLines r) (elevenSeedIndex i) = _
  rw [seedNormalize_seed,seedParameters_elevenSeededLines]

theorem elevenFrame_zero (r : ElevenRoot) : elevenFrame r 0 = vector3 1 0 0 :=
  (elevenFrame_seed r 0).trans (SeedGram.points_zero _)

theorem elevenFrame_one (r : ElevenRoot) :
    elevenFrame r 1 = vector3 (elevenSeedGram r).a (elevenSeedGram r).q 0 :=
  (elevenFrame_seed r 1).trans (SeedGram.points_one _)

theorem elevenFrame_two (r : ElevenRoot) :
    elevenFrame r 2 = vector3 (elevenSeedGram r).b (elevenSeedGram r).h (elevenSeedGram r).t :=
  (elevenFrame_seed r 2).trans (SeedGram.points_two _)

theorem congruent_elevenFrame (r : ElevenRoot) :
    Congruent (elevenLines r.val) (elevenFrame r) :=
  (congruent_elevenOrderedLines r.val).trans (congruent_seedNormalize (elevenSeededLines r))

theorem elevenFrame_realization (r : ElevenRoot) :
    IsLinePacking (elevenFrame r) ∧ gram (elevenFrame r) = elevenGram r.val ∧
      coherence (elevenFrame r) = r.val := by
  have hunit (i : Fin 11) : ‖elevenFrame r i‖ = 1 := by
    obtain ⟨U,hU⟩ := exists_seedNormalize_isometry (elevenSeededLines r)
    change ‖seedNormalize (elevenSeededLines r) i‖ = 1
    rw [← hU i,U.norm_map]
    exact elevenOrderedLines_unit r.property i
  have hcoh : coherence (elevenFrame r) = r.val :=
    (congruent_elevenFrame r).coherence_eq.symm.trans (coherence_elevenLines r.property)
  have hg : gram (elevenFrame r) = elevenGram r.val :=
    (gram_seedNormalize (elevenSeededLines r)).trans (gram_elevenOrderedLines r.val)
  exact ⟨isLinePacking_of_coherence_lt_one _ hunit
    (by rw [hcoh]; linarith only [r.property.2.1]),hg,hcoh⟩

theorem congruent_elevenFrame_iff (r : ElevenRoot) (X : Configuration 3 11) :
    Congruent X (elevenFrame r) ↔ Congruent X (elevenLines r.val) :=
  ⟨fun h => h.trans (congruent_elevenFrame r).symm,fun h => h.trans (congruent_elevenFrame r)⟩

theorem eventually_eleven_frame_near (r : ElevenRoot) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y in nhds (elevenOrderedLines r.val), (∀ i, ‖Y i‖ = 1) →
      ∃ Z : Configuration 3 11, Congruent Y Z ∧ (∀ i, ‖Z i‖ = 1) ∧
        coherence Z = coherence Y ∧ Z 0 1 = 0 ∧ Z 0 2 = 0 ∧ Z 1 2 = 0 ∧
        ∀ i k, |Z i k-elevenFrame r i k| < δ := by
  exact eventually_seed_frame_near (elevenSeededLines r) hδ

end LinePackings
