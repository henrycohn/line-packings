module

public import LinePackings.DimensionThree.Ten.CoreGram
public import LinePackings.Geometry.Frames.FrameNeighborhoods
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The actual fixed nine-line core in its positive-height source frame -/

@[expose] public section

namespace LinePackings

open Filter Topology

def core10SeedIndex : Fin 3 → Fin 9 := Fin.castLE (by decide : 3 ≤ 9)

noncomputable def core10SeedGram : SeedGram := by
  let c := coherence10
  let a := 2-3*c
  have hc := coherence10_narrow
  have hq : 0 < 1-a^2 := by dsimp [a,c]; nlinarith only [hc.1,hc.2]
  have hquad := coherence10_quadratic
  have hcube := congrArg (fun t : ℝ => coherence10*t) hquad
  have hid : 1+2*a*(-c)*c-a^2-(-c)^2-c^2 = 57*c-39 := by
    dsimp [a,c]
    nlinarith only [hquad,hcube]
  refine ⟨![a,-c,c],hq,?_⟩
  change 0 < 1+2*a*(-c)*c-a^2-(-c)^2-c^2
  rw [hid]
  dsimp [c]
  linarith only [hc.1]

theorem core10_seed_data :
    seedGramData core10SeedIndex core10OrderedLines = ![2-3*coherence10,-coherence10,coherence10] := by
  have hg (i j : Fin 9) : inner ℝ (core10OrderedLines i) (core10OrderedLines j) =
      core10OrderedGram i j := congrArg (fun G => G i j) gram_core10OrderedLines
  ext i
  fin_cases i <;> simp only [seedGramData,core10SeedIndex,Matrix.cons_val_zero',Matrix.cons_val_succ']
  · exact (hg 0 1).trans core10OrderedGram_seed.1
  · exact (hg 0 2).trans core10OrderedGram_seed.2.1
  · exact (hg 1 2).trans core10OrderedGram_seed.2.2

noncomputable def core10SeededLines : SeededConfiguration core10SeedIndex :=
  ⟨core10OrderedLines,fun i => core10OrderedLines_unit (core10SeedIndex i),by
    rw [core10_seed_data]
    exact core10SeedGram.property⟩

theorem seedParameters_core10SeededLines : seedParameters core10SeededLines = core10SeedGram := by
  apply Subtype.ext
  exact core10_seed_data

noncomputable def core10Frame : Configuration 3 9 := seedNormalize core10SeededLines

theorem core10Frame_inner (i : Fin 9) (j : Fin 3) :
    inner ℝ (core10SeedGram.points j) (core10Frame i) = core10OrderedGram (core10SeedIndex j) i := by
  unfold core10Frame seedNormalize
  rw [seedParameters_core10SeededLines,SeedGram.coordinates_inner]
  exact congrArg (fun G => G (core10SeedIndex j) i) gram_core10OrderedLines

theorem core10Frame_eq_iff (X : Configuration 3 9) :
    core10Frame = X ↔ ∀ i j, inner ℝ (core10SeedGram.points j) (X i) =
      core10OrderedGram (core10SeedIndex j) i := by
  constructor
  · intro h
    rw [← h]
    exact core10Frame_inner
  · intro h
    funext i
    apply core10SeedGram.inner_injective
    funext j
    exact (core10Frame_inner i j).trans (h i j).symm

theorem core10Frame_eq_formula (i : Fin 9) :
    core10Frame i = vector3 (core10OrderedGram 0 i)
      ((core10OrderedGram 1 i-core10SeedGram.a*core10OrderedGram 0 i)/core10SeedGram.q)
      ((core10OrderedGram 2 i-core10SeedGram.b*core10OrderedGram 0 i-
        core10SeedGram.h*((core10OrderedGram 1 i-core10SeedGram.a*core10OrderedGram 0 i)/
          core10SeedGram.q))/core10SeedGram.t) := by
  have hg (j : Fin 3) : inner ℝ (core10SeededLines.val (core10SeedIndex j))
      (core10SeededLines.val i) = core10OrderedGram (core10SeedIndex j) i :=
    congrArg (fun G => G (core10SeedIndex j) i) gram_core10OrderedLines
  unfold core10Frame seedNormalize
  rw [seedParameters_core10SeededLines,SeedGram.coordinates_eq_formula,hg 0,hg 1,hg 2]
  rfl

theorem core10Frame_seed (i : Fin 3) : core10Frame (core10SeedIndex i) = core10SeedGram.points i := by
  change seedNormalize core10SeededLines (core10SeedIndex i) = _
  rw [seedNormalize_seed,seedParameters_core10SeededLines]

theorem core10Frame_zero : core10Frame 0 = vector3 1 0 0 :=
  (core10Frame_seed 0).trans (SeedGram.points_zero _)

theorem core10Frame_one : core10Frame 1 = vector3 core10SeedGram.a core10SeedGram.q 0 :=
  (core10Frame_seed 1).trans (SeedGram.points_one _)

theorem core10Frame_two : core10Frame 2 = vector3 core10SeedGram.b core10SeedGram.h core10SeedGram.t :=
  (core10Frame_seed 2).trans (SeedGram.points_two _)

theorem congruent_core10Frame : Congruent core10 core10Frame :=
  congruent_core10OrderedLines.trans (congruent_seedNormalize core10SeededLines)

theorem core10Frame_realization : IsLinePacking core10Frame ∧
    gram core10Frame = core10OrderedGram ∧ coherence core10Frame = coherence10 := by
  have hunit (i : Fin 9) : ‖core10Frame i‖ = 1 := by
    obtain ⟨U,hU⟩ := exists_seedNormalize_isometry core10SeededLines
    change ‖seedNormalize core10SeededLines i‖ = 1
    rw [← hU i,U.norm_map]
    exact core10OrderedLines_unit i
  have hcoh : coherence core10Frame = coherence10 :=
    congruent_core10Frame.coherence_eq.symm.trans coherence_core10
  have hg : gram core10Frame = core10OrderedGram :=
    (gram_seedNormalize core10SeededLines).trans gram_core10OrderedLines
  exact ⟨isLinePacking_of_coherence_lt_one _ hunit
    (by rw [hcoh]; linarith only [coherence10_bounds.2]),hg,hcoh⟩

theorem eventually_core10_frame_near {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y in nhds core10OrderedLines, (∀ i, ‖Y i‖ = 1) →
      ∃ Z : Configuration 3 9, Congruent Y Z ∧ (∀ i, ‖Z i‖ = 1) ∧
        coherence Z = coherence Y ∧ Z 0 1 = 0 ∧ Z 0 2 = 0 ∧ Z 1 2 = 0 ∧
        ∀ i k, |Z i k-core10Frame i k| < δ :=
  eventually_seed_frame_near core10SeededLines hδ

end LinePackings
