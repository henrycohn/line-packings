module

public import LinePackings.Optimality.CohnWooDirections
public import LinePackings.Geometry.Frames.DeletedBasis
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-! Exhaustive classification of eleven lines at the four-dimensional bound. -/

public section
namespace LinePackings
open scoped Classical

/-- A five-line positive weighted frame and its six unbiased outside lines
force the entire eleven-line family to be the Cohn–Woo code. -/
theorem congruent_cohnWoo_of_five_frame (X : Configuration 4 11)
    (hX : IsLinePacking X) (hc : coherence X ≤ 1 / 2)
    (s : Set (Fin 11)) (hcard : Nat.card s = 5)
    (a : s → ℝ) (ha : ∀ i, 0 < a i)
    (hframe : ∀ p q, ∑ i, a i * X i.val p * X i.val q = if p = q then 1 else 0)
    (hcross : ∀ i : s, ∀ j, j ∉ s → |inner ℝ (X i.val) (X j)| = 1 / 2) :
    Congruent X cohnWoo := by
  classical
  have hs : Fintype.card s = 5 := by simpa only [Nat.card_eq_fintype_card] using hcard
  let e : Fin 5 ≃ s := (Fintype.equivFinOfCardEq hs).symm
  have ht : Fintype.card {i : Fin 11 // i ∉ s} = 6 := by
    simpa only [hs, Fintype.card_fin] using Fintype.card_subtype_compl (fun i => i ∈ s)
  let f : Fin 6 ≃ {i : Fin 11 // i ∉ s} := (Fintype.equivFinOfCardEq ht).symm
  let A : Configuration 4 5 := fun i => X (e i).val
  let Y : Configuration 4 6 := fun i => X (f i).val
  let b : Fin 5 → ℝ := fun i => a (e i)
  have hA : ∀ i, ‖A i‖ = 1 := fun i => hX.1 (e i).val
  have hAc : coherence A < 1 := by
    apply lt_of_le_of_lt ((coherence_le_iff A (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr ?_)
      (by norm_num : (1 / 2 : ℝ) < 1)
    intro i j hij
    exact (abs_inner_le_coherence X
      (fun h => hij (e.injective (Subtype.ext h)))).trans hc
  have hAf : ∀ p q, ∑ i, b i * A i p * A i q = if p = q then 1 else 0 := by
    intro p q
    calc
      (∑ i, b i * A i p * A i q) = ∑ i : s, a i * X i.val p * X i.val q :=
        e.sum_comp (fun i => a i * X i.val p * X i.val q)
      _ = _ := hframe p q
  have hY : IsLinePacking Y := by
    refine ⟨fun i => hX.1 (f i).val, fun i j hij => ?_⟩
    exact hX.2 (f i).val (f j).val (fun h => hij (f.injective (Subtype.ext h)))
  obtain ⟨U, g, ε, hε, hcore⟩ := weighted_frame_five_congruent_core A hA hAc b
    (fun i => ha (e i)) hAf Y hY (fun i j => hcross (e i) (f j).val (f j).property)
  apply congruent_of_signed_cover hX U
  intro j
  by_cases hj : j ∈ s
  · let t : Fin 5 := g.symm (e.symm ⟨j, hj⟩)
    have ht : A (g t) = X j := by
      simp only [A, t, Equiv.apply_symm_apply]
    have hh := hcore t
    rw [ht] at hh
    refine ⟨Fin.castLE (by decide : 5 ≤ 11) t, ε t, hε t, ?_⟩
    change U (X j) = ε t • cohnWooCore t
    rw [hh, smul_smul]
    rcases hε t with he | he <;> simp only [he, mul_one, neg_mul_neg, one_smul]
  · have hu : ∀ i, |inner ℝ (cohnWooCore i) (U (X j))| = 1 / 2 := by
      intro i
      rw [hcore i, real_inner_smul_left, U.inner_map_map]
      rcases hε i with hi | hi <;>
        simp only [hi, one_mul, neg_one_mul, abs_neg, A, hcross (e (g i)) j hj]
    obtain ⟨t, _, ht⟩ := unbiased_cohnWooCore_eq (U (X j)) hu
    rcases ht with ht | ht
    · exact ⟨t, 1, Or.inl rfl, by simpa only [one_smul] using ht⟩
    · exact ⟨t, -1, Or.inr rfl, by simpa only [neg_one_smul] using ht⟩

/-- The five-element singular-block branch has the Cohn–Woo class. -/
theorem congruent_cohnWoo_of_projector_five {X : Configuration 4 11}
    (hX : IsLinePacking X) (hc : coherence X ≤ 1 / 2)
    (C : ProjectorSingularBlocks X) (hcard : Nat.card C.val = 5) :
    Congruent X cohnWoo := by
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  have hc' : coherence X ≤ 1 / Real.sqrt (4 : ℝ) := by simpa only [hs] using hc
  obtain ⟨a, ha, _, hframe⟩ := projectorBlock_weights (by decide) X hX.1 hc' C
  apply congruent_cohnWoo_of_five_frame X hX hc C.val.supp hcard a ha hframe
  intro i j hj
  simpa only [Nat.cast_ofNat, hs] using
    projectorBlock_abs_inner_outside (by decide) X hX.1 hc' C i hj

/-- Every eleven-line configuration at the orthoplex cap belongs to one of the
two reference classes. The four-or-five block split is proved from rank. -/
theorem classification_eleven_four {X : Configuration 4 11}
    (hX : IsLinePacking X) (hc : coherence X ≤ 1 / 2) :
    Congruent X cell24Deletion ∨ Congruent X cohnWoo := by
  obtain ⟨C, h4 | h5⟩ := exists_small_block_four_eleven X hX.1 hc
  · exact Or.inl (congruent_cell24Deletion_of_projector_basis hX hc C h4)
  · exact Or.inr (congruent_cohnWoo_of_projector_five hX hc C h5)

theorem optimality_classification_eleven_four :
    IsLeast (coherenceSpectrum 4 11) (1/2) ∧
    IsLinePacking cell24Deletion ∧ coherence cell24Deletion = 1/2 ∧
    IsLinePacking cohnWoo ∧ coherence cohnWoo = 1/2 ∧
    ¬Congruent cell24Deletion cohnWoo ∧
    ∀ X : Configuration 4 11, IsLinePacking X →
      (coherence X = 1/2 ↔ Congruent X cell24Deletion ∨ Congruent X cohnWoo) := by
  refine ⟨isLeast_coherenceSpectrum_four_eleven, cell24Deletion_isLinePacking,
    coherence_cell24Deletion, cohnWoo_isLinePacking, coherence_cohnWoo,
    not_congruent_cell24Deletion_cohnWoo, ?_⟩
  intro X hX
  constructor
  · intro hc
    exact classification_eleven_four hX hc.le
  · rintro (h | h)
    · exact h.coherence_eq.trans coherence_cell24Deletion
    · exact h.coherence_eq.trans coherence_cohnWoo

end LinePackings
