module

public import LinePackings.Geometry.Frames.OrthoplexBases
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The basis-block branch and attained optimality for eleven lines in R⁴. -/

public section
namespace LinePackings

/-- A smaller list cannot cover every line of a larger packing, even when
representatives can be independently negated. -/
theorem exists_missing_line_of_cover {d N M : ℕ} (hNM : N < M)
    (X : Configuration d N) (Y : Configuration d M) (hY : IsLinePacking Y)
    (hcover : ∀ i, ∃ j, X i = Y j ∨ X i = -Y j) :
    ∃ j, ∀ i, X i ≠ Y j ∧ X i ≠ -Y j := by
  classical
  choose g hg using hcover
  have hnot : ¬Function.Surjective g := by
    intro hg'
    have hcard := Fintype.card_le_of_surjective g hg'
    simp only [Fintype.card_fin] at hcard
    exact (Nat.not_le_of_lt hNM) hcard
  obtain ⟨j, hj⟩ := not_forall.mp hnot
  refine ⟨j, fun i => ?_⟩
  have hne : g i ≠ j := fun h => hj ⟨i, h⟩
  have hd := hY.2 (g i) j hne
  rcases hg i with hi | hi
  · constructor
    · intro he
      exact hd.1 (hi.symm.trans he)
    · intro he
      exact hd.2 (hi.symm.trans he)
  · constructor
    · intro he
      apply hd.2
      simpa only [neg_neg] using congrArg Neg.neg (hi.symm.trans he)
    · intro he
      apply hd.1
      simpa only [neg_neg] using congrArg Neg.neg (hi.symm.trans he)

private noncomputable def coordinateFlips {d : ℕ} (s : Fin d → Bool) :
    Space d ≃ₗᵢ[ℝ] Space d :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun a => if s a then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

private theorem coordinateFlips_apply {d : ℕ} (s : Fin d → Bool) (v : Space d)
    (a : Fin d) : coordinateFlips s v a = if s a then v a else -(v a) := by
  dsimp only [coordinateFlips, LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  split <;> rfl

private theorem coordinateFlips_abs {d : ℕ} (s : Fin d → Bool) (v : Space d)
    (a : Fin d) : |coordinateFlips s v a| = |v a| := by
  rw [coordinateFlips_apply]
  split <;> simp only [abs_neg]

private theorem coordinateFlips_axis {d : ℕ} (s : Fin d → Bool) (a : Fin d) :
    coordinateFlips s (EuclideanSpace.single a 1) =
      (if s a then (1 : ℝ) else -1) • EuclideanSpace.single a 1 := by
  ext b
  change coordinateFlips s (EuclideanSpace.single a 1) b =
    (if s a then (1 : ℝ) else -1) * EuclideanSpace.single a 1 b
  rw [coordinateFlips_apply]
  by_cases hb : b = a
  · subst b
    simp
  · simp [hb]

/-- Coordinate sign changes send any flat line to the last listed flat line. -/
theorem exists_flat_flip (j : Fin 8) :
    ∃ U : Space 4 ≃ₗᵢ[ℝ] Space 4,
      U (flatLines4 j) = flatLines4 7 ∧
      (∀ v a, |U v a| = |v a|) ∧
      ∀ a, U (EuclideanSpace.single a 1) = EuclideanSpace.single a 1 ∨
        U (EuclideanSpace.single a 1) = -EuclideanSpace.single a 1 := by
  let s : Fin 4 → Bool := fun a => decide (flatLines4 j a = flatLines4 7 a)
  refine ⟨coordinateFlips s, ?_, coordinateFlips_abs s, ?_⟩
  · ext a
    rw [coordinateFlips_apply]
    fin_cases j <;> fin_cases a <;> norm_num [s, flatLines4, vector4]
  · intro a
    rw [coordinateFlips_axis]
    split
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (neg_one_smul _ _)

/-- An eleven-line packing containing a basis with unbiased complement is the
24-cell deletion. The missing flat direction is normalized by coordinate signs. -/
theorem congruent_cell24Deletion_of_basis {X : Configuration 4 11}
    (hX : IsLinePacking X) (s : Set (Fin 11)) (hcard : Nat.card s = 4)
    (hB : Orthonormal ℝ (fun i : s => X i.val))
    (hcross : ∀ i : s, ∀ j, j ∉ s → |inner ℝ (X i.val) (X j)| = (1 / 2 : ℝ)) :
    Congruent X cell24Deletion := by
  classical
  obtain ⟨e, U, hU⟩ := exists_isometry_of_orthonormal_basis
    (fun i : s => X i.val) hB (by simpa only [Nat.card_eq_fintype_card] using hcard)
  have hflat (i : Fin 11) (hi : i ∉ s) : ∀ a, |U (X i) a| = (1 / 2 : ℝ) := by
    intro a
    rw [isometry_basis_coordinate (fun k : s => X k.val) e U hU]
    exact hcross (e.symm a) i hi
  have hcover : ∀ i, ∃ j, U (X i) = cell24 j ∨ U (X i) = -cell24 j := by
    intro i
    by_cases hi : i ∈ s
    · refine ⟨Fin.castAdd 8 (e ⟨i, hi⟩), Or.inl ?_⟩
      simpa only [cell24, Fin.append_left, coordinateAxes, Fin.castLE_refl] using hU ⟨i, hi⟩
    · obtain ⟨j, hj⟩ := flat_four_eq_flatLines (U (X i)) (hflat i hi)
      exact ⟨Fin.natAdd 4 j, by simpa only [cell24, Fin.append_right] using hj⟩
  obtain ⟨j, hj⟩ := exists_missing_line_of_cover (by decide : 11 < 12)
    (fun i => U (X i)) cell24 cell24_isLinePacking hcover
  have hmissing : ∃ k : Fin 8, ∀ i, U (X i) ≠ flatLines4 k ∧
      U (X i) ≠ -flatLines4 k := by
    refine Fin.addCases (m := 4) (n := 8)
      (motive := fun j => (∀ i, U (X i) ≠ cell24 j ∧ U (X i) ≠ -cell24 j) →
        ∃ k : Fin 8, ∀ i, U (X i) ≠ flatLines4 k ∧ U (X i) ≠ -flatLines4 k)
      (fun a ha => ?_) (fun k hk => ?_) j hj
    · have hbad := (ha (e.symm a).val).1
      apply False.elim
      apply hbad
      simpa only [cell24, Fin.append_left, coordinateAxes, Fin.castLE_refl,
        Equiv.apply_symm_apply] using hU (e.symm a)
    · exact ⟨k, by simpa only [cell24, Fin.append_right] using hk⟩
  obtain ⟨k, hk⟩ := hmissing
  obtain ⟨D, hD, hDabs, hDaxis⟩ := exists_flat_flip k
  apply congruent_of_signed_cover hX (U.trans D)
  intro i
  by_cases hi : i ∈ s
  · rcases hDaxis (e ⟨i, hi⟩) with ha | ha
    · refine ⟨Fin.castAdd 7 (e ⟨i, hi⟩), 1, Or.inl rfl, ?_⟩
      simpa only [LinearIsometryEquiv.trans_apply, hU ⟨i, hi⟩, cell24Deletion,
        Fin.append_left, coordinateAxes, Fin.castLE_refl, one_smul] using ha
    · refine ⟨Fin.castAdd 7 (e ⟨i, hi⟩), -1, Or.inr rfl, ?_⟩
      simpa only [LinearIsometryEquiv.trans_apply, hU ⟨i, hi⟩, cell24Deletion,
        Fin.append_left, coordinateAxes, Fin.castLE_refl, neg_one_smul] using ha
  · have hf : ∀ a, |D (U (X i)) a| = (1 / 2 : ℝ) :=
      fun a => (hDabs _ a).trans (hflat i hi a)
    obtain ⟨t, ht⟩ := flat_four_eq_flatLines (D (U (X i))) hf
    have htne : t ≠ 7 := by
      intro he
      subst t
      rcases ht with ht | ht
      · exact (hk i).1 (D.injective (ht.trans hD.symm))
      · apply (hk i).2
        apply D.injective
        simpa only [map_neg, hD] using ht
    let t' : Fin 7 := ⟨t.val, by omega⟩
    have htcast : Fin.castLE (by decide : 7 ≤ 8) t' = t := Fin.ext rfl
    rcases ht with ht | ht
    · refine ⟨Fin.natAdd 4 t', 1, Or.inl rfl, ?_⟩
      simpa only [LinearIsometryEquiv.trans_apply, cell24Deletion, Fin.append_right,
        one_smul, htcast] using ht
    · refine ⟨Fin.natAdd 4 t', -1, Or.inr rfl, ?_⟩
      simpa only [LinearIsometryEquiv.trans_apply, cell24Deletion, Fin.append_right,
        neg_one_smul, htcast] using ht

/-- The four-element singular-block branch of the eleven-line classification. -/
theorem congruent_cell24Deletion_of_projector_basis {X : Configuration 4 11}
    (hX : IsLinePacking X) (hc : coherence X ≤ 1 / 2)
    (C : ProjectorSingularBlocks X) (hcard : Nat.card C.val = 4) :
    Congruent X cell24Deletion := by
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  have hc' : coherence X ≤ 1 / Real.sqrt (4 : ℝ) := by simpa only [hs] using hc
  apply congruent_cell24Deletion_of_basis hX C.val.supp hcard
    (projectorBlock_orthonormal_of_card_eq (by decide) X hX.1 hc' C hcard)
  intro i j hj
  simpa only [Nat.cast_ofNat, hs] using
    projectorBlock_abs_inner_outside (by decide) X hX.1 hc' C i hj

theorem cell24Deletion_unit (i : Fin 11) : ‖cell24Deletion i‖ = 1 :=
  append_unit (coordinateAxes (le_refl 4))
    (fun j : Fin 7 => flatLines4 (Fin.castLE (by decide : 7 ≤ 8) j))
    (coordinateAxes_orthonormal (le_refl 4)).norm_eq_one (fun _ => flatLines4_unit _) i

theorem coherence_cell24Deletion : coherence cell24Deletion = (1 / 2 : ℝ) := by
  apply le_antisymm ?_ (orthoplex_bound_four (le_refl 11) _ cell24Deletion_unit)
  apply coherence_append_le (coordinateAxes (le_refl 4))
    (fun j : Fin 7 => flatLines4 (Fin.castLE (by decide : 7 ≤ 8) j)) (by norm_num)
  · rw [coherence_coordinateAxes]
    norm_num
  · apply (coherence_le_iff _ (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    intro i j hij
    exact flatLines4_abs_inner_le (fun h => hij (Fin.castLE_injective _ h))
  · intro a i
    simpa only [coordinateAxes, Fin.castLE_refl, EuclideanSpace.inner_single_left,
      map_one, one_mul] using (flatLines4_abs_coordinate _ a).le

theorem cell24Deletion_isLinePacking : IsLinePacking cell24Deletion :=
  isLinePacking_of_coherence_lt_one _ cell24Deletion_unit
    (by rw [coherence_cell24Deletion]; norm_num)

/-- Optimality for eleven lines in R⁴, independently of the still-needed
classification of the five-element singular-block branch. -/
theorem isLeast_coherenceSpectrum_four_eleven :
    IsLeast (coherenceSpectrum 4 11) (1 / 2) := by
  refine ⟨⟨cell24Deletion, cell24Deletion_isLinePacking, coherence_cell24Deletion⟩, ?_⟩
  rintro c ⟨X, hX, rfl⟩
  exact orthoplex_bound_four (le_refl 11) X hX.1

end LinePackings
