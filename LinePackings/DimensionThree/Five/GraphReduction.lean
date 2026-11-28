module

public import LinePackings.DimensionThree.Five.GraphGram
public import LinePackings.Geometry.Contact.ContactNormalization
public import LinePackings.Geometry.CompactCongruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Covering geometric five-line configurations by ordinary signed graphs -/

public section

namespace LinePackings

open Census

theorem five_contact_graph_shape {X : Configuration 3 5}
    (hc : 0 < coherence X) (hstar : StrictContactStars X) :
    (∃ i, ∀ j, j ≠ i → j ∈ contactNeighbors X i) ∨
    (∃ r, (∀ j, j ∉ contactNeighbors X r) ∧
      ∀ i j, i ≠ r → j ≠ r → i ≠ j → j ∈ contactNeighbors X i) := by
  classical
  let S : Fin 5 → Fin 5 → Bool := fun i j => decide (contactMatrix X i j ≠ none)
  let s : Fin 10 → Bool := ![S 0 1, S 0 2, S 0 3, S 0 4, S 1 2,
    S 1 3, S 1 4, S 2 3, S 2 4, S 3 4]
  have hsymm (i j : Fin 5) : S i j = S j i := by
    dsimp [S]
    rw [contactMatrix_symm X i j]
  have hS : fiveEdgeMatrix false s = S := by
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [fiveEdgeMatrix, s] <;>
      exact hsymm _ _
  have hdeg : ∀ i : Fin 5,
      ({j | fiveEdgeMatrix false s i j = true} : Finset (Fin 5)).card = 0 ∨
      3 ≤ ({j | fiveEdgeMatrix false s i j = true} : Finset (Fin 5)).card := by
    intro i
    rw [hS]
    have heq : ({j | S i j = true} : Finset (Fin 5)) = signedNeighbors (contactMatrix X) i := by
      ext j; simp [S, signedNeighbors]
    rw [heq]
    exact contactMatrix_degree hstar i
  have hshape := five_graph_shape s hdeg
  rw [hS] at hshape
  simp only [S, decide_eq_true_eq, decide_eq_false_iff_not,
    contactMatrix_ne_none_iff] at hshape
  rcases hshape with hempty | hfull | hcore
  · obtain ⟨p, hp⟩ := contactsAt_self_nonempty hc
    have hj : p.val.2 ∈ contactNeighbors X p.val.1 :=
      mem_contactNeighbors.mpr ⟨(ne_of_lt p.property).symm, mem_contactsAt.mp hp⟩
    exact False.elim (hempty _ _ hj)
  · exact Or.inl hfull
  · refine Or.inr ?_
    obtain ⟨r, hr, hcore⟩ := hcore
    exact ⟨r, hr, hcore⟩

private theorem contactMatrix_positive {X : Configuration 3 5} {i j : Fin 5}
    (hij : i ≠ j) (hg : gram X i j = coherence X) : contactMatrix X i j = some false := by
  simp only [contactMatrix, ite_eq_right hij, contactSign, hg, ite_true]

theorem resolve_five_strict_stars {X : Configuration 3 5}
    (hunit : ∀ i, ‖X i‖ = 1) (hupper : coherence X ≤ 1 / Real.sqrt 5)
    (hstar : StrictContactStars X) :
    coherence X = 1 / Real.sqrt 5 ∧ Congruent X fiveLines := by
  have hc : 0 < coherence X := coherence_pos_of_dimension_lt_card (by decide : 3 < 5) X hunit
  have hs : 0 < Real.sqrt 5 := by positivity
  have hs2 : (Real.sqrt 5)^2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hcap : (1 : ℝ) / Real.sqrt 5 < 1 := by
    apply (div_lt_one hs).mpr
    nlinarith
  have hc1 : coherence X < 1 := hupper.trans_lt hcap
  have hlower : 1/6 ≤ coherence X ^ 2 := by
    have h := welch_sq_lower_bound (by decide : 0 < 3) (by decide : 1 < 5) X hunit
    norm_num at h
    exact h
  have hc5 : 5 * coherence X ^ 2 ≤ 1 := by
    have hb : coherence X * Real.sqrt 5 ≤ 1 := (le_div_iff₀ hs).mp hupper
    have hnonneg : 0 ≤ coherence X * Real.sqrt 5 := mul_nonneg hc.le hs.le
    have hsq : (coherence X * Real.sqrt 5)^2 ≤ 1 := by nlinarith
    rw [mul_pow, hs2] at hsq
    nlinarith
  rcases five_contact_graph_shape hc hstar with ⟨r, hfull⟩ | ⟨r, hisolate, hcore⟩
  · let e : Equiv.Perm (Fin 5) := Equiv.swap 0 r
    have he0 : e 0 = r := Equiv.swap_apply_left _ _
    obtain ⟨Y, hXY, habs, hYstar, hpositive⟩ := exists_contact_normalization X e
    have hYunit := hXY.unit_norm hunit
    have hYcoh := hXY.coherence_eq.symm
    have hYstars := hYstar hstar
    have hmem := contactNeighbors_iff_of_abs_gram_eq e hXY.coherence_eq habs
    have hYfull (j : Fin 5) (hj : j ≠ 0) : j ∈ contactNeighbors Y 0 := by
      apply (hmem 0 j).mpr
      rw [he0]
      exact hfull _ (by rw [← he0]; exact e.injective.ne hj)
    have hrow (j : Fin 5) (hj : j ≠ 0) : contactMatrix Y 0 j = some false :=
      contactMatrix_positive hj.symm (hpositive j (hYfull j hj))
    let s : Fin 6 → Option Bool := ![contactMatrix Y 1 2, contactMatrix Y 1 3,
      contactMatrix Y 1 4, contactMatrix Y 2 3, contactMatrix Y 2 4, contactMatrix Y 3 4]
    have hS : contactMatrix Y = fullStarMatrix s :=
      eq_fullStarMatrix _ (contactMatrix_diagonal Y) (contactMatrix_symm Y) hrow
    obtain ⟨w, hw⟩ := normalized_graph_classification s
      (hS ▸ contactMatrix_degree hYstars)
      (hS ▸ contactMatrix_noDominatedStar hYunit (hYcoh ▸ hc) (hYcoh ▸ hc1) hYstars)
    have hreal : RealizesSignedGraph Y (coherence X) (fullStarMatrix s) := by
      rw [← hS, ← hYcoh]
      exact contactMatrix_realizes Y
    obtain ⟨hvalue, hclass⟩ := resolve_graphWitness w hYunit hc hc1 hlower hc5 hreal hw
    exact ⟨hvalue, hXY.trans hclass⟩
  · let e : Equiv.Perm (Fin 5) := Equiv.swap 4 r
    have he4 : e 4 = r := Equiv.swap_apply_left _ _
    obtain ⟨Y, hXY, habs, hYstar, hpositive⟩ := exists_contact_normalization X e
    have hYunit := hXY.unit_norm hunit
    have hYcoh := hXY.coherence_eq.symm
    have hYstars := hYstar hstar
    have hmem := contactNeighbors_iff_of_abs_gram_eq e hXY.coherence_eq habs
    have hYisolate (j : Fin 5) : contactMatrix Y 4 j = none := by
      by_contra hn
      have h := (hmem 4 j).mp ((contactMatrix_ne_none_iff Y 4 j).mp hn)
      rw [he4] at h
      exact hisolate _ h
    have hYcore (i j : Fin 5) (hi : i ≠ 4) (hj : j ≠ 4) (hij : i ≠ j) :
        j ∈ contactNeighbors Y i := by
      apply (hmem i j).mpr
      apply hcore
      · rw [← he4]; exact e.injective.ne hi
      · rw [← he4]; exact e.injective.ne hj
      · exact e.injective.ne hij
    have hrow (j : Fin 5) (hj0 : j ≠ 0) (hj4 : j ≠ 4) : contactMatrix Y 0 j = some false :=
      contactMatrix_positive hj0.symm (hpositive j (hYcore 0 j (by decide) hj4 hj0.symm))
    obtain ⟨s, hS⟩ := eq_tetraStarMatrix (contactMatrix Y)
      (contactMatrix_diagonal Y) (contactMatrix_symm Y) hrow hYisolate
      ((contactMatrix_ne_none_iff Y 1 2).mpr (hYcore 1 2 (by decide) (by decide) (by decide)))
      ((contactMatrix_ne_none_iff Y 1 3).mpr (hYcore 1 3 (by decide) (by decide) (by decide)))
      ((contactMatrix_ne_none_iff Y 2 3).mpr (hYcore 2 3 (by decide) (by decide) (by decide)))
    have hs := tetraStar_negative s
      (hS ▸ contactMatrix_noDominatedStar hYunit (hYcoh ▸ hc) (hYcoh ▸ hc1) hYstars)
    have hpattern : RealizesFivePattern Y (coherence X) 0 := by
      have hreal := contactMatrix_realizes Y
      rw [hYcoh, hS, hs] at hreal
      exact hreal
    exact (first_three_patterns_impossible hYunit hc hlower 0 hpattern).elim

end LinePackings
