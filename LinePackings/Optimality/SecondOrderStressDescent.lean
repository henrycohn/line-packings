module

public import LinePackings.Geometry.Contact.ContactStressNecessity
public import LinePackings.Optimality.SecondOrderContactMotion
import Mathlib.Tactic.Linarith

/-! # The affine alternative produces an actual second-order improvement -/

@[expose] public section

namespace LinePackings

noncomputable def secondContactTerm {d N : ℕ} (X V : Configuration d N) (p : PackingPair N) : ℝ :=
  let i := p.val.1
  let j := p.val.2
  2 * inner ℝ (X i) (X j) * inner ℝ (V i) (V j) -
    (coherence X)^2 * (‖V i‖^2 + ‖V j‖^2)

/-- If every nonzero nonnegative equilibrium stress gives a negative second
variation on the same flex, the affine alternative supplies one improving
acceleration for the entire contact set. -/
theorem not_isLocalMinOn_coherence_of_stress_second_variation {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X)
    (V : Configuration d N) (hV : ∀ i, inner ℝ (X i) (V i) = 0)
    (hflex : ∀ i j, i ≠ j → |inner ℝ (X i) (X j)| = coherence X →
      inner ℝ (V i) (X j) + inner ℝ (X i) (V j) = 0)
    (hnegative : ∀ w : (contactsAt X (coherence X)) → ℝ, (∀ p, 0 ≤ w p) → (∃ p, 0 < w p) →
      (∀ i, ∑ p, w p • contactPairGradient X p.val i = 0) →
      ∑ p, w p * secondContactTerm X V p.val < 0) :
    ¬ IsLocalMinOn coherence {Y : Configuration d N | ∀ i, ‖Y i‖ = 1} X := by
  classical
  let E := PiLp 2 (fun _ : Fin N => Space d)
  let S := contactsAt X (coherence X)
  let g : S → E := fun p => WithLp.toLp 2 (contactPairGradient X p.val)
  have hweighted (w : S → ℝ) (hw : ∀ p, 0 ≤ w p) (hn : ∃ p, 0 < w p) (h0 : ∑ p, w p • g p = 0) :
      ∑ p, w p * secondContactTerm X V p.val < 0 := by
    apply hnegative w hw hn
    intro i
    let eval : E →ₗ[ℝ] Space d := PiLp.projₗ 2 (fun _ : Fin N => Space d) i
    have hi := congrArg eval h0
    rw [map_sum,map_zero] at hi
    simp only [map_smul] at hi
    exact hi
  obtain ⟨W,hW⟩ := exists_strict_affine_descent g (fun p => secondContactTerm X V p.val) hweighted
  let A : Configuration d N := fun i => W i-inner ℝ (X i) (W i) • X i
  have hA (i) : inner ℝ (X i) (A i) = 0 := by
    simp only [A,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hunit,one_pow,mul_one,sub_self]
  have hsec (i j : Fin N) (hlt : i < j) (hcontact : |inner ℝ (X i) (X j)| = coherence X) :
      inner ℝ (X i) (X j) * (inner ℝ (A i) (X j)+inner ℝ (X i) (A j)+2*inner ℝ (V i) (V j))-
      (coherence X)^2 * (‖V i‖^2+‖V j‖^2) < 0 := by
    let p : S := ⟨⟨(i,j),hlt⟩,mem_contactsAt.mpr hcontact⟩
    have hp := hW p
    change inner ℝ (WithLp.toLp 2 (WithLp.ofLp W)) (WithLp.toLp 2 (contactPairGradient X p.val)) +
      secondContactTerm X V p.val < 0 at hp
    rw [gradient_inner_eq] at hp
    change inner ℝ (X i) (X j)*(inner ℝ (A i) (X j)+inner ℝ (X i) (A j)) +
      (2*inner ℝ (X i) (X j)*inner ℝ (V i) (V j)-(coherence X)^2*(‖V i‖^2+‖V j‖^2)) < 0 at hp
    linarith only [hp]
  apply not_isLocalMinOn_coherence_of_strict_second_contact_variation hunit hc V A hV hA hflex
  intro i j hij hcontact
  rcases lt_or_gt_of_ne hij with hlo | hhi
  · exact hsec i j hlo hcontact
  · have h := hsec j i hhi (by simpa only [real_inner_comm (X i) (X j)] using hcontact)
    rw [real_inner_comm (X i) (X j),real_inner_comm (X i) (A j),
      real_inner_comm (A i) (X j),real_inner_comm (V i) (V j)] at h
    linarith only [h]

end LinePackings
