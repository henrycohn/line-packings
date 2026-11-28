module

public import LinePackings.Geometry.Contact.ContactStressMatrix
public import LinePackings.Geometry.Contact.ContactStressStars
import Mathlib.Algebra.Order.Star.Real

/-! # Diagonal and off-diagonal entries of the actual contact stress -/

public section

namespace LinePackings

open scoped Matrix

theorem contactPairStress_apply_diag {d N : ℕ} (X : Configuration d N)
    (p : PackingPair N) (i : Fin N) :
    contactPairStress X p i i = if p.val.1 = i ∨ p.val.2 = i then coherence X ^ 2 else 0 := by
  have hne := ne_of_lt p.property
  by_cases h₁ : i = p.val.1
  · simp [contactPairStress,Matrix.vecMulVec_apply,h₁,hne]
  · by_cases h₂ : i = p.val.2
    · simp [contactPairStress,Matrix.vecMulVec_apply,h₂,hne.symm]
    · simp [contactPairStress,Matrix.vecMulVec_apply,h₁,Ne.symm h₁,h₂,Ne.symm h₂]

theorem contactStressMatrix_apply_diag {d N : ℕ} (X : Configuration d N)
    (w : (contactsAt X (coherence X)) → ℝ) (i : Fin N) [Fintype (IncidentContact X i)] :
    contactStressMatrix X w i i = (coherence X)^2 * ∑ p : IncidentContact X i, w p.val := by
  classical
  let incident (p : contactsAt X (coherence X)) := p.val.val.1 = i ∨ p.val.val.2 = i
  let g (p : contactsAt X (coherence X)) := w p * contactPairStress X p.val i i
  have hz : ∑ p : {p // ¬ incident p}, g p.val = 0 := Finset.sum_eq_zero (fun p _ => by
    dsimp only [g]
    rw [contactPairStress_apply_diag,ite_eq_right p.property,mul_zero])
  have h := Fintype.sum_subtype_add_sum_subtype incident g
  have hinst : Subtype.fintype incident = (inferInstance : Fintype (IncidentContact X i)) := Subsingleton.elim _ _
  rw [hinst,hz,add_zero] at h
  simp only [contactStressMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only [g]
  rw [contactPairStress_apply_diag,ite_eq_left p.property,mul_comm]

theorem contactPairStress_apply_of_lt {d N : ℕ} (X : Configuration d N)
    (p : PackingPair N) {i j : Fin N} (hij : i < j) :
    contactPairStress X p i j = if p.val = (i,j) then -inner ℝ (X i) (X j) else 0 := by
  have hp := p.property
  have hprod (a b : Fin N) : (Pi.single a 1 : Fin N → ℝ) i * (Pi.single b 1 : Fin N → ℝ) j =
      if i = a ∧ j = b then 1 else 0 := by
    by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi,hj]
  have hnd (a : Fin N) : ¬(i = a ∧ j = a) := fun h => (ne_of_lt hij) (h.1.trans h.2.symm)
  have hrev : ¬(i = p.val.2 ∧ j = p.val.1) := by
    rintro ⟨h₁,h₂⟩
    rw [h₁,h₂] at hij
    exact lt_asymm hp hij
  have hpair : p.val = (i,j) ↔ i = p.val.1 ∧ j = p.val.2 :=
    ⟨fun h => ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩,
      fun h => Prod.ext h.1.symm h.2.symm⟩
  simp only [contactPairStress,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,hprod,ite_eq_right (hnd _),ite_eq_right hrev,hpair,add_zero,mul_zero,zero_sub]
  by_cases h : i = p.val.1 ∧ j = p.val.2
  · rcases h with ⟨rfl,rfl⟩
    simp
  · simp [h]

theorem contactStressMatrix_apply_contact {d N : ℕ} (X : Configuration d N)
    (w : (contactsAt X (coherence X)) → ℝ) (p : contactsAt X (coherence X)) :
    contactStressMatrix X w p.val.val.1 p.val.val.2 = -w p * inner ℝ (X p.val.val.1) (X p.val.val.2) := by
  classical
  simp only [contactStressMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    contactPairStress_apply_of_lt X _ p.val.property,Prod.eta]
  rw [Finset.sum_eq_single p]
  · rw [ite_eq_left rfl,mul_neg,neg_mul]
  · intro q _ hq
    have h : q.val.val ≠ p.val.val := fun heq => hq (Subtype.ext (Subtype.ext heq))
    rw [ite_eq_right h,mul_zero]
  · exact fun hp => False.elim (hp (Finset.mem_univ p))

theorem contactStressMatrix_apply_noncontact {d N : ℕ} (X : Configuration d N)
    (w : (contactsAt X (coherence X)) → ℝ) {i j : Fin N} (hij : i < j)
    (hn : |inner ℝ (X i) (X j)| ≠ coherence X) : contactStressMatrix X w i j = 0 := by
  classical
  simp only [contactStressMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    contactPairStress_apply_of_lt X _ hij]
  apply Finset.sum_eq_zero
  intro p _
  have hp : p.val.val ≠ (i,j) := by
    intro h
    have hc := mem_contactsAt.mp p.property
    rw [h] at hc
    exact hn hc
  rw [ite_eq_right hp,mul_zero]

theorem contactStressMatrix_mulVec_single_of_isolate {d N : ℕ} (X : Configuration d N)
    (w : (contactsAt X (coherence X)) → ℝ) (i : Fin N)
    (hi : ∀ p : contactsAt X (coherence X), p.val.val.1 ≠ i ∧ p.val.val.2 ≠ i) :
    contactStressMatrix X w *ᵥ Pi.single i 1 = 0 := by
  classical
  rw [Matrix.mulVec_single_one]
  ext j
  simp only [Matrix.col_apply,Pi.zero_apply,contactStressMatrix,Matrix.sum_apply,Matrix.smul_apply]
  apply Finset.sum_eq_zero
  intro p _
  simp [contactPairStress,Matrix.vecMulVec_apply,Pi.single_apply,(hi p).1.symm,(hi p).2.symm]

end LinePackings
