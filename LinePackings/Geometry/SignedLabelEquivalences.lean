module

public import LinePackings.Geometry.Contact.LiftedContacts

/-! # A projective permutation and sign choices give a full lifted equivalence

The formula is defined on every original lifted vertex, commutes with the
actual antipode, and has the explicit inverse using the same sign choices.
-/

public section

namespace LinePackings

theorem exists_signed_label_equivalence {N : ℕ} (ν : Equiv.Perm (Fin N)) (ε : Fin N → Bool) :
    ∃ E : Equiv.Perm (LiftedVertex N),
      (∀ v, E v = (ν v.1,v.2.xor (ε v.1))) ∧
      ∀ v, E (liftedAntipode v) = liftedAntipode (E v) := by
  let E : Equiv.Perm (LiftedVertex N) := {
    toFun := fun v => (ν v.1,v.2.xor (ε v.1)),
    invFun := fun v => (ν.symm v.1,v.2.xor (ε (ν.symm v.1))),
    left_inv := by
      intro v
      apply Prod.ext
      · exact ν.symm_apply_apply v.1
      · change (v.2.xor (ε v.1)).xor (ε (ν.symm (ν v.1))) = v.2
        rw [ν.symm_apply_apply]
        cases v.2 <;> cases ε v.1 <;> rfl,
    right_inv := by
      intro v
      apply Prod.ext
      · exact ν.apply_symm_apply v.1
      · change (v.2.xor (ε (ν.symm v.1))).xor (ε (ν.symm v.1)) = v.2
        cases v.2 <;> cases ε (ν.symm v.1) <;> rfl }
  refine ⟨E,(fun _ => rfl),?_⟩
  intro v
  apply Prod.ext
  · rfl
  · change (!v.2).xor (ε v.1) = !(v.2.xor (ε v.1))
    cases v.2 <;> cases ε v.1 <;> rfl

end LinePackings
