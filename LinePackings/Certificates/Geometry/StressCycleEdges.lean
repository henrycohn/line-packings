module

public import LinePackings.Geometry.CheckedFourCycles
public import LinePackings.Geometry.Contact.PackingContacts

/-! # Unordered contact pairs on a signed four-cycle -/

@[expose] public section
namespace LinePackings.SignedFourCycle

/-- An unsigned packing pair is the indicated edge of the cycle. -/
def IsEdgeAt {N : ℕ} (q : SignedFourCycle N) (k : Fin 4) (e : PackingPair N) : Prop :=
  e.val = (q.label k,q.label (finRotate 4 k)) ∨ e.val = (q.label (finRotate 4 k),q.label k)

theorem IsEdgeAt.unique {N : ℕ} {q : SignedFourCycle N} {i : Fin 4} {a b : PackingPair N}
    (ha : q.IsEdgeAt i a) (hb : q.IsEdgeAt i b) : a = b := by
  have h₁ := a.property
  have h₂ := b.property
  apply Subtype.ext
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ha.trans hb.symm
  · rw [ha] at h₁; rw [hb] at h₂; exact (lt_asymm h₁ h₂).elim
  · rw [ha] at h₁; rw [hb] at h₂; exact (lt_asymm h₁ h₂).elim
  · exact ha.trans hb.symm

theorem IsEdgeAt.endpoint {N : ℕ} {q : SignedFourCycle N} {i : Fin 4} {a : PackingPair N}
    (ha : q.IsEdgeAt i a) {v : Fin N} (hv : a.val.1 = v ∨ a.val.2 = v) :
    v = q.label i ∨ v = q.label (finRotate 4 i) := by
  rcases ha with h | h <;> rw [h] at hv
  · exact hv.imp Eq.symm Eq.symm
  · exact hv.symm.imp Eq.symm Eq.symm

end LinePackings.SignedFourCycle
