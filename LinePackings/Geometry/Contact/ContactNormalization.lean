module

public import LinePackings.Geometry.Contact.SignedContacts

/-! # Normalizing representative signs at one contact star -/

@[expose] public section

namespace LinePackings

noncomputable section

theorem abs_gram_signs_reindex {d N : ℕ} (X : Configuration d N)
    (e : Equiv.Perm (Fin N)) (ε : Fin N → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (i j : Fin N) :
    |gram (fun k => ε k • X (e k)) i j| = |gram X (e i) (e j)| := by
  rcases hε i with hi | hi <;> rcases hε j with hj | hj <;>
    simp [gram, Matrix.gram_apply, hi, hj]

theorem contactNeighbors_iff_of_abs_gram_eq {d N : ℕ} {X Y : Configuration d N}
    (e : Equiv.Perm (Fin N)) (hc : coherence X = coherence Y)
    (habs : ∀ i j, |gram Y i j| = |gram X (e i) (e j)|) (i j : Fin N) :
    j ∈ contactNeighbors Y i ↔ e j ∈ contactNeighbors X (e i) := by
  simp only [mem_contactNeighbors]
  change (j ≠ i ∧ |gram Y i j| = coherence Y) ↔
    (e j ≠ e i ∧ |gram X (e i) (e j)| = coherence X)
  constructor
  · rintro ⟨hne, hvalue⟩
    exact ⟨e.injective.ne hne, (habs i j).symm.trans (hvalue.trans hc.symm)⟩
  · rintro ⟨hne, hvalue⟩
    exact ⟨fun h => hne (congrArg e h), (habs i j).trans (hvalue.trans hc)⟩

/-- Every configuration can be reindexed and signed so that the contacts
incident to label zero have positive Gram entries. -/
theorem exists_contact_normalization {d N : ℕ} (X : Configuration d (N+1))
    (e : Equiv.Perm (Fin (N+1))) :
    ∃ Y : Configuration d (N+1), Congruent X Y ∧
      (∀ i j, |gram Y i j| = |gram X (e i) (e j)|) ∧
      (StrictContactStars X → StrictContactStars Y) ∧
      (∀ j, j ∈ contactNeighbors Y 0 → gram Y 0 j = coherence Y) := by
  classical
  let ε : Fin (N+1) → ℝ := fun i =>
    if i = 0 ∨ gram X (e 0) (e i) = coherence X then 1 else -1
  let Y : Configuration d (N+1) := fun i => ε i • X (e i)
  have hε (i : Fin (N+1)) : ε i = 1 ∨ ε i = -1 := by
    unfold ε
    split <;> simp
  have hcong : Congruent X Y :=
    (congruent_reindex X e).trans (congruent_signs (X ∘ e) ε hε)
  have habs (i j : Fin (N+1)) : |gram Y i j| = |gram X (e i) (e j)| :=
    abs_gram_signs_reindex X e ε hε i j
  refine ⟨Y, hcong, habs, strictContactStars_signs_reindex e ε hε, ?_⟩
  intro j hj
  have hj0 := (mem_contactNeighbors.mp hj).1
  have hg : |gram X (e 0) (e j)| = coherence X := by
    rw [← habs, hcong.coherence_eq]
    exact (mem_contactNeighbors.mp hj).2
  have hε0 : ε 0 = 1 := by simp [ε]
  change inner ℝ (ε 0 • X (e 0)) (ε j • X (e j)) = coherence Y
  rw [real_inner_smul_left, real_inner_smul_right, hε0, one_mul,
    ← hcong.coherence_eq]
  change ε j * gram X (e 0) (e j) = coherence X
  rcases (abs_eq (coherence_nonneg X)).mp hg with hp | hn
  · simp only [ε, hp, or_true, ite_true, one_mul]
  · by_cases hp : gram X (e 0) (e j) = coherence X
    · simp only [ε, hp, or_true, ite_true, one_mul]
    · have he : ε j = -1 := ite_eq_right (not_or_intro hj0 hp)
      rw [he, hn]
      ring

end
end LinePackings
