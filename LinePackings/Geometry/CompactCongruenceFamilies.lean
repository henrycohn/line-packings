module

public import LinePackings.Geometry.CompactCongruence

/-! # Compact families and their full congruence saturations -/

public section

namespace LinePackings

theorem isClosed_congruent_relation {d N : ℕ} :
    IsClosed {p : Configuration d N × Configuration d N | Congruent p.1 p.2} := by
  classical
  let signs := {ε : Fin N → ℝ | ∀ i, ε i = 1 ∨ ε i = -1}
  have hsigns : signs.Finite := by
    simpa only [signs, Set.mem_insert_iff, Set.mem_singleton_iff] using
      Set.Finite.pi' (fun _ : Fin N => (Set.finite_singleton (-1 : ℝ)).insert 1)
  have hrepr : {p : Configuration d N × Configuration d N | Congruent p.1 p.2} =
      ⋃ e : Equiv.Perm (Fin N), ⋃ ε ∈ signs,
        {p : Configuration d N × Configuration d N | ∀ i j,
          inner ℝ (p.1 (e i)) (p.1 (e j)) = ε i*ε j*inner ℝ (p.2 i) (p.2 j)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ← gramMatches_gram_iff_congruent,
      GramMatches, signs, gram, Matrix.gram_apply, exists_prop]
  rw [hrepr]
  apply isClosed_iUnion_of_finite
  intro e
  apply hsigns.isClosed_biUnion
  intro ε _
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_eq
  · exact ((continuous_apply (e i)).comp continuous_fst).inner
      ((continuous_apply (e j)).comp continuous_fst)
  · exact continuous_const.mul (((continuous_apply i).comp continuous_snd).inner
      ((continuous_apply j).comp continuous_snd))

/-- Closing a compact family of unit configurations under all congruences preserves compactness. -/
theorem isCompact_congruent_family {d N : ℕ} {C : Set (Configuration d N)}
    (hC : IsCompact C) (hunit : ∀ Y ∈ C, ∀ i, ‖Y i‖ = 1) :
    IsCompact {X : Configuration d N | ∃ Y ∈ C, Congruent X Y} := by
  let K : Set (Configuration d N × Configuration d N) :=
    ({X : Configuration d N | ∀ i, ‖X i‖ = 1} ×ˢ C) ∩ {p | Congruent p.1 p.2}
  have hK : IsCompact K :=
    (isCompact_unitConfigurations.prod hC).inter_right isClosed_congruent_relation
  have heq : Prod.fst '' K = {X : Configuration d N | ∃ Y ∈ C, Congruent X Y} := by
    ext X
    constructor
    · rintro ⟨⟨Z, Y⟩, ⟨⟨hZ, hY⟩, hcong⟩, rfl⟩
      exact ⟨Y, hY, hcong⟩
    · rintro ⟨Y, hY, hcong⟩
      exact ⟨(X,Y), ⟨⟨hcong.symm.unit_norm (hunit Y hY), hY⟩, hcong⟩, rfl⟩
  rw [← heq]
  exact hK.image continuous_fst

end LinePackings
