module

public import LinePackings.Geometry.CompactConfigurations
public import LinePackings.Congruence

/-!
# Compact congruence classes of unit configurations

The signed Gram characterization makes each class a finite union of closed
sets. Intersecting with the compact product of unit spheres proves compactness
without needing a separate compactness theorem for the orthogonal group.
-/

public section

namespace LinePackings

theorem Congruent.unit_norm {d N : ℕ} {X Y : Configuration d N}
    (h : Congruent X Y) (hX : ∀ i, ‖X i‖ = 1) : ∀ i, ‖Y i‖ = 1 := by
  obtain ⟨U, e, ε, hε, hY⟩ := h
  intro i
  rw [hY i, norm_smul, U.norm_map, hX (e i)]
  rcases hε i with hi | hi <;> simp only [hi, norm_one, norm_neg, mul_one]

/-- The entire ambient congruence class is closed, including non-spanning configurations. -/
theorem isClosed_congruent {d N : ℕ} (Y : Configuration d N) :
    IsClosed {X : Configuration d N | Congruent X Y} := by
  classical
  let signs := {ε : Fin N → ℝ | ∀ i, ε i = 1 ∨ ε i = -1}
  have hsigns : signs.Finite := by
    simpa only [signs, Set.mem_insert_iff, Set.mem_singleton_iff] using
      Set.Finite.pi' (fun _ : Fin N => (Set.finite_singleton (-1 : ℝ)).insert 1)
  have hrepr : {X : Configuration d N | Congruent X Y} =
      ⋃ e : Equiv.Perm (Fin N), ⋃ ε ∈ signs,
        {X : Configuration d N | ∀ i j,
          inner ℝ (X (e i)) (X (e j)) = ε i * ε j * inner ℝ (Y i) (Y j)} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ← gramMatches_gram_iff_congruent,
      GramMatches, signs, gram, Matrix.gram_apply, exists_prop]
  rw [hrepr]
  apply isClosed_iUnion_of_finite
  intro e
  apply hsigns.isClosed_biUnion
  intro ε _
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j =>
    isClosed_eq ((continuous_apply (e i)).inner (continuous_apply (e j))) continuous_const))

theorem isCompact_congruent {d N : ℕ} (Y : Configuration d N) (hY : ∀ i, ‖Y i‖ = 1) :
    IsCompact {X : Configuration d N | Congruent X Y} :=
  isCompact_unitConfigurations.of_isClosed_subset (isClosed_congruent Y)
    (fun _ h => h.symm.unit_norm hY)

end LinePackings
