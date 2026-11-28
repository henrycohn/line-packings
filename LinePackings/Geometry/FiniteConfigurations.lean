module

public import LinePackings.Congruence
public import LinePackings.Constructions
public import Mathlib.Data.Fin.Tuple.Basic

/-! Concatenation and finite signed covers of configurations. -/

public section
namespace LinePackings

/-- If an ambient isometry sends every line into an equally sized reference
family, distinctness makes this inclusion a full signed, permuted congruence. -/
theorem congruent_of_signed_cover {d N : ℕ} {X Y : Configuration d N}
    (hX : IsLinePacking X) (U : Space d ≃ₗᵢ[ℝ] Space d)
    (hcover : ∀ i, ∃ j, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ U (X i) = s • Y j) :
    Congruent X Y := by
  classical
  choose g s hs hU using hcover
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hne
    have he : s j • U (X i) = s i • U (X j) := by
      rw [hU i, hU j, hij, smul_smul, smul_smul, mul_comm (s j) (s i)]
    have hor : U (X i) = U (X j) ∨ U (X i) = -U (X j) := by
      rcases hs i with hi | hi <;> rcases hs j with hj | hj
      · left
        simpa only [hi, hj, one_smul] using he
      · right
        simpa only [hi, hj, one_smul, neg_one_smul, neg_neg] using congrArg Neg.neg he
      · right
        simpa only [hi, hj, one_smul, neg_one_smul] using he
      · left
        simpa only [hi, hj, neg_one_smul, neg_neg] using congrArg Neg.neg he
    rcases hor with heq | hneg
    · exact (hX.2 i j hne).1 (U.injective heq)
    · apply (hX.2 i j hne).2
      apply U.injective
      simpa only [map_neg] using hneg
  let e : Equiv.Perm (Fin N) := Equiv.ofBijective g
    ⟨hg, Finite.surjective_of_injective hg⟩
  refine ⟨U, e.symm, fun j => s (e.symm j), fun j => hs (e.symm j), ?_⟩
  intro j
  rw [hU (e.symm j), show g (e.symm j) = j from e.apply_symm_apply j]
  rcases hs (e.symm j) with h | h <;> simp only [h, one_smul, neg_one_smul, neg_neg]

/-- Concatenating two unit families preserves unit length. -/
theorem append_unit {d M N : ℕ} (X : Configuration d M) (Y : Configuration d N)
    (hX : ∀ i, ‖X i‖ = 1) (hY : ∀ j, ‖Y j‖ = 1) (i : Fin (M + N)) :
    ‖Fin.append X Y i‖ = 1 := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hX i
  · simpa only [Fin.append_right] using hY j

/-- A coherence bound for a concatenation follows from the two internal bounds
and all cross inner-product bounds. -/
theorem coherence_append_le {d M N : ℕ} (X : Configuration d M) (Y : Configuration d N)
    {c : ℝ} (hc : 0 ≤ c) (hX : coherence X ≤ c) (hY : coherence Y ≤ c)
    (hcross : ∀ i j, |inner ℝ (X i) (Y j)| ≤ c) : coherence (Fin.append X Y) ≤ c := by
  apply (coherence_le_iff _ hc).mpr
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · intro j
    refine Fin.addCases (fun c => ?_) (fun e => ?_) j
    · intro hne
      have hac : a ≠ c := fun h => hne (congrArg (Fin.castAdd N) h)
      simpa only [Fin.append_left] using (abs_inner_le_coherence X hac).trans hX
    · intro _
      simpa only [Fin.append_left, Fin.append_right] using hcross a e
  · intro j
    refine Fin.addCases (fun c => ?_) (fun e => ?_) j
    · intro _
      rw [Fin.append_right, Fin.append_left, real_inner_comm]
      exact hcross c b
    · intro hne
      have hbe : b ≠ e := fun h => hne (congrArg (Fin.natAdd M) h)
      simpa only [Fin.append_right] using (abs_inner_le_coherence Y hbe).trans hY

/-- An orthonormal family of ambient cardinality can be sent to the coordinate
basis by an isometry of the whole ambient space. -/
theorem exists_isometry_of_orthonormal_basis {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Space d) (hB : Orthonormal ℝ B) (hc : Fintype.card κ = d) :
    ∃ e : κ ≃ Fin d, ∃ U : Space d ≃ₗᵢ[ℝ] Space d,
      ∀ i, U (B i) = EuclideanSpace.single (e i) 1 := by
  classical
  let e : κ ≃ Fin d := Fintype.equivFinOfCardEq hc
  have hB' : Orthonormal ℝ (fun i : Fin d => B (e.symm i)) := hB.comp e.symm e.symm.injective
  have haxes : Orthonormal ℝ (fun i : Fin d => EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_gram_eq
    (fun i => B (e.symm i)) (fun i => EuclideanSpace.single i (1 : ℝ))
    (fun i j => (orthonormal_iff_ite.mp hB' i j).trans (orthonormal_iff_ite.mp haxes i j).symm)
  refine ⟨e, U, fun i => ?_⟩
  simpa only [Equiv.symm_apply_apply] using hU (e i)

/-- In a normalized orthonormal basis, coordinates are the original inner products. -/
theorem isometry_basis_coordinate {κ : Type*} {d : ℕ} (B : κ → Space d)
    (e : κ ≃ Fin d) (U : Space d ≃ₗᵢ[ℝ] Space d)
    (hU : ∀ i, U (B i) = EuclideanSpace.single (e i) 1) (v : Space d) (a : Fin d) :
    U v a = inner ℝ (B (e.symm a)) v := by
  calc
    U v a = inner ℝ (EuclideanSpace.single a 1) (U v) := by
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    _ = inner ℝ (U (B (e.symm a))) (U v) := by rw [hU, Equiv.apply_symm_apply]
    _ = inner ℝ (B (e.symm a)) v := U.inner_map_map _ _

/-- A basis block and a complete finite list of compatible flat directions
classify the whole configuration. Distinctness supplies the final bijection. -/
theorem congruent_basis_completion {d K : ℕ} (X : Configuration d (d + K))
    (hX : IsLinePacking X) (Y : Configuration d K) (s : Set (Fin (d + K)))
    (hc : Nat.card s = d) (hB : Orthonormal ℝ (fun i : s => X i.val)) (q : ℝ)
    (hcross : ∀ i : s, ∀ j, j ∉ s → |inner ℝ (X i.val) (X j)| = q)
    (hcomplete : ∀ v : Space d, (∀ a, |v a| = q) → ∃ i, v = Y i ∨ v = -Y i) :
    Congruent X (Fin.append (coordinateAxes (le_refl d)) Y) := by
  classical
  obtain ⟨e, U, hU⟩ := exists_isometry_of_orthonormal_basis
    (fun i : s => X i.val) hB (by simpa only [Nat.card_eq_fintype_card] using hc)
  apply congruent_of_signed_cover hX U
  intro i
  by_cases hi : i ∈ s
  · refine ⟨Fin.castAdd K (e ⟨i, hi⟩), 1, Or.inl rfl, ?_⟩
    simpa only [one_smul, Fin.append_left, coordinateAxes, Fin.castLE_refl] using hU ⟨i, hi⟩
  · have hflat : ∀ a, |U (X i) a| = q := by
      intro a
      rw [isometry_basis_coordinate (fun k : s => X k.val) e U hU]
      exact hcross (e.symm a) i hi
    obtain ⟨j, hj | hj⟩ := hcomplete (U (X i)) hflat
    · refine ⟨Fin.natAdd d j, 1, Or.inl rfl, ?_⟩
      simpa only [one_smul, Fin.append_right] using hj
    · refine ⟨Fin.natAdd d j, -1, Or.inr rfl, ?_⟩
      simpa only [neg_one_smul, Fin.append_right] using hj

end LinePackings
