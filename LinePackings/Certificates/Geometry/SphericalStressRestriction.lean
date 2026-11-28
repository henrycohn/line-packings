module

public import LinePackings.Geometry.Spherical.HemisphereStresses

/-! # Restricting a contact stress to its positive support

All rows and columns at vertices outside the support vanish. Restricting
the original matrix therefore preserves its quadratic form on every
displacement, including displacements that move vertices outside the support.
The restricted stress annihilates the position columns of its own vertices.
-/

@[expose] public section
namespace LinePackings.Certificates.StressRestriction
open Matrix
variable {n m d : ℕ} (X : Configuration d n) (w : (contactsAt X (coherence X)) → ℝ)

def PositiveVertex (i : Fin n) : Prop :=
  ∃ p : contactsAt X (coherence X), 0 < w p ∧ (i = p.val.val.1 ∨ i = p.val.val.2)

def IsSupport (f : Fin m ↪ Fin n) : Prop :=
  ∀ i, i ∈ Set.range f ↔ PositiveVertex X w i

theorem positiveVertex_iff (i : Fin n) :
    PositiveVertex X w i ↔ ∃ p : IncidentContact X i, 0 < w p.val := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, h.imp Eq.symm Eq.symm⟩, ha⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.val, hp, p.property.imp Eq.symm Eq.symm⟩

theorem diag_pos (hw : ∀ p, 0 ≤ w p) (hc : 0 < coherence X)
    {f : Fin m ↪ Fin n} (hs : IsSupport X w f) (i : Fin m) :
    0 < (contactStressMatrix X w).submatrix f f i i := by
  classical
  obtain ⟨p, hp⟩ := (positiveVertex_iff X w _).mp ((hs _).mp ⟨i,rfl⟩)
  rw [submatrix_apply, contactStressMatrix_apply_diag]
  exact mul_pos (sq_pos_of_pos hc) (hp.trans_le (Finset.single_le_sum
    (f := fun a : IncidentContact X (f i) => w a.val) (fun a _ => hw a.val) (Finset.mem_univ p)))

theorem row_zero (hw : ∀ p, 0 ≤ w p) {i : Fin n} (hi : ¬ PositiveVertex X w i) (j : Fin n) :
    contactStressMatrix X w i j = 0 := by
  simp only [contactStressMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro p _
  by_cases h : 0 < w p
  · have h₁ : i ≠ p.val.val.1 := fun he => hi ⟨p, h, Or.inl he⟩
    have h₂ : i ≠ p.val.val.2 := fun he => hi ⟨p, h, Or.inr he⟩
    simp [contactPairStress, Matrix.vecMulVec_apply, Pi.single_apply, h₁, h₂]
  · rw [le_antisymm (le_of_not_gt h) (hw p), zero_mul]

private theorem sum_support (f : Fin m ↪ Fin n) (g : Fin n → ℝ)
    (off : ∀ i, i ∉ Set.range f → g i = 0) : (∑ i, g i) = ∑ j, g (f j) := by
  classical
  rw [← Finset.sum_map Finset.univ f g]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  apply off i
  rintro ⟨j, rfl⟩
  exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)

theorem mulVec_restrict (hw : ∀ p, 0 ≤ w p) {f : Fin m ↪ Fin n} (hs : IsSupport X w f)
    (u : Fin n → ℝ) :
    (contactStressMatrix X w).submatrix f f *ᵥ (u ∘ f) = (contactStressMatrix X w *ᵥ u) ∘ f := by
  funext i
  apply (sum_support f (fun j => contactStressMatrix X w (f i) j * u j) ?_).symm
  intro j hj
  have h := row_zero X w hw (fun h => hj ((hs j).mpr h)) (f i)
  rw [← (contactStressMatrix_isSymm X w).apply (f i) j, h, zero_mul]

theorem quadratic_restrict (hw : ∀ p, 0 ≤ w p) {f : Fin m ↪ Fin n} (hs : IsSupport X w f)
    (u : Fin n → ℝ) :
    u ⬝ᵥ (contactStressMatrix X w *ᵥ u) =
      (u ∘ f) ⬝ᵥ ((contactStressMatrix X w).submatrix f f *ᵥ (u ∘ f)) := by
  rw [mulVec_restrict X w hw hs]
  apply sum_support
  intro i hi
  have h (j : Fin n) := row_zero X w hw (fun h => hi ((hs i).mpr h)) j
  change u i * (∑ j, contactStressMatrix X w i j * u j) = 0
  simp only [h, zero_mul, Finset.sum_const_zero, mul_zero]

theorem second_variation_eq (hw : ∀ p, 0 ≤ w p) {f : Fin m ↪ Fin n} (hs : IsSupport X w f)
    (V : Configuration d n) :
    ∑ p, w p * secondContactTerm X V p.val =
      - ∑ k : Fin d, (fun i => V (f i) k) ⬝ᵥ
        ((contactStressMatrix X w).submatrix f f *ᵥ (fun i => V (f i) k)) := by
  rw [weighted_secondContactTerm_eq_neg_stress_forms]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ => quadratic_restrict X w hw hs (fun i => V i k))

theorem position_range_le_kernel (X : Configuration 3 n) (w : (contactsAt X (coherence X)) → ℝ)
    (hw : ∀ p, 0 ≤ w p) {f : Fin m ↪ Fin n} (hs : IsSupport X w f)
    (heq : ∀ i, ∑ p, w p • contactPairGradient X p.val i = 0) :
    LinearMap.range (positionColumnMap (X ∘ f)) ≤ LinearMap.ker ((contactStressMatrix X w).submatrix f f).mulVecLin := by
  rintro _ ⟨a,rfl⟩
  have h : contactStressMatrix X w *ᵥ (positionColumnMap X a) = 0 :=
    LinearMap.mem_ker.mp (PatternStress.position_range_le_kernel X w heq ⟨a,rfl⟩)
  apply LinearMap.mem_ker.mpr
  change (contactStressMatrix X w).submatrix f f *ᵥ ((positionColumnMap X a) ∘ f) = 0
  rw [mulVec_restrict X w hw hs, h]
  rfl

end LinePackings.Certificates.StressRestriction
