module

public import LinePackings.Optimality.SecondOrderStressDescent
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! # Reduction of the stress alternative to minimal positive supports

If a stress contains a smaller nonnegative stress support, subtract the
largest positive multiple that preserves nonnegativity. Both summands
now have strictly smaller support. Induction applies to any linear
functional of the weights, in particular the second variation.
-/

@[expose] public section

namespace LinePackings

noncomputable def positiveWeightSupport {ι : Type*} [Fintype ι] (w : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => 0 < w i)

theorem mem_positiveWeightSupport {ι : Type*} [Fintype ι] {w : ι → ℝ} {i : ι} :
    i ∈ positiveWeightSupport w ↔ 0 < w i := by simp [positiveWeightSupport]

/-- No nonzero nonnegative vector in the same subspace is supported on a
proper subset of this positive support. -/
def MinimalPositiveSupport {ι : Type*} [Fintype ι] (C : Submodule ℝ (ι → ℝ)) (w : ι → ℝ) : Prop :=
  ∀ u ∈ C, (∀ i, 0 ≤ u i) → (∃ i, 0 < u i) →
    ¬ positiveWeightSupport u ⊂ positiveWeightSupport w

/-- Subtracting a positive multiple of a supported vector kills at least
one positive coordinate and never creates a negative one. -/
theorem subtract_supported_weights {ι : Type*} [Fintype ι] {v u : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, 0 ≤ u i) (hp : ∃ i, 0 < u i)
    (hsub : positiveWeightSupport u ⊆ positiveWeightSupport v) :
    ∃ a : ℝ, 0 < a ∧ (∀ i, 0 ≤ (v-a • u) i) ∧
      positiveWeightSupport (v-a • u) ⊂ positiveWeightSupport v := by
  classical
  obtain ⟨j,hj⟩ := hp
  have hn : (positiveWeightSupport u).Nonempty := ⟨j,mem_positiveWeightSupport.mpr hj⟩
  obtain ⟨i,hi,hle⟩ := (positiveWeightSupport u).exists_min_image (fun k => v k / u k) hn
  let a := v i / u i
  have hui : 0 < u i := mem_positiveWeightSupport.mp hi
  have hvi := mem_positiveWeightSupport.mp (hsub hi)
  have ha : 0 < a := div_pos hvi hui
  refine ⟨a,ha,?_,?_⟩
  · intro k
    change 0 ≤ v k - a * u k
    rcases (hu k).eq_or_lt with h₀ | hpos
    · rw [← h₀,mul_zero,sub_zero]; exact hv k
    · exact sub_nonneg.mpr ((le_div_iff₀ hpos).mp (hle k (mem_positiveWeightSupport.mpr hpos)))
  · have zero_at_i : (v-a • u) i = 0 := by
      change v i - (v i/u i)*u i = 0
      rw [div_mul_cancel₀ _ hui.ne',sub_self]
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun k hk => ?_,?_⟩
    · have hpos := mem_positiveWeightSupport.mp hk
      change 0 < v k - a*u k at hpos
      exact mem_positiveWeightSupport.mpr ((mul_nonneg ha.le (hu k)).trans_lt (sub_pos.mp hpos))
    · intro he
      exact (mem_positiveWeightSupport.mp (he.symm ▸ hsub hi)).ne' zero_at_i

/-- A nonzero nonnegative equilibrium on a subset of a minimal support
spans the same ray. In particular a contained equilibrium cycle exhausts
a minimal support. -/
theorem eq_pos_smul_of_minimal_support {ι : Type*} [Fintype ι] {C : Submodule ℝ (ι → ℝ)}
    {v u : ι → ℝ} (hvC : v ∈ C) (huC : u ∈ C) (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, 0 ≤ u i)
    (hp : ∃ i, 0 < u i) (hsub : positiveWeightSupport u ⊆ positiveWeightSupport v)
    (hm : MinimalPositiveSupport C v) : ∃ a : ℝ, 0 < a ∧ v = a • u := by
  obtain ⟨a,ha,hz,hs⟩ := subtract_supported_weights hv hu hp hsub
  refine ⟨a,ha,sub_eq_zero.mp ?_⟩
  by_contra hne
  have hpos : ∃ i, 0 < (v-a • u) i := by
    by_contra! h
    exact hne (funext fun i => le_antisymm (h i) (hz i))
  exact hm _ (C.sub_mem hvC (C.smul_mem _ huC)) hz hpos hs

theorem linearForm_neg_of_minimal_supports {ι : Type*} [Fintype ι]
    (C : Submodule ℝ (ι → ℝ)) (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hmin : ∀ u ∈ C, (∀ i, 0 ≤ u i) → (∃ i, 0 < u i) → MinimalPositiveSupport C u → f u < 0)
    (w : ι → ℝ) (hC : w ∈ C) (hw : ∀ i, 0 ≤ w i) (hp : ∃ i, 0 < w i) :
    f w < 0 := by
  classical
  suffices h : ∀ n, ∀ v ∈ C, (∀ i, 0 ≤ v i) → (∃ i, 0 < v i) →
      (positiveWeightSupport v).card = n → f v < 0 by exact h _ _ hC hw hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv hvn hvp hcard
    by_cases hm : MinimalPositiveSupport C v
    · exact hmin v hv hvn hvp hm
    · simp only [MinimalPositiveSupport,not_forall] at hm
      obtain ⟨u,hu,hnon,hpos,hsub⟩ := by simpa only [Classical.not_imp,not_not] using hm
      obtain ⟨a,ha,hz,hsubz⟩ := subtract_supported_weights hvn hnon hpos hsub.subset
      let z := v - a • u
      have hzC : z ∈ C := C.sub_mem hv (C.smul_mem a hu)
      obtain ⟨j,hj,hju⟩ := Finset.exists_of_ssubset hsub
      have hj₀ := le_antisymm (le_of_not_gt (mt mem_positiveWeightSupport.mpr hju)) (hnon j)
      have hzp : ∃ j, 0 < z j := by
        refine ⟨j,?_⟩
        change 0 < v j - a * u j
        simpa only [hj₀,mul_zero,sub_zero] using mem_positiveWeightSupport.mp hj
      have smaller (y : ι → ℝ) (hy : positiveWeightSupport y ⊂ positiveWeightSupport v) :
          (positiveWeightSupport y).card < n := hcard ▸ Finset.card_lt_card hy
      have hu' := ih _ (smaller u hsub) u hu hnon hpos rfl
      have hz' := ih _ (smaller z hsubz) z hzC hz hzp rfl
      have eqn : z+a • u = v := sub_add_cancel _ _
      rw [← eqn,map_add,map_smul,smul_eq_mul]
      exact add_neg hz' (mul_neg_of_pos_of_neg ha hu')

/-- The linear subspace of signed equilibrium weights, before the
nonnegativity constraints. -/
noncomputable def equilibriumWeights {d N : ℕ} (X : Configuration d N) :
    Submodule ℝ ((contactsAt X (coherence X)) → ℝ) where
  carrier := {w | ∀ i, ∑ p, w p • contactPairGradient X p.val i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,hu i,hv i,add_zero]
  smul_mem' := by
    intro r u hu i
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,hu i,smul_zero]

/-- The full affine alternative follows by checking only stresses with
minimal nonzero support. The same velocity must work for all of them. -/
theorem not_isLocalMinOn_of_minimal_stress_variations {d N : ℕ} {X : Configuration d N}
    (hu : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) (V : Configuration d N)
    (ht : ∀ i, inner ℝ (X i) (V i) = 0)
    (hf : ∀ i j, i ≠ j → |inner ℝ (X i) (X j)| = coherence X →
      inner ℝ (V i) (X j) + inner ℝ (X i) (V j) = 0)
    (hmin : ∀ w ∈ equilibriumWeights X, (∀ p, 0 ≤ w p) → (∃ p, 0 < w p) →
      MinimalPositiveSupport (equilibriumWeights X) w →
      ∑ p, w p * secondContactTerm X V p.val < 0) :
    ¬ IsLocalMinOn coherence {Y : Configuration d N | ∀ i, ‖Y i‖ = 1} X := by
  let Q : ((contactsAt X (coherence X)) → ℝ) →ₗ[ℝ] ℝ :=
    ∑ p, (secondContactTerm X V p.val) • LinearMap.proj p
  have hQ (w) : Q w = ∑ p, w p * secondContactTerm X V p.val := by
    simp only [Q,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,mul_comm]
  apply not_isLocalMinOn_coherence_of_stress_second_variation hu hc V ht hf
  intro w hw hp heq
  rw [← hQ]
  exact linearForm_neg_of_minimal_supports (equilibriumWeights X) Q
    (fun u hC hn hpos h => (hQ u).symm ▸ hmin u hC hn hpos h) w heq hw hp

end LinePackings
