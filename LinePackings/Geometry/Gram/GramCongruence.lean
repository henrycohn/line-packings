module

public import LinePackings.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Gram matrices and ambient orthogonal congruence

Equality of Gram matrices induces an isometry on the generated subspaces.
Mathlib's finite-dimensional extension theorem then supplies an orthogonal
map of the whole ambient space; the configurations need not span that space.
-/

public section

namespace LinePackings

/-- Equal Gram matrices give an ambient orthogonal map, without a spanning assumption. -/
theorem exists_linearIsometryEquiv_of_gram_eq {d N : ℕ}
    (X Y : Configuration d N)
    (h : ∀ i j, inner ℝ (X i) (X j) = inner ℝ (Y i) (Y j)) :
    ∃ U : Space d ≃ₗᵢ[ℝ] Space d, ∀ i, U (X i) = Y i := by
  let f := Finsupp.linearCombination ℝ X
  let g := Finsupp.linearCombination ℝ Y
  have hinner (a b : Fin N →₀ ℝ) :
      inner ℝ (f a) (f b) = inner ℝ (g a) (g b) := by
    simp only [f, g, Finsupp.linearCombination_apply, Finsupp.sum_inner,
      Finsupp.inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  have hker : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    intro a ha
    have hf : f a = 0 := by
      exact congrArg Subtype.val (LinearMap.mem_ker.mp ha)
    apply LinearMap.mem_ker.mpr
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← hinner, hf, inner_zero_left]
  let L : LinearMap.range f →ₗ[ℝ] Space d :=
    f.rangeRestrict.liftOfSurjective f.surjective_rangeRestrict ⟨g, hker⟩
  have hL (a : Fin N →₀ ℝ) : L (f.rangeRestrict a) = g a :=
    LinearMap.equivOfSurjective_apply f.surjective_rangeRestrict hker
  have hLinner (v w : LinearMap.range f) :
      inner ℝ (L v) (L w) = inner ℝ v w := by
    obtain ⟨a, rfl⟩ := f.surjective_rangeRestrict v
    obtain ⟨b, rfl⟩ := f.surjective_rangeRestrict w
    change inner ℝ (L (f.rangeRestrict a)) (L (f.rangeRestrict b)) =
      inner ℝ (f a) (f b)
    rw [hL, hL, hinner]
  let T : LinearMap.range f →ₗᵢ[ℝ] Space d := L.isometryOfInner hLinner
  let U : Space d ≃ₗᵢ[ℝ] Space d :=
    LinearIsometryEquiv.ofSurjective T.extend
      (LinearMap.surjective_of_injective T.extend.injective)
  refine ⟨U, ?_⟩
  intro i
  have hx : (f.rangeRestrict (Finsupp.single i 1) : Space d) = X i := by
    change f (Finsupp.single i 1) = X i
    simp only [f, Finsupp.linearCombination_single, one_smul]
  calc
    U (X i) = T.extend (f.rangeRestrict (Finsupp.single i 1)) := by
      change T.extend (X i) = T.extend _
      rw [hx]
    _ = T (f.rangeRestrict (Finsupp.single i 1)) := T.extend_apply _
    _ = g (Finsupp.single i 1) := hL _
    _ = Y i := by simp only [g, Finsupp.linearCombination_single, one_smul]

/-- Switching and permuting a realizable Gram matrix is exactly congruence of line lists. -/
theorem gramMatches_gram_iff_congruent {d N : ℕ} (X Y : Configuration d N) :
    GramMatches X (gram Y) ↔ Congruent X Y := by
  constructor
  · rintro ⟨e, ε, hε, h⟩
    let Z : Configuration d N := fun i => ε i • Y i
    have hXZ : ∀ i j, inner ℝ (X (e i)) (X (e j)) = inner ℝ (Z i) (Z j) := by
      intro i j
      rw [h i j]
      simp only [Z, gram, Matrix.gram_apply, real_inner_smul_left,
        real_inner_smul_right, mul_assoc, mul_left_comm]
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_gram_eq (X ∘ e) Z hXZ
    refine ⟨U, e, ε, hε, ?_⟩
    intro i
    change Y i = ε i • U ((X ∘ e) i)
    rw [hU i]
    rcases hε i with hi | hi <;> simp only [Z, hi, one_smul, neg_one_smul, neg_neg]
  · rintro ⟨U, e, ε, hε, h⟩
    refine ⟨e, ε, hε, ?_⟩
    intro i j
    simp only [gram, Matrix.gram_apply, h i, h j, real_inner_smul_left,
      real_inner_smul_right, U.inner_map_map]
    rcases hε i with hi | hi <;> rcases hε j with hj | hj <;>
      simp only [hi, hj, one_mul, neg_mul, mul_neg, neg_neg]

end LinePackings
