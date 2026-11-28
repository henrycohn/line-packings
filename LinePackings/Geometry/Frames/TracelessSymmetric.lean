module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

/-! The independent upper-triangular coordinates of a traceless symmetric array. -/

@[expose] public section
namespace LinePackings

/-- The upper triangle with one diagonal coordinate omitted. -/
abbrev IndependentSymmetricCoordinates (ι : Type*) [LinearOrder ι] (o : ι) :=
  {p : ι × ι // p.1 ≤ p.2 ∧ p ≠ (o, o)}

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ]

/-- Symmetry and zero trace recover the omitted coordinates. -/
theorem traceless_symmetric_eq_zero (o : ι) (v : ι × ι → ℝ)
    (hs : ∀ a b, v (a, b) = v (b, a))
    (ht : ∑ a, v (a, a) = 0)
    (hz : ∀ p : IndependentSymmetricCoordinates ι o, v p.val = 0) : v = 0 := by
  classical
  have hother (a b : ι) (h : (a, b) ≠ (o, o)) : v (a, b) = 0 := by
    rcases le_total a b with hab | hba
    · exact hz ⟨(a, b), hab, h⟩
    · rw [hs a b]
      exact hz ⟨(b, a), hba, fun he => h (by simpa only [Prod.mk.injEq, and_comm] using he)⟩
  have hdiag : v (o, o) = 0 := by
    have hsum : (∑ a, v (a, a)) = v (o, o) := by
      apply Finset.sum_eq_single o
      · intro a ha hao
        exact hother a a (fun h => hao (congrArg Prod.fst h))
      · simp
    rw [hsum] at ht
    exact ht
  funext p
  by_cases hp : p = (o, o)
  · simpa only [hp, Pi.zero_apply] using hdiag
  · exact hother p.1 p.2 hp

/-- A matrix of traceless symmetric columns has at most the number of independent
upper-triangular coordinates as its rank. -/
theorem rank_le_independent_symmetric_coordinates (o : ι)
    (A : Matrix (ι × ι) κ ℝ)
    (hs : ∀ j a b, A (a, b) j = A (b, a) j)
    (ht : ∀ j, ∑ a, A (a, a) j = 0) :
    A.rank ≤ Fintype.card (IndependentSymmetricCoordinates ι o) := by
  classical
  let f : LinearMap.range A.mulVecLin →ₗ[ℝ]
      (IndependentSymmetricCoordinates ι o → ℝ) :=
    LinearMap.pi fun p => (LinearMap.proj p.val).comp (LinearMap.range A.mulVecLin).subtype
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    let v : ι × ι → ℝ := (x : ι × ι → ℝ) - y
    have hv : v ∈ LinearMap.range A.mulVecLin := (x - y).property
    obtain ⟨w, hw⟩ := hv
    apply traceless_symmetric_eq_zero o v
    · intro a b
      rw [← hw]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hs j a b]
    · rw [← hw]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ht, zero_mul]
      simp
    · intro p
      exact sub_eq_zero.mpr (congrFun hxy p)
  simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective hf

/-- The five independent entries in dimension three. -/
theorem card_independent_symmetric_three :
    Fintype.card (IndependentSymmetricCoordinates (Fin 3) 0) = 5 := by decide

/-- The nine independent entries in dimension four. -/
theorem card_independent_symmetric_four :
    Fintype.card (IndependentSymmetricCoordinates (Fin 4) 0) = 9 := by decide

end LinePackings
