module

public import LinePackings.Optimality.SecondOrderStressDescent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The scaled stress matrix of the complete contact set -/

@[expose] public section

namespace LinePackings

open scoped Matrix

noncomputable def contactPairStress {d N : ℕ} (X : Configuration d N) (p : PackingPair N) :
    Matrix (Fin N) (Fin N) ℝ :=
  let i := p.val.1
  let j := p.val.2
  let e : Fin N → ℝ := Pi.single i 1
  let f : Fin N → ℝ := Pi.single j 1
  (coherence X)^2 • (Matrix.vecMulVec e e + Matrix.vecMulVec f f) -
    inner ℝ (X i) (X j) • (Matrix.vecMulVec e f + Matrix.vecMulVec f e)

noncomputable def contactStressMatrix {d N : ℕ} (X : Configuration d N)
    (w : (contactsAt X (coherence X)) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ p, w p • contactPairStress X p.val

private theorem contactPairStress_mulVec {d N : ℕ} (X : Configuration d N)
    (p : PackingPair N) (u : Fin N → ℝ) :
    let i := p.val.1
    let j := p.val.2
    let g := inner ℝ (X i) (X j)
    let c := coherence X
    contactPairStress X p *ᵥ u =
      Pi.single i (c^2*u i-g*u j) + Pi.single j (c^2*u j-g*u i) := by
  dsimp only [contactPairStress]
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.add_mulVec,
    Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec]
  simp only [single_dotProduct,one_mul]
  have hij := ne_of_lt p.property
  ext a
  by_cases hi : a = p.val.1 <;> by_cases hj : a = p.val.2 <;>
    simp [hi,hj,hij,hij.symm,Pi.smul_apply,smul_eq_mul]

private theorem matrix_dot_mulVec_contactPairStress {d N : ℕ} (X : Configuration d N)
    (p : PackingPair N) (u : Fin N → ℝ) :
    u ⬝ᵥ (contactPairStress X p *ᵥ u) =
      (coherence X)^2*((u p.val.1)^2+(u p.val.2)^2) -
        2 * inner ℝ (X p.val.1) (X p.val.2) * u p.val.1 * u p.val.2 := by
  rw [contactPairStress_mulVec,dotProduct_add,dotProduct_single,dotProduct_single]
  ring

theorem contactPairStress_mulVec_coordinate {d N : ℕ} (X : Configuration d N)
    (p : (contactsAt X (coherence X))) (k : Fin d) :
    contactPairStress X p.val *ᵥ (fun i => X i k) =
      -fun i => contactPairGradient X p.val i k := by
  have h := congrArg (fun x : ℝ => x^2) (mem_contactsAt.mp p.property)
  rw [sq_abs] at h
  rw [contactPairStress_mulVec]
  have hij := ne_of_lt p.val.property
  ext a
  by_cases hi : a = p.val.val.1
  · subst a
    simp only [contactPairGradient,Pi.add_apply,Pi.single_apply,hij,Pi.neg_apply,PiLp.smul_apply,
      PiLp.sub_apply,smul_eq_mul,ite_true,ite_false,add_zero]
    linear_combination -(X p.val.val.1 k)*h
  by_cases hj : a = p.val.val.2
  · subst a
    simp only [contactPairGradient,Pi.add_apply,Pi.single_apply,hij.symm,Pi.neg_apply,PiLp.smul_apply,
      PiLp.sub_apply,smul_eq_mul,ite_true,ite_false,zero_add]
    linear_combination -(X p.val.val.2 k)*h
  · simp only [contactPairGradient,Pi.add_apply,Pi.single_apply,hi,hj,Pi.neg_apply,PiLp.zero_apply,
      ite_false,add_zero,neg_zero]

private theorem sum_stress_mulVec {d N : ℕ} (X : Configuration d N)
    (w : (contactsAt X (coherence X)) → ℝ) (u : Fin N → ℝ) :
    contactStressMatrix X w *ᵥ u = ∑ p, w p • (contactPairStress X p.val *ᵥ u) := by
  classical
  let F : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] (Fin N → ℝ) := {
    toFun := fun M => M *ᵥ u
    map_add' := fun M K => Matrix.add_mulVec M K u
    map_smul' := fun a M => Matrix.smul_mulVec a M u }
  change F (∑ p, w p • contactPairStress X p.val) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

/-- The actual complete-contact equilibrium annihilates every position column. -/
theorem contactStressMatrix_mulVec_coordinate_eq_zero {d N : ℕ} (X : Configuration d N)
    (w : (contactsAt X (coherence X)) → ℝ)
    (hw : ∀ i, ∑ p, w p • contactPairGradient X p.val i = 0) (k : Fin d) :
    contactStressMatrix X w *ᵥ (fun i => X i k) = 0 := by
  rw [sum_stress_mulVec]
  simp only [contactPairStress_mulVec_coordinate,smul_neg,Finset.sum_neg_distrib]
  ext i
  let eval : Space d →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin d => ℝ) k
  have hi := congrArg eval (hw i)
  rw [map_sum,map_zero] at hi
  simp only [map_smul] at hi
  have hsum : (∑ p, w p * contactPairGradient X p.val i k) = 0 := hi
  simpa only [Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,neg_eq_zero,Pi.zero_apply] using hsum

private theorem dotProduct_sum_eq {n : Type*} [Fintype n] {ι : Type*}
    (x : n → ℝ) (s : Finset ι) (f : ι → n → ℝ) :
    x ⬝ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, x ⬝ᵥ f a := by
  classical
  simp only [dotProduct,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

private theorem secondContactTerm_eq_neg_pairStress {d N : ℕ}
    (X V : Configuration d N) (p : PackingPair N) :
    secondContactTerm X V p =
      - ∑ k : Fin d, (fun i => V i k) ⬝ᵥ (contactPairStress X p *ᵥ (fun i => V i k)) := by
  have hdot : inner ℝ (V p.val.1) (V p.val.2) = ∑ k : Fin d, V p.val.1 k*V p.val.2 k := by
    simp only [PiLp.inner_apply,Real.inner_apply]
  simp only [secondContactTerm,matrix_dot_mulVec_contactPairStress,EuclideanSpace.real_norm_sq_eq,hdot]
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The weighted second variation is the negative sum of the coordinate
quadratic forms of the scaled signed stress matrix. -/
theorem weighted_secondContactTerm_eq_neg_stress_forms {d N : ℕ}
    (X V : Configuration d N) (w : (contactsAt X (coherence X)) → ℝ) :
    ∑ p, w p * secondContactTerm X V p.val =
      - ∑ k : Fin d, (fun i => V i k) ⬝ᵥ (contactStressMatrix X w *ᵥ (fun i => V i k)) := by
  classical
  simp_rw [sum_stress_mulVec,dotProduct_sum_eq,dotProduct_smul,smul_eq_mul]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum,← mul_neg,secondContactTerm_eq_neg_pairStress]

theorem contactStressMatrix_isSymm {d N : ℕ} (X : Configuration d N)
    (w : (contactsAt X (coherence X)) → ℝ) : (contactStressMatrix X w).IsSymm := by
  change (contactStressMatrix X w).transpose = contactStressMatrix X w
  unfold contactStressMatrix
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp [contactPairStress,Matrix.transpose_vecMulVec,add_comm]

/-- A positive semidefinite stress form contributes strictly negatively on
a flex with at least one coordinate column outside its kernel. -/
theorem weighted_secondContactTerm_lt_of_nonzero_stress_action {d N : ℕ}
    (X V : Configuration d N) (w : (contactsAt X (coherence X)) → ℝ)
    (hM : (contactStressMatrix X w).PosSemidef)
    (hne : ∃ k : Fin d, contactStressMatrix X w *ᵥ (fun i => V i k) ≠ 0) :
    ∑ p, w p * secondContactTerm X V p.val < 0 := by
  let col (k : Fin d) (i : Fin N) := V i k
  let form (k : Fin d) := col k ⬝ᵥ (contactStressMatrix X w *ᵥ col k)
  have hnonneg (k : Fin d) : 0 ≤ form k := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (col k)
  obtain ⟨k,hk⟩ := hne
  have hpos : 0 < form k := lt_of_le_of_ne (hnonneg k) (fun hz =>
    hk (hM.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hz.symm)))
  have hsum : 0 < ∑ i, form i := hpos.trans_le
    (Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ k))
  rw [weighted_secondContactTerm_eq_neg_stress_forms]
  exact neg_lt_zero.mpr hsum

end LinePackings
