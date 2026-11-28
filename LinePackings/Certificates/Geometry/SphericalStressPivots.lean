module

public import LinePackings.Certificates.Geometry.SphericalStressFill
import Mathlib.Tactic.Linarith

/-! # Certifying the diagonal of a signed Schur complement

An original diagonal is positive at every supported vertex. At a modified
row, choose a linear height vanishing on two specified packing vectors.
The row equation reads `Mᵢᵢ hᵢ = ∑_{j≠i} (−Mᵢⱼ) hⱼ`. A positive height
at the pivot, nonnegative summands, and one positive summand certify the
pivot without knowing any of the numerical weights.
-/

@[expose] public section

namespace LinePackings.Certificates.Schur

open Matrix

theorem diagonal_pos_of_harmonic {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (h : Fin m → ℝ)
    (hz : M *ᵥ h = 0) (i : Fin m) (hi : 0 < h i)
    (all : ∀ j, i ≠ j → 0 ≤ -M i j * h j) (one : ∃ j, i ≠ j ∧ 0 < -M i j * h j) :
    0 < M i i := by
  classical
  have pos : 0 < ∑ j ∈ Finset.univ.erase i, -M i j * h j := by
    obtain ⟨j,hij,hj⟩ := one
    exact Finset.sum_pos' (fun j hj => all j (Finset.ne_of_mem_erase hj).symm)
      ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩, hj⟩
  have row : M i i * h i + ∑ j ∈ Finset.univ.erase i, M i j * h j = 0 := by
    rw [Finset.add_sum_erase _ (fun j => M i j * h j) (Finset.mem_univ i)]
    exact congrFun hz i
  simp only [neg_mul, Finset.sum_neg_distrib] at pos
  exact pos_of_mul_pos_left (by linarith only [row,pos] : 0 < M i i * h i) hi.le

/-- The oriented heights on the original configuration remain harmonic after
every positive pivot. -/
theorem checkPivots_sound {m N : ℕ} (hm : m ≤ 12) (f : Fin m → Fin N) (known : Marks N)
    (height : Fin N → Fin N → Fin m → ℝ)
    (zero : ∀ a b j, f j = a ∨ f j = b → height a b j = 0)
    (pos : ∀ a b j, known a b (f j) false = true → 0 < height a b j)
    (neg : ∀ a b j, known a b (f j) true = true → height a b j < 0)
    (program : List (Instruction m N)) {S : SignState} {M : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.Models M) (hs : M.IsSymm) (harm : ∀ a b, height a b ∈ LinearMap.ker M.mulVecLin)
    (checked : checkPivots f known S program = true) :
    PositivePivots M (program.map Instruction.vertex) := by
  induction program generalizing S M with
  | nil => trivial
  | cons I rest ih =>
    change (I.accepts S f known && checkPivots f known (S.next I.vertex.val) rest) = true at checked
    rw [Bool.and_eq_true] at checked
    obtain ⟨accept,tail⟩ := checked
    simp only [Instruction.accepts, Bool.and_eq_true] at accept
    obtain ⟨live, step⟩ := accept
    have diag : 0 < M I.vertex I.vertex := by
      cases hmode : I.plane with
      | none =>
        rw [hmode] at step
        exact hS.2.1 _ live step
      | some plane =>
        obtain ⟨a,b⟩ := plane
        rw [hmode] at step
        simp only [Bool.and_eq_true] at step
        obtain ⟨⟨pivotSign,all⟩,one⟩ := step
        obtain ⟨j,_,hj⟩ := List.any_eq_true.mp one
        apply diagonal_pos_of_harmonic M (height a b)
          (LinearMap.mem_ker.mp (harm a b)) _ (pos a b _ pivotSign)
        · intro j hij
          by_cases hl : S.live.testBit j.val = true
          · have H := List.all_eq_true.mp all j (List.mem_finRange j)
            have bound := hS.2.2 _ _ hij live hl
            by_cases poles : f j = a ∨ f j = b
            · rw [zero _ _ _ poles, mul_zero]
            · obtain ⟨ha,hb⟩ := not_or.mp poles
              simp only [consistent, beq_eq_false_iff_ne.mpr hij, hl, Bool.not_true,
                beq_eq_false_iff_ne.mpr ha, beq_eq_false_iff_ne.mpr hb, Bool.or_false,
                Bool.false_or, Bool.and_eq_true] at H
              change Signed (S.pos _ _) (S.neg _ _) _ at bound
              cases h₁ : S.pos I.vertex j <;> cases h₂ : S.neg I.vertex j <;>
                simp only [h₁,h₂,Signed,Bool.not_true,Bool.not_false,Bool.false_or,
                  Bool.true_or,Bool.false_eq_true,ite_true,ite_false] at bound H
              · simp only [bound,zero_mul,le_refl]
              · exact mul_nonneg_of_nonpos_of_nonpos bound.le (neg a b j H.2).le
              · exact mul_nonneg bound.le (pos a b j H.1).le
              · exact ((pos a b j H.1).not_gt (neg a b j H.2)).elim
          · have hz := hS.1 j (Bool.eq_false_iff.mpr hl) I.vertex
            rw [hs.apply j I.vertex, hz, neg_zero, zero_mul]
        · simp only [strict, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at hj
          obtain ⟨⟨hne,hjLive⟩, hv⟩ := hj
          refine ⟨j,hne,?_⟩
          have h := hS.2.2 _ _ hne live hjLive
          change Signed (S.pos _ _) (S.neg _ _) _ at h
          rcases hv with ⟨⟨h₁,h₂⟩,sg⟩ | ⟨⟨h₂,h₁⟩,sg⟩
          · rw [h₁,h₂] at h
            exact mul_pos h (pos a b j sg)
          · rw [h₁,h₂] at h
            exact mul_pos_of_neg_of_neg h (neg a b j sg)
    exact ⟨diag, ih (hS.next hm hs live diag) (pivot_isSymm hs _)
      (fun a b => ker_le_ker_pivot M _ (harm a b)) tail⟩

end LinePackings.Certificates.Schur
