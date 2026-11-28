module

public import LinePackings.Coherence
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
# Realization from a positive definite Gram factor

The columns of A with inner product H have Gram matrix Aᵀ H A.
An orthonormal basis transfers these vectors to the specified Euclidean space.
In the frame construction, H is the inverse of the leading block.
-/

public section

namespace LinePackings

open Matrix

theorem exists_configuration_gram_of_posDef {d N : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.PosDef)
    (A : Matrix (Fin d) (Fin N) ℝ) :
    ∃ X : Configuration d N, gram X = Aᵀ * H * A := by
  let := H.toNormedAddCommGroup hH
  let : SeminormedAddCommGroup (Fin d → ℝ) :=
    (H.toNormedAddCommGroup hH).toSeminormedAddCommGroup
  let := H.toInnerProductSpace hH.posSemidef
  let : NormedSpace ℝ (Fin d → ℝ) := InnerProductSpace.toNormedSpace
  let b : OrthonormalBasis (Fin d) ℝ (Fin d → ℝ) :=
    (stdOrthonormalBasis ℝ (Fin d → ℝ)).reindex (finCongr (by simp))
  refine ⟨fun i => b.repr (fun k => A k i), ?_⟩
  ext i j
  change inner ℝ (b.repr (fun k => A k i)) (b.repr (fun k => A k j)) = _
  rw [b.repr.inner_map_map]
  change (H *ᵥ (fun k => A k j)) ⬝ᵥ (fun k => A k i) = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem exists_configuration_gram_of_inverse_block {d N : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef)
    (A : Matrix (Fin d) (Fin N) ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G = Aᵀ * B⁻¹ * A) :
    ∃ X : Configuration d N, gram X = G := by
  rw [hG]
  exact exists_configuration_gram_of_posDef B⁻¹ hB.inv A

/-- Clearing the nonzero leading determinant makes the realization identity
a polynomial identity suitable for exact coefficient checks. -/
theorem exists_configuration_gram_of_adjugate_block {d N : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef)
    (A : Matrix (Fin d) (Fin N) ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : B.det • G = Aᵀ * B.adjugate * A) :
    ∃ X : Configuration d N, gram X = G := by
  apply exists_configuration_gram_of_inverse_block B hB A G
  calc
    G = B.det⁻¹ • (B.det • G) := by
      rw [smul_smul, inv_mul_cancel₀ hB.det_pos.ne', one_smul]
    _ = B.det⁻¹ • (Aᵀ * B.adjugate * A) := congrArg (fun M => B.det⁻¹ • M) hG
    _ = Aᵀ * B⁻¹ * A := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul]

/-- Unit diagonal, bounded off-diagonal entries and one attaining pair give
the exact coherence of any realization. -/
theorem packing_and_coherence_of_gram {d N : ℕ} (X : Configuration d N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hgram : gram X = G) {c : ℝ}
    (hc : 0 ≤ c) (hc1 : c < 1) (hdiag : ∀ i, G i i = 1)
    (hbound : ∀ i j, i ≠ j → |G i j| ≤ c)
    (hattain : ∃ i j, i ≠ j ∧ |G i j| = c) :
    IsLinePacking X ∧ coherence X = c := by
  have hentry (i j) : inner ℝ (X i) (X j) = G i j := congrArg (fun M => M i j) hgram
  have hunit (i) : ‖X i‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [real_inner_self_eq_norm_sq, one_pow] using (hentry i i).trans (hdiag i)
  have hle : coherence X ≤ c := (coherence_le_iff X hc).mpr
    (fun i j hij => by rw [hentry]; exact hbound i j hij)
  have hge : c ≤ coherence X := by
    obtain ⟨i, j, hij, heq⟩ := hattain
    rw [← heq, ← hentry]
    exact abs_inner_le_coherence X hij
  exact ⟨isLinePacking_of_coherence_lt_one X hunit (hle.trans_lt hc1), le_antisymm hle hge⟩

end LinePackings
