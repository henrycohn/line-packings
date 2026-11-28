module

public import LinePackings.Geometry.Frames.OrthoplexBound
public import LinePackings.Geometry.Gram.PSDBlocks
public import LinePackings.Geometry.Frames.WeightedFrames
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

/-! Positive weighted frames in singular centered-projector blocks. -/

@[expose] public section
namespace LinePackings
open Matrix
open scoped Classical

noncomputable abbrev ProjectorSingularBlocks {d N : ℕ} (X : Configuration d N) :=
  SingularNegativeBlocks (centeredProjectorGram X)
    (centeredProjectorGram_posSemidef X).isHermitian.isSymm

/-- A singular projector block admits strictly positive weights resolving the
identity. The unit and coherence premises supply every matrix hypothesis. -/
theorem projectorBlock_weights {d N : ℕ} (hd : 0 < d) (X : Configuration d N)
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X ≤ 1 / Real.sqrt (d : ℝ))
    (C : ProjectorSingularBlocks X) :
    ∃ a : C.val → ℝ, (∀ i, 0 < a i) ∧ (∑ i, a i) = d ∧
      ∀ p q, ∑ i, a i * X i.val p * X i.val q = if p = q then 1 else 0 := by
  classical
  let : DecidableEq (Fin N) := Classical.decEq _
  let H := centeredProjectorGram X
  have hH : H.PosSemidef := centeredProjectorGram_posSemidef X
  let B := negativeBlock H hH.isHermitian.isSymm C.val
  have hBPSD : B.PosSemidef := negativeBlock_posSemidef hH C.val
  have hoff : ∀ i j, i ≠ j → B i j ≤ 0 := by
    intro i j hij
    exact centeredProjectorGram_offDiag_nonpos hd X hX hc
      (fun he => hij (Subtype.ext he))
  obtain ⟨w, hwpos, hspan⟩ := exists_positive_kernel_generator hBPSD hoff
    (negativeBlock_connected hH C.val) C.property
  have hw : B *ᵥ w = 0 := by
    change w ∈ LinearMap.ker B.mulVecLin
    rw [hspan]
    exact Submodule.subset_span (Set.mem_singleton w)
  let Q : Matrix (Fin d × Fin d) C.val ℝ :=
    (centeredProjectors X).submatrix id Subtype.val
  have hB : B = Qᴴ * Q := rfl
  have hwQ : Q *ᵥ w = 0 := by
    rw [hB] at hw
    exact (Matrix.conjTranspose_mul_self_mulVec_eq_zero Q w).mp hw
  let : Nonempty C.val := C.val.connected_toSimpleGraph.nonempty
  apply positive_weights_of_centered_relation hd (fun i : C.val => X i.val) w hwpos
  intro p q
  exact congrFun hwQ (p, q)

/-- A singular projector block contains at least d vectors. -/
theorem projectorBlock_card_ge {d N : ℕ} (hd : 0 < d) (X : Configuration d N)
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X ≤ 1 / Real.sqrt (d : ℝ))
    (C : ProjectorSingularBlocks X) : d ≤ Nat.card C.val := by
  obtain ⟨a, _, _, hframe⟩ := projectorBlock_weights hd X hX hc C
  simpa only [Nat.card_eq_fintype_card] using
    weightedFrame_card_le (fun i : C.val => X i.val) a hframe

/-- A singular projector block of size d is an orthonormal basis. -/
theorem projectorBlock_orthonormal_of_card_eq {d N : ℕ} (hd : 0 < d)
    (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1)
    (hc : coherence X ≤ 1 / Real.sqrt (d : ℝ))
    (C : ProjectorSingularBlocks X) (hcard : Nat.card C.val = d) :
    Orthonormal ℝ (fun i : C.val => X i.val) := by
  obtain ⟨a, _, _, hframe⟩ := projectorBlock_weights hd X hX hc C
  exact (weightedFrame_orthonormal_of_card_eq (fun i : C.val => X i.val) a
    (fun i => hX i.val) hframe (by simpa only [Nat.card_eq_fintype_card] using hcard)).2

/-- The rank deficit gives a lower bound on the singular-block count. -/
theorem cardinality_le_projector_rank_add_blocks {d N : ℕ} (hd : 0 < d)
    (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1)
    (hc : coherence X ≤ 1 / Real.sqrt (d : ℝ)) :
    N ≤ (centeredProjectorGram X).rank + Nat.card (ProjectorSingularBlocks X) := by
  simpa only [Fintype.card_fin] using card_le_rank_add_singularNegativeBlocks
    (centeredProjectorGram_posSemidef X)
    (fun _ _ hij => centeredProjectorGram_offDiag_nonpos hd X hX hc hij)

private theorem exists_projectorBlock_card_le {d N : ℕ} (X : Configuration d N) (k : ℕ)
    (hgap : N < Nat.card (ProjectorSingularBlocks X) * (k + 1)) :
    ∃ C : ProjectorSingularBlocks X, Nat.card C.val ≤ k := by
  by_contra hn
  have hall : ∀ C : ProjectorSingularBlocks X, k + 1 ≤ Nat.card C.val := by
    intro C
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun he => hn ⟨C, he⟩))
  have hbound := singularNegativeBlocks_card_mul_le (centeredProjectorGram X)
    (centeredProjectorGram_posSemidef X).isHermitian.isSymm (k + 1) hall
  have hbound' : Nat.card (ProjectorSingularBlocks X) * (k + 1) ≤ N := by
    simpa only [Fintype.card_fin] using hbound
  exact (Nat.not_lt.mpr hbound') hgap

/-- Seven vectors at the three-dimensional orthoplex bound contain a basis block. -/
theorem exists_basis_block_three (X : Configuration 3 7) (hX : ∀ i, ‖X i‖ = 1)
    (hc : coherence X ≤ 1 / Real.sqrt 3) :
    ∃ C : ProjectorSingularBlocks X, Nat.card C.val = 3 ∧
      Orthonormal ℝ (fun i : C.val => X i.val) := by
  have hcount := cardinality_le_projector_rank_add_blocks (by decide) X hX hc
  have hrank := centeredProjectorGram_rank_three X hX
  obtain ⟨C, hC⟩ := exists_projectorBlock_card_le X 3 (by omega)
  have heq : Nat.card C.val = 3 := Nat.le_antisymm hC
    (projectorBlock_card_ge (by decide) X hX hc C)
  exact ⟨C, heq, projectorBlock_orthonormal_of_card_eq (by decide) X hX hc C heq⟩

/-- A vector outside a projector block is unbiased to every vector in that block. -/
theorem projectorBlock_abs_inner_outside {d N : ℕ} (hd : 0 < d)
    (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1)
    (hc : coherence X ≤ 1 / Real.sqrt (d : ℝ))
    (C : ProjectorSingularBlocks X) (i : C.val) {j : Fin N} (hj : j ∉ C.val.supp) :
    |inner ℝ (X i.val) (X j)| = 1 / Real.sqrt (d : ℝ) := by
  have hz := negativeBlock_outside_zero
    (centeredProjectorGram_posSemidef X).isHermitian.isSymm
    (fun _ _ hij => centeredProjectorGram_offDiag_nonpos hd X hX hc hij)
    C.val i.property hj
  rw [centeredProjectorGram_apply hd X hX] at hz
  apply (sq_eq_sq₀ (abs_nonneg _) (one_div_nonneg.mpr (Real.sqrt_nonneg _))).mp
  rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact sub_eq_zero.mp hz

private theorem sqrt_four_eq_two : Real.sqrt (4 : ℝ) = 2 := by
  simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)

/-- Eleven vectors at the four-dimensional bound have a singular block of size
four or five. This is the exhaustive split used in their classification. -/
theorem exists_small_block_four_eleven (X : Configuration 4 11)
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X ≤ 1 / 2) :
    ∃ C : ProjectorSingularBlocks X, Nat.card C.val = 4 ∨ Nat.card C.val = 5 := by
  have hc' : coherence X ≤ 1 / Real.sqrt (4 : ℝ) := by
    simpa only [sqrt_four_eq_two] using hc
  have hcount := cardinality_le_projector_rank_add_blocks (by decide) X hX hc'
  have hrank := centeredProjectorGram_rank_four X hX
  obtain ⟨C, hC⟩ := exists_projectorBlock_card_le X 5 (by omega)
  have hlow := projectorBlock_card_ge (by decide) X hX hc' C
  exact ⟨C, by omega⟩

/-- Twelve vectors at the four-dimensional orthoplex bound contain a basis block. -/
theorem exists_basis_block_four_twelve (X : Configuration 4 12)
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X ≤ 1 / 2) :
    ∃ C : ProjectorSingularBlocks X, Nat.card C.val = 4 ∧
      Orthonormal ℝ (fun i : C.val => X i.val) := by
  have hc' : coherence X ≤ 1 / Real.sqrt (4 : ℝ) := by
    simpa only [sqrt_four_eq_two] using hc
  have hcount := cardinality_le_projector_rank_add_blocks (by decide) X hX hc'
  have hrank := centeredProjectorGram_rank_four X hX
  obtain ⟨C, hC⟩ := exists_projectorBlock_card_le X 4 (by omega)
  have heq : Nat.card C.val = 4 := Nat.le_antisymm hC
    (projectorBlock_card_ge (by decide) X hX hc' C)
  exact ⟨C, heq, projectorBlock_orthonormal_of_card_eq (by decide) X hX hc' C heq⟩

end LinePackings
