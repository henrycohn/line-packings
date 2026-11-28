module

public import LinePackings.Geometry.PositiveKernel
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators

/-! The singular connected blocks of a positive semidefinite matrix. -/

@[expose] public section
namespace LinePackings
open Matrix
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- A principal matrix on one negative-entry component. -/
def negativeBlock (M : Matrix ι ι ℝ) (hM : M.IsSymm)
    (C : (negativeEntryGraph M hM).ConnectedComponent) : Matrix C C ℝ :=
  M.submatrix Subtype.val Subtype.val

/-- The components whose principal matrix is singular. -/
noncomputable abbrev SingularNegativeBlocks (M : Matrix ι ι ℝ) (hM : M.IsSymm) :=
  {C : (negativeEntryGraph M hM).ConnectedComponent // (negativeBlock M hM C).det = 0}

omit [Fintype ι] in
/-- Entries between distinct negative-entry components vanish. -/
theorem negativeBlock_outside_zero {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (C : (negativeEntryGraph M hM).ConnectedComponent)
    {i j : ι} (hi : i ∈ C.supp) (hj : j ∉ C.supp) : M i j = 0 := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  apply le_antisymm (hoff i j hij)
  apply le_of_not_gt
  intro hneg
  exact hj (C.mem_supp_of_adj_mem_supp hi ⟨hij, hneg⟩)

omit [Fintype ι] in
theorem negativeBlock_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (C : (negativeEntryGraph M hM.isHermitian.isSymm).ConnectedComponent) :
    (negativeBlock M hM.isHermitian.isSymm C).PosSemidef := hM.submatrix _

omit [Fintype ι] in
theorem negativeBlock_connected {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (C : (negativeEntryGraph M hM.isHermitian.isSymm).ConnectedComponent) :
    (negativeEntryGraph (negativeBlock M hM.isHermitian.isSymm C)
      (negativeBlock_posSemidef hM C).isHermitian.isSymm).Connected := by
  have heq : negativeEntryGraph (negativeBlock M hM.isHermitian.isSymm C)
      (negativeBlock_posSemidef hM C).isHermitian.isSymm = C.toSimpleGraph := by
    ext i j
    change (i ≠ j ∧ M i.val j.val < 0) ↔ (i.val ≠ j.val ∧ M i.val j.val < 0)
    constructor
    · rintro ⟨hne, hneg⟩
      exact ⟨fun he => hne (Subtype.ext he), hneg⟩
    · rintro ⟨hne, hneg⟩
      exact ⟨fun he => hne (congrArg Subtype.val he), hneg⟩
  rw [heq]
  exact C.connected_toSimpleGraph

/-- A global kernel vector restricts to a kernel vector of every component. -/
theorem negativeBlock_kernel_restrict {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (C : (negativeEntryGraph M hM).ConnectedComponent)
    {v : ι → ℝ} (hv : M *ᵥ v = 0) :
    (negativeBlock M hM C) *ᵥ (fun i : C => v i.val) = 0 := by
  funext i
  have hout : (∑ j : {j : ι // j ∉ C.supp}, M i.val j.val * v j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [negativeBlock_outside_zero hM hoff C i.property j.property, zero_mul]
  have hs := Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ C.supp)
    (fun j => M i.val j * v j)
  rw [hout, add_zero] at hs
  change (∑ j : C, M i.val j.val * v j.val) = 0
  exact hs.trans (congrFun hv i.val)

/-- Nullity is bounded by the number of singular components. Evaluation at one
vertex of each singular block is injective on the global kernel. -/
theorem finrank_kernel_le_singularNegativeBlocks {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hoff : ∀ i j, i ≠ j → M i j ≤ 0) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤
      Nat.card (SingularNegativeBlocks M hM.isHermitian.isSymm) := by
  let G := negativeEntryGraph M hM.isHermitian.isSymm
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let f : LinearMap.ker M.mulVecLin →ₗ[ℝ]
      (SingularNegativeBlocks M hM.isHermitian.isSymm → ℝ) :=
    LinearMap.pi fun C => (LinearMap.proj C.val.out).comp (LinearMap.ker M.mulVecLin).subtype
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    let v : ι → ℝ := (x : ι → ℝ) - y
    have hv : M *ᵥ v = 0 := by
      change M *ᵥ ((x : ι → ℝ) - y) = 0
      have hx : M *ᵥ (x : ι → ℝ) = 0 := x.property
      have hy : M *ᵥ (y : ι → ℝ) = 0 := y.property
      rw [mulVec_sub, hx, hy, sub_self]
    funext i
    let C : G.ConnectedComponent := G.connectedComponentMk i
    let B := negativeBlock M hM.isHermitian.isSymm C
    let w : C → ℝ := fun j => v j.val
    have hw : B *ᵥ w = 0 := negativeBlock_kernel_restrict hM.isHermitian.isSymm hoff C hv
    have hw0 : w = 0 := by
      by_cases hdet : B.det = 0
      · have hi : w ⟨C.out, C.out_eq⟩ = 0 := sub_eq_zero.mpr (congrFun hxy ⟨C, hdet⟩)
        exact kernel_eq_zero_of_coordinate_eq_zero (negativeBlock_posSemidef hM C)
          (fun a b hab => hoff a.val b.val (fun h => hab (Subtype.ext h)))
          (negativeBlock_connected hM C) hw hi
      · by_contra hwne
        exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hwne, hw⟩)
    exact congrFun hw0 ⟨i, rfl⟩
  simpa only [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] using
    LinearMap.finrank_le_finrank_of_injective hf

/-- The ambient cardinality is bounded by the rank plus singular-block count. -/
theorem card_le_rank_add_singularNegativeBlocks {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hoff : ∀ i j, i ≠ j → M i j ≤ 0) :
    Fintype.card ι ≤ M.rank + Nat.card (SingularNegativeBlocks M hM.isHermitian.isSymm) := by
  calc
    Fintype.card ι = M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
      simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
        M.mulVecLin.finrank_range_add_finrank_ker.symm
    _ ≤ _ := Nat.add_le_add_left (finrank_kernel_le_singularNegativeBlocks hM hoff) _

/-- Distinct components have disjoint vertex supports, also after restricting
attention to singular components. -/
theorem singularNegativeBlocks_vertices_injective (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    Function.Injective (fun p : (C : SingularNegativeBlocks M hM) × C.val => p.2.val) := by
  rintro ⟨C, i⟩ ⟨D, j⟩ h
  change i.val = j.val at h
  have hCD : C = D := Subtype.ext
    (SimpleGraph.ConnectedComponent.eq_of_common_vertex i.property (h.symm ▸ j.property))
  subst D
  have hij : i = j := Subtype.ext h
  subst j
  rfl

/-- A uniform lower bound on singular-block sizes bounds their count. -/
theorem singularNegativeBlocks_card_mul_le (M : Matrix ι ι ℝ) (hM : M.IsSymm) (k : ℕ)
    (hk : ∀ C : SingularNegativeBlocks M hM, k ≤ Nat.card C.val) :
    Nat.card (SingularNegativeBlocks M hM) * k ≤ Fintype.card ι := by
  let : Fintype (negativeEntryGraph M hM).ConnectedComponent := Fintype.ofFinite _
  have hcard := Fintype.card_le_of_injective _ (singularNegativeBlocks_vertices_injective M hM)
  rw [Fintype.card_sigma] at hcard
  have hsum : (∑ _C : SingularNegativeBlocks M hM, k) ≤
      ∑ C : SingularNegativeBlocks M hM, Fintype.card C.val := by
    apply Finset.sum_le_sum
    intro C hC
    simpa only [Nat.card_eq_fintype_card] using hk C
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.card_eq_fintype_card] using
    hsum.trans hcard

end LinePackings
