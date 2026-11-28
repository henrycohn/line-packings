module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Positive stress blocks and the kernel of the full form -/

public section

namespace LinePackings

open scoped Matrix

/-- A positive block on a complementary subspace gives the whole stress
matrix positive semidefiniteness and leaves precisely its known kernel.
The dimension bound suffices once positivity proves disjointness. -/
theorem stress_posSemidef_and_ker_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (hM : M.IsSymm) (U W : Submodule ℝ (ι → ℝ))
    (hU : U ≤ LinearMap.ker M.mulVecLin)
    (hW : ∀ w ∈ W, w ≠ 0 → 0 < w ⬝ᵥ (M *ᵥ w))
    (hdim : Module.finrank ℝ (ι → ℝ) ≤ Module.finrank ℝ U + Module.finrank ℝ W) :
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = U := by
  have hzero {u : ι → ℝ} (hu : u ∈ U) : M *ᵥ u = 0 :=
    LinearMap.mem_ker.mp (hU hu)
  have hdis : Disjoint U W := by
    rw [disjoint_iff_inf_le]
    intro w hw
    apply (Submodule.mem_bot ℝ).mpr
    by_contra hne
    have h := hW w hw.2 hne
    rw [hzero hw.1,dotProduct_zero] at h
    exact (lt_irrefl 0) h
  have hsup := Submodule.eq_top_of_disjoint U W hdim hdis
  have hdecomp (v : ι → ℝ) : ∃ u ∈ U, ∃ w ∈ W, u+w = v := by
    apply Submodule.mem_sup.mp
    rw [hsup]
    exact Submodule.mem_top
  have hquad {u : ι → ℝ} (hu : u ∈ U) (w : ι → ℝ) :
      (u+w) ⬝ᵥ (M *ᵥ (u+w)) = w ⬝ᵥ (M *ᵥ w) := by
    have hcross : u ⬝ᵥ (M *ᵥ w) = 0 := by
      rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hM.eq,hzero hu,zero_dotProduct]
    rw [Matrix.mulVec_add,hzero hu,zero_add,add_dotProduct,hcross,zero_add]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hM) ?_,
    le_antisymm ?_ hU⟩
  · intro v
    obtain ⟨u,hu,w,hw,rfl⟩ := hdecomp v
    rw [star_trivial,hquad hu]
    by_cases h : w = 0
    · simp only [h,Matrix.mulVec_zero,dotProduct_zero,le_refl]
    · exact (hW w hw h).le
  · intro v hv
    obtain ⟨u,hu,w,hw,rfl⟩ := hdecomp v
    have h := hquad hu w
    rw [show M *ᵥ (u+w) = 0 from LinearMap.mem_ker.mp hv,dotProduct_zero] at h
    have hw0 : w = 0 := by
      by_contra hwne
      exact (ne_of_gt (hW w hw hwne)) h.symm
    simpa only [hw0,add_zero] using hu

/-- A positive definite principal submatrix gives the needed complement
when its size and the known kernel account for the whole carrier. -/
theorem stress_posSemidef_and_ker_eq_of_posDef_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) (U : Submodule ℝ (ι → ℝ))
    (hU : U ≤ LinearMap.ker M.mulVecLin) (e : κ ↪ ι) (hblock : (M.submatrix e e).PosDef)
    (hdim : Fintype.card ι ≤ Module.finrank ℝ U + Fintype.card κ) :
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = U := by
  classical
  let F : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) := ∑ k,
    (LinearMap.single ℝ (fun _ : ι => ℝ) (e k)).comp (LinearMap.proj k)
  have hF (x : κ → ℝ) : F x = ∑ k, Pi.single (e k) (x k) := by
    simp only [F,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.single_apply,LinearMap.proj_apply]
  have heval (x : κ → ℝ) (k : κ) : F x (e k) = x k := by
    rw [hF,Finset.sum_apply,Finset.sum_eq_single k]
    · exact Pi.single_eq_same _ _
    · intro j _ hj
      exact Pi.single_eq_of_ne (e.injective.ne hj.symm) _
    · exact fun hk => False.elim (hk (Finset.mem_univ _))
  have hinj : Function.Injective F := fun x y h => funext (fun k => by
    rw [← heval x k,← heval y k,h])
  have hdot (x : κ → ℝ) (y : ι → ℝ) : F x ⬝ᵥ y = ∑ k, x k * y (e k) := by
    rw [hF,sum_dotProduct]
    simp only [single_dotProduct]
  have hrow (x : κ → ℝ) (k : κ) : (M *ᵥ F x) (e k) = ((M.submatrix e e) *ᵥ x) k := by
    change M (e k) ⬝ᵥ F x = _
    rw [dotProduct_comm,hdot]
    exact Finset.sum_congr rfl (fun j _ => mul_comm (x j) (M (e k) (e j)))
  apply stress_posSemidef_and_ker_eq M hM U (LinearMap.range F) hU
  · rintro y ⟨x,rfl⟩ hy
    have hx : x ≠ 0 := fun hz => hy (hz.symm ▸ map_zero F)
    rw [hdot]
    simp_rw [hrow]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hblock).2 hx
    simpa only [star_trivial,dotProduct] using hpos
  · simpa only [Module.finrank_pi,LinearMap.finrank_range_of_inj hinj] using hdim

end LinePackings
