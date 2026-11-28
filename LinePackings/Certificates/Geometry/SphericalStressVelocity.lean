module

public import LinePackings.Certificates.Geometry.SphericalStressRestriction
import Mathlib.Algebra.Order.Star.Real

/-! # Equality of the stress form forces one linear velocity field on its support -/

public section
namespace LinePackings.Certificates.StressRestriction
open Matrix

theorem linear_velocity_of_nonnegative_variation {n m : ℕ} (X V : Configuration 3 n)
    (w : (contactsAt X (coherence X)) → ℝ) (hw : ∀ p, 0 ≤ w p)
    {f : Fin m ↪ Fin n} (hs : IsSupport X w f)
    (hps : ((contactStressMatrix X w).submatrix f f).PosSemidef)
    (hker : LinearMap.ker ((contactStressMatrix X w).submatrix f f).mulVecLin ≤
      LinearMap.range (positionColumnMap (X ∘ f)))
    (hvar : 0 ≤ ∑ p, w p * secondContactTerm X V p.val) :
    ∃ B : Space 3 →ₗ[ℝ] Space 3, ∀ i, PositiveVertex X w i → V i = B (X i) := by
  let M := (contactStressMatrix X w).submatrix f f
  let col (k : Fin 3) (i : Fin m) := V (f i) k
  let form (k : Fin 3) := col k ⬝ᵥ (M *ᵥ col k)
  have hnonneg (k : Fin 3) : 0 ≤ form k := by
    simpa only [form, M, star_trivial] using hps.dotProduct_mulVec_nonneg (col k)
  rw [second_variation_eq X w hw hs V] at hvar
  have hsum : ∑ k, form k ≤ 0 := neg_nonneg.mp hvar
  have hcolumn (k : Fin 3) : col k ∈ LinearMap.range (positionColumnMap (X ∘ f)) := by
    have hzero : form k = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ k)).trans hsum) (hnonneg k)
    apply hker
    apply LinearMap.mem_ker.mpr
    exact hps.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hzero)
  choose a ha using hcolumn
  let B := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun k => innerₗ (Space 3) (a k))
  refine ⟨B, ?_⟩
  intro v hv
  obtain ⟨i, rfl⟩ := (hs v).mpr hv
  apply WithLp.ofLp_injective 2
  funext k
  change V (f i) k = inner ℝ (a k) (X (f i))
  exact (congrFun (ha k) i).symm.trans (real_inner_comm (a k) (X (f i)))

end LinePackings.Certificates.StressRestriction
