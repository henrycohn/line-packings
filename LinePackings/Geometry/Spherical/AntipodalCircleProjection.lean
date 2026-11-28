module

public import LinePackings.Geometry.Spherical.SphereAntipodalQuotient
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Descent of an equivariant embedded circle through the literal antipodal quotient

The downstairs domain is the standard circle of half the original period.
The formula holds on every real representative, and the full image is
exactly the projected upstairs image.
-/

public section

namespace LinePackings

theorem exists_antipodal_circle_projection {k : ℕ} (hk : 0 < k)
    {E : Type*} [NormedAddCommGroup E]
    (F : AddCircle ((2*k : ℕ) : ℝ) → UnitSphere E)
    (hF : Topology.IsClosedEmbedding F)
    (hhalf : ∀ z, F (z+((k : ℝ) : AddCircle ((2*k : ℕ) : ℝ))) = unitSphereAntipode (F z)) :
    ∃ G : AddCircle (k : ℝ) → SphereAntipodalQuotient E,
      Topology.IsClosedEmbedding G ∧
      (∀ x : ℝ, G (x : AddCircle (k : ℝ)) =
        sphereAntipodalMk (F (x : AddCircle ((2*k : ℕ) : ℝ)))) ∧
      Set.range G = sphereAntipodalMk '' Set.range F := by
  let : Fact (0 < (k : ℝ)) := ⟨by exact_mod_cast hk⟩
  let g (x : ℝ) := sphereAntipodalMk (F (x : AddCircle ((2*k : ℕ) : ℝ)))
  have hg : Function.Periodic g (k : ℝ) := by
    intro x
    dsimp only [g]
    rw [AddCircle.coe_add,hhalf,sphereAntipodalMk_antipode]
  let G : AddCircle (k : ℝ) → SphereAntipodalQuotient E := hg.lift
  have hmark (x : ℝ) : G (x : AddCircle (k : ℝ)) =
      sphereAntipodalMk (F (x : AddCircle ((2*k : ℕ) : ℝ))) := rfl
  have hGc : Continuous G := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (k : ℝ))).continuous_iff.mpr
    exact continuous_sphereAntipodalMk.comp (hF.continuous.comp (AddCircle.continuous_mk' _))
  have hper : Function.Periodic (fun x : ℝ => (x : AddCircle (k : ℝ))) ((2*k : ℕ) : ℝ) := by
    intro x
    change ((x+((2*k : ℕ) : ℝ) : ℝ) : AddCircle (k : ℝ)) = (x : AddCircle (k : ℝ))
    rw [Nat.cast_mul,Nat.cast_ofNat,two_mul,AddCircle.coe_add,AddCircle.coe_add,
      AddCircle.coe_period,add_zero,add_zero]
  let L : AddCircle ((2*k : ℕ) : ℝ) → AddCircle (k : ℝ) := hper.lift
  have hL (x : ℝ) : L (x : AddCircle ((2*k : ℕ) : ℝ)) = (x : AddCircle (k : ℝ)) := rfl
  have hGi : Function.Injective G := by
    intro a b hab
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [hmark,hmark,sphereAntipodalMk_eq_iff] at hab
    rcases hab with h | h
    · exact congrArg L (hF.injective h)
    · rw [← hhalf] at h
      have hxy := congrArg L (hF.injective h)
      rw [← AddCircle.coe_add,hL,hL,AddCircle.coe_add,AddCircle.coe_period,add_zero] at hxy
      exact hxy
  refine ⟨G,hGc.isClosedEmbedding hGi,hmark,?_⟩
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨F (x : AddCircle ((2*k : ℕ) : ℝ)),Set.mem_range_self _,(hmark x).symm⟩
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨(x : AddCircle (k : ℝ)),hmark x⟩

end LinePackings
