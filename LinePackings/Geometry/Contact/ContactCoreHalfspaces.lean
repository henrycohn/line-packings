module

public import LinePackings.Geometry.Spherical.AntipodalFacets
public import LinePackings.Geometry.Contact.ContactCoreRadial

/-! # Exact halfspace reconstruction of the actual contact-core hull

The reverse inclusion follows from the full radial boundary cover: a point
outside the hull lies strictly beyond a boundary point in an actual facet.
Normalized supports are retained jointly, including their antipodal signs.
-/

public section

namespace LinePackings

open scoped Pointwise

variable {N : ℕ}

theorem contactCoreHull_eq_support_halfspaces (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (a : {F : Set (Space 3) // F ∈ contactCoreFacets P} → Space 3 →L[ℝ] ℝ)
    (ha : ∀ F, (∀ x ∈ contactCoreHull P, a F x ≤ 1) ∧
      F.val = {x ∈ contactCoreHull P | a F x = 1}) :
    contactCoreHull P = {x | ∀ F, a F x ≤ 1} := by
  ext x
  constructor
  · intro hx F
    exact (ha F).1 x hx
  · intro hx
    by_contra hxK
    have hg : 1 < gauge (contactCoreHull P) x := by
      apply lt_of_not_ge
      intro hle
      have hcl := (gauge_le_one_iff_mem_closure (convex_contactCoreHull P)
        (contactCoreHull_mem_nhds_zero P hc hstar)).mp hle
      exact hxK ((isCompact_contactCoreHull P).isClosed.closure_subset hcl)
    have hg0 : 0 < gauge (contactCoreHull P) x := lt_trans zero_lt_one hg
    have hfront : (gauge (contactCoreHull P) x)⁻¹ • x ∈ frontier (contactCoreHull P) := by
      apply (contactCoreHull_gauge_eq_one P hc hstar).mp
      rw [gauge_smul_of_nonneg (inv_pos.mpr hg0).le,smul_eq_mul,
        inv_mul_cancel₀ (ne_of_gt hg0)]
    obtain ⟨F,hF,hyF⟩ := exists_contactCoreFacet_mem P hc hstar hfront
    let I : {F : Set (Space 3) // F ∈ contactCoreFacets P} := ⟨F,hF⟩
    have hy : (gauge (contactCoreHull P) x)⁻¹ * a I x = 1 := by
      have hf := (ha I).2
      change F = _ at hf
      rw [hf] at hyF
      simpa only [map_smul,smul_eq_mul] using hyF.2
    have heq : a I x = gauge (contactCoreHull P) x := by
      calc
        a I x = gauge (contactCoreHull P) x *
            ((gauge (contactCoreHull P) x)⁻¹ * a I x) := by
          rw [← mul_assoc,mul_inv_cancel₀ (ne_of_gt hg0),one_mul]
        _ = gauge (contactCoreHull P) x := by rw [hy,mul_one]
    have hle := hx I
    rw [heq] at hle
    exact (not_lt_of_ge hle) hg

theorem exists_contactCoreFacet_halfspaces (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    ∃ a : {F : Set (Space 3) // F ∈ contactCoreFacets P} → Space 3 →L[ℝ] ℝ,
      (∀ F, a F ≠ 0 ∧ (∀ x ∈ contactCoreHull P, a F x ≤ 1) ∧
        F.val = {x ∈ contactCoreHull P | a F x = 1}) ∧
      contactCoreHull P = {x | ∀ F, a F x ≤ 1} ∧
      ∀ F, a ⟨-F.val,contactCoreFacet_neg P F.property⟩ = -a F := by
  classical
  choose a ha using fun F : {F : Set (Space 3) // F ∈ contactCoreFacets P} =>
    contactCoreFacet_support P hc hstar F.property
  refine ⟨a,ha,contactCoreHull_eq_support_halfspaces P hc hstar a (fun F => (ha F).2),?_⟩
  intro F
  have hneg := contactCoreFacet_neg_support P (a F) (ha F).2.1 (ha F).2.2
  exact (existsUnique_contactCoreFacet_support P hc hstar
    (contactCoreFacet_neg P F.property)).unique (ha _) ⟨neg_ne_zero.mpr (ha F).1,hneg⟩

end LinePackings
