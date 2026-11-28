module

public import LinePackings.Geometry.Contact.ContactFacetDeterminantSigns
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The positive determinant convention agrees with the outward normal

One Riesz vector represents the actual normalized supporting functional.
The hull is on its inner side. On every distinct generator triple, its
oriented area is the ambient triple determinant times the positive squared
norm of this same normal vector.
-/

public section

namespace LinePackings

theorem exists_contactCoreFacet_outward_normal {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ n : Space 3, n ≠ 0 ∧ (∀ x ∈ contactCoreHull P, inner ℝ n x ≤ 1) ∧
      F = {x ∈ contactCoreHull P | inner ℝ n x = 1} ∧
      ∀ p q r : Space 3, p ∈ contactCorePoints P ∩ F → q ∈ contactCorePoints P ∩ F →
        r ∈ contactCorePoints P ∩ F → p ≠ q → p ≠ r → q ≠ r →
        tripleDet n (q-p) (r-p) = ‖n‖^2 * tripleDet p q r ∧
          (0 < tripleDet p q r ↔ 0 < tripleDet n (q-p) (r-p)) := by
  obtain ⟨f,hf,hbound,hface⟩ := contactCoreFacet_support P hc hstar hF
  let n := (InnerProductSpace.toDual ℝ (Space 3)).symm f
  have hrep (x : Space 3) : inner ℝ n x = f x := InnerProductSpace.toDual_symm_apply
  have hn : n ≠ 0 := by
    intro hz
    apply hf
    ext x
    have hx := hrep x
    rw [hz,inner_zero_left] at hx
    exact hx.symm
  have hnpos : 0 < ‖n‖^2 := pow_pos (norm_pos_iff.mpr hn) 2
  refine ⟨n,hn,?_,?_,?_⟩
  · intro x hx
    rw [hrep]
    exact hbound x hx
  · simpa only [hrep] using hface
  · intro p q r hp hq hr hpq hpr hqr
    have hheight (x : Space 3) (hx : x ∈ F) : f x = 1 := by rw [hface] at hx; exact hx.2
    have hspan := span_unit_triple_of_common_height
      (norm_eq_one_of_mem_contactCorePoints P hp.1) (norm_eq_one_of_mem_contactCorePoints P hq.1)
      (norm_eq_one_of_mem_contactCorePoints P hr.1) hpq hpr hqr f
      (hheight p hp.2) (hheight q hq.2) (hheight r hr.2)
    have hcal := tripleDet_normal_differences hspan f.toLinearMap
      (hheight p hp.2) (hheight q hq.2) (hheight r hr.2) n
    change tripleDet n (q-p) (r-p) = f n * tripleDet p q r at hcal
    rw [← hrep n,real_inner_self_eq_norm_sq] at hcal
    refine ⟨hcal,?_⟩
    rw [hcal,mul_pos_iff_of_pos_left hnpos]

end LinePackings
