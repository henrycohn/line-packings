module

public import LinePackings.Geometry.Contact.ContactFacetCentroids
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An explicit exterior pole beyond exactly one actual facet

Start at the equal-weight centroid of all its original generators. The
maximum support value over every other facet is strictly below one.
The prescribed outward scaling stays strictly inside all other halfspaces,
including those whose support value at the centroid is negative.
-/

public section

namespace LinePackings

open scoped Pointwise

theorem exists_contactCoreFacet_centroid_pole {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (a : {F : Set (Space 3) // F ∈ contactCoreFacets P} → Space 3 →L[ℝ] ℝ)
    (ha : ∀ F, (∀ x ∈ contactCoreHull P, a F x ≤ 1) ∧
      F.val = {x ∈ contactCoreHull P | a F x = 1})
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) :
    let s := ((contactCorePoints_finite P).subset
      (Set.inter_subset_left (t := F₀.val))).toFinset
    let u := s.centroid ℝ id
    u ∈ F₀.val ∧ a F₀ u = 1 ∧ (∀ F, F ≠ F₀ → a F u < 1) ∧
      ∃ M : ℝ, (∀ F, F ≠ F₀ → a F u ≤ M) ∧
        (∃ F, F ≠ F₀ ∧ a F u = M) ∧ M < 1 ∧
        let v := (1+(1-M)/2) • u
        1 < a F₀ v ∧ ∀ F, F ≠ F₀ → a F v < 1 := by
  classical
  let I := {F : Set (Space 3) // F ∈ contactCoreFacets P}
  let : Fintype I := (contactCoreFacets_finite P).fintype
  let s := ((contactCorePoints_finite P).subset
    (Set.inter_subset_left (t := F₀.val))).toFinset
  let u := s.centroid ℝ id
  obtain ⟨hu,hheight,hstrict⟩ := contactCoreFacet_centroid_supports P hc hstar a ha F₀
  change u ∈ F₀.val at hu
  change a F₀ u = 1 at hheight
  change ∀ F, F ≠ F₀ → a F u < 1 at hstrict
  refine ⟨hu,hheight,hstrict,?_⟩
  let t : Finset I := Finset.univ.erase F₀
  let Fopp : I := ⟨-F₀.val,contactCoreFacet_neg P F₀.property⟩
  have hopp : Fopp ≠ F₀ := by
    intro heq
    exact contactCoreFacet_ne_neg P hc hstar F₀.property (congrArg Subtype.val heq).symm
  have ht : t.Nonempty := ⟨Fopp,Finset.mem_erase.mpr ⟨hopp,Finset.mem_univ _⟩⟩
  let M := t.sup' ht (fun F => a F u)
  have hM (F : I) (hne : F ≠ F₀) : a F u ≤ M :=
    Finset.le_sup' (f := fun F => a F u) (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩)
  obtain ⟨F,hFt,hFM⟩ := Finset.exists_mem_eq_sup' ht (fun F => a F u)
  have hMlt : M < 1 := (Finset.sup'_lt_iff (f := fun F => a F u) ht).mpr
    (fun F hF => hstrict F (Finset.mem_erase.mp hF).1)
  refine ⟨M,hM,⟨F,(Finset.mem_erase.mp hFt).1,hFM.symm⟩,hMlt,?_⟩
  have heps : 0 < (1-M)/2 := by linarith only [hMlt]
  constructor
  · rw [map_smul,smul_eq_mul,hheight,mul_one]
    exact lt_add_of_pos_right 1 heps
  · intro G hG
    rw [map_smul,smul_eq_mul]
    calc
      (1+(1-M)/2) * a G u = a G u + ((1-M)/2)*a G u := by ring
      _ ≤ M+(1-M)/2 := add_le_add (hM G hG)
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hstrict G hG).le heps.le)
      _ < 1 := by linarith only [hMlt]

end LinePackings
