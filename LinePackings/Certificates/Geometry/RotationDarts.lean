module

public import LinePackings.Certificates.Geometry.RotationDartCheck
public import LinePackings.Geometry.Peeling.SelectedRotationPacking
import LinePackings.Geometry.Contact.ContactNormalization

/-! # Geometric contacts after a checked rotation match -/

public section
namespace LinePackings
open Census

theorem SelectedPeeling.support_of_rotation {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (w : RotationWitness N) (i : Fin N) :
    (contactNeighbors (s.inRotation w) i).Nonempty ↔
      (w.permutation i).val < s.leaf.state.nextVertex-s.walk.length := by
  let X := s.leaf.indexed.val
  have hco : coherence X = coherence (s.inRotation w) := ((congruent_reindex X w.permutation).trans
    (congruent_signs _ _ (fun j => signValue_unit (w.switches j)))).coherence_eq
  have hh := contactNeighbors_iff_of_abs_gram_eq w.permutation hco
    (abs_gram_signs_reindex X w.permutation _ (fun j => signValue_unit (w.switches j)))
  rw [← s.leaf.active_iff]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,(hh _ _).mp hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨w.permutation.symm j,(hh _ _).mpr (by simpa only [Equiv.apply_symm_apply] using hj)⟩

theorem SelectedPeeling.rotation_active_iff {N cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (i : Fin N) :
    (contactNeighbors (s.inRotation w) i).Nonempty ↔ i.val < e.order :=
  (s.support_of_rotation w i).trans (hm.2.1 i)

/-- The packed signed dart predicate is exactly the contact matrix of the
competitive packing after the checked relabelling. -/
theorem SelectedPeeling.rotation_dart_iff {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hc : 0 < coherence (s.inRotation w)) (i j : Fin N) (b : Bool) :
    LinePackings.Certificates.Map.Dart t (24 * i.val + 2 * j.val + b.toNat) ↔
      i ≠ j ∧ gram (s.inRotation w) i j = if b then -coherence (s.inRotation w) else coherence (s.inRotation w) := by
  rw [ht.dart_iff]
  by_cases hij : i = j
  · subst j
    have he := hm.2.2.1 i i
    rw [s.leaf.edge_sign,contactMatrix_diagonal] at he
    cases hp : e.pattern i i <;> simp_all
  · have he := (s.rotation_facts hm).2.2.1 i j hij
    cases hp : e.pattern i j with
    | none =>
      change SignedEntry _ _ _ at he
      rw [hp] at he
      change |gram (s.inRotation w) i j| < coherence (s.inRotation w) at he
      cases b <;> simp [hij] <;> intro eqn <;> simp [eqn,abs_of_pos hc] at he
    | some a =>
      rw [hp] at he
      cases a <;> cases b <;> simp_all [SignedEntry] <;> linarith

end LinePackings
