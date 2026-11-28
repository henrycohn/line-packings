module

public import LinePackings.Certificates.Geometry.RotationDarts
public import LinePackings.Certificates.Geometry.RotationLabelling
import LinePackings.Geometry.Contact.ContactNormalization

/-! # Reversing the signed relabelling of the contact matrix -/

public section
namespace LinePackings
open Census Census.PackedDisk Census.PackedDiskBridge

private theorem switch_contactSign {c : ℝ} (hc : 0 < c) (x : ℝ) (a b : Bool) :
    (contactSign c (signValue a * signValue b * x)).map (fun s => (s.xor a).xor b) = contactSign c x := by
  have hneg : -c ≠ c := by linarith only [hc]
  cases a <;> cases b <;> by_cases hp : x = c <;> by_cases hm : x = -c <;>
    simp_all [contactSign,signValue,neg_eq_iff_eq_neg]

theorem BoundedPeelingLeaf.signed_match_of_rotation_matrix {N k cap : ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P k cap) {w : RotationWitness N} {e : CatalogueRotation N}
    (hc : 0 < coherence leaf.indexed.val)
    (h : ∀ i j, contactMatrix (fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)) i j =
      e.pattern i j) :
    SignedGraphMatches leaf.state e.pattern w.permutation w.switches := by
  let X := leaf.indexed.val
  let Y : Configuration 3 N := fun i => signValue (w.switches i) • X (w.permutation i)
  have hco : coherence X = coherence Y := ((congruent_reindex X w.permutation).trans
    (congruent_signs _ _ (fun i => signValue_unit (w.switches i)))).coherence_eq
  intro i j
  rw [leaf.edge_sign,← h]
  by_cases hij : i = j
  · subst j
    rw [contactMatrix_diagonal,contactMatrix_diagonal,Option.map_none]
  · change contactMatrix X (w.permutation i) (w.permutation j) =
      (contactMatrix Y i j).map _
    rw [contactMatrix,contactMatrix,ite_eq_right (w.permutation.injective.ne hij),ite_eq_right hij,← hco]
    have hg : gram Y i j = signValue (w.switches i) * signValue (w.switches j) *
        gram X (w.permutation i) (w.permutation j) := by
      simp only [Y,gram,Matrix.gram_apply,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]
    rw [hg]
    exact (switch_contactSign hc _ _ _).symm

end LinePackings
