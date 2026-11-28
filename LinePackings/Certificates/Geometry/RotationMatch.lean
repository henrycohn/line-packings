module

public import LinePackings.Certificates.Geometry.RotationDecode
public import LinePackings.Certificates.Geometry.RotationExactContacts
public import LinePackings.Certificates.Geometry.RotationFaceCoverage
public import LinePackings.Certificates.Geometry.RotationFaceTransport
public import LinePackings.Certificates.Geometry.RotationSignedMatch

/-! # The geometric disk matches the signed, oriented catalogue rotation

The per-row comparison is independent of the census history. Every
successful leaf uses its own signed labelling for the contact matrix and
for both lifts of every face, including configurations with isolated lines.
-/

public section
namespace LinePackings
open Census Census.PackedDisk Census.PackedDiskBridge Certificates LinePackings.Certificates.Map

theorem SelectedPeeling.exists_packedRotationMatch_of_fields {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hn : N ≤ 12) (hc : 0 < coherence s.packing.val)
    {l : PS} {tab : List ℕ} {idx : ℕ} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab s.walk.length l idx) {e : CatalogueRotation N}
    (hd : PackedDartsAgree N (entry tab idx) e) (hf : FaceOrbits (entry tab idx) e.dartFaces)
    (hu : ((e.faces.map (List.map Fin.val)).map startAtLeast).Nodup)
    (hmass : (e.faces.map List.length).sum =
      2 * ((List.range 288).filter (dartB (entry tab idx))).length) :
    ∃ w : RotationWitness N, w.which = idx ∧ w.Matches e s.walk.length s.leaf.state := by
  obtain ⟨L⟩ := s.packedLabelling he hm
  let w := L.witness idx
  let t := entry tab idx
  obtain ⟨hcon,H,ha⟩ := s.packedContacts_of_labelling hn idx he L
  have deg := (s.leaf.congruent.symm.trans hcon).sum_contact_degrees s.leaf.indexed.property H.packing
  have hdart := H.dart_iff_of_count hn (hcon.coherence_eq ▸ hc) ((s.card_packedDarts hn he hm).trans deg)
  have horder : s.leaf.state.nextVertex - s.walk.length = e.order := by
    rw [← he.fresh,← L.order,hd.order]
  refine ⟨w,rfl,horder,fun i => ?_,?_,?_⟩
  · rw [← s.support_of_rotation w i,ha,hd.order]
  · apply s.leaf.signed_match_of_rotation_matrix (s.leaf.congruent.coherence_eq ▸ hc)
    intro i j
    apply Option.ext
    intro b
    change contactMatrix (s.inRotation w) i j = some b ↔ e.pattern i j = some b
    exact (hdart i j b).symm.trans (hd.dart_iff i j b)
  · apply s.packed_face_perm he L e _ hu (hmass.trans (congrArg (2*·) (s.card_packedDarts_eq_face_sum hn he hm)))
    intro g hg
    let gg := faceDarts (fun i : Fin g.length => (g.get i).val)
    have hgc : Face t gg := hf.faces _ (List.mem_map.mpr ⟨g,hg,rfl⟩)
    have hrev : ∀ d, Dart t d → Dart t (rev d) := fun _ ha => hd.rev_closed ha
    have cov := s.packed_face_coverage hn he L (fun _ hi => hf.nxt_closed hrev hi) hrev
      (fun ⦃_ _ _⦄ hi hj => hf.step hi hj) hgc
    have eqw : gg.map tailLabel = g.map Fin.val := by
      rw [faceDarts_tailLabels (fun i => (g.get i).isLt.trans_le (by omega))]
      exact List.ofFn_getElem_eq_map g Fin.val
    rwa [eqw] at cov

theorem SelectedPeeling.exists_packedRotationMatch {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hn : N ≤ 12) (hc : 0 < coherence s.packing.val)
    {l : PS} {tab : List ℕ} {idx : ℕ} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab s.walk.length l idx) {e : CatalogueRotation N}
    (hcheck : checkRotation N (entry tab idx) e = true) :
    ∃ w : RotationWitness N, w.which = idx ∧ w.Matches e s.walk.length s.leaf.state :=
  s.exists_packedRotationMatch_of_fields hn hc he hm
    (checkRotation_sound hcheck).1 (checkRotation_sound hcheck).2
    (checkRotation_faces hcheck).1 (checkRotation_faces hcheck).2

end LinePackings
