module

public import LinePackings.Certificates.Geometry.RotationDartCount
public import LinePackings.Certificates.Geometry.RotationPackedContacts

/-! # Every actual signed contact occurs in the packed rotation

Send a geometric contact to its two endpoints and its sign. The realized
darts are contained in that image. The number of realized darts is already
the sum of the contact degrees, so the two finite sets coincide.
-/

public section
namespace LinePackings
open Census Census.PackedDisk Census.PackedDiskBridge Certificates

private theorem packed_dart_value {N t : ℕ} {X : Configuration 3 N} (H : PackedContacts X t)
    {d : ℕ} (hd : LinePackings.Certificates.Map.Dart t d) (hc : 0 < coherence X) :
    let i : Fin N := ⟨d/24,((H.ends _ hd).1.trans_le H.fits)⟩
    let j : Fin N := ⟨LinePackings.Certificates.Map.hd d,((H.ends _ hd).2.trans_le H.fits)⟩
    j ∈ contactNeighbors X i ∧
      d = 24*i.val+2*j.val+(decide (inner ℝ (X i) (X j) < 0)).toNat ∧
      contactMatrix X i j = some (decide (d % 2 = 1)) := by
  classical
  let i : Fin N := ⟨d/24,((H.ends _ hd).1.trans_le H.fits)⟩
  let j : Fin N := ⟨LinePackings.Certificates.Map.hd d,((H.ends _ hd).2.trans_le H.fits)⟩
  have he := H.edge d hd
  rw [mapGram, dot3_mapCoordinates X i j] at he
  have absEq : |inner ℝ (X i) (X j)| = coherence X := by
    rw [he,abs_mul,LinePackings.Certificates.Map.sgnR]
    split <;> simp [abs_of_pos hc]
  have hne : i ≠ j := by
    intro eqn
    rw [← eqn,real_inner_self_eq_norm_sq,H.packing.1 i,one_pow,abs_one] at absEq
    exact H.packing.coherence_lt_one.ne' absEq
  refine ⟨mem_contactNeighbors.mpr ⟨hne.symm,absEq⟩,?_,?_⟩
  · change d = 24*(d/24)+2*((d%24)/2)+(decide (inner ℝ (X i) (X j) < 0)).toNat
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · rw [he,LinePackings.Certificates.Map.sgnR,ite_eq_left h,one_mul,decide_eq_false hc.le.not_gt,Bool.toNat_false]
      omega
    · rw [he,LinePackings.Certificates.Map.sgnR,ite_eq_right (by omega),neg_one_mul,decide_eq_true (neg_neg_of_pos hc),Bool.toNat_true]
      omega
  · apply (contactMatrix_eq_some_iff X hc i j _).mpr
    refine ⟨hne,?_⟩
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;>
      simpa only [gram,Matrix.gram_apply,LinePackings.Certificates.Map.sgnR,h,ite_true,Nat.zero_ne_one,Nat.one_ne_zero,
        ite_false,decide_false,decide_true,Bool.false_eq_true,one_mul,neg_one_mul] using he

/-- A realized packed map with the full geometric dart count is exact on
all ordered pairs, including noncontacts and isolated lines. -/
theorem Certificates.PackedContacts.dart_iff_of_count {N t : ℕ} {X : Configuration 3 N}
    (H : PackedContacts X t) (hn : N ≤ 12) (hc : 0 < coherence X)
    (hcount : ((List.range 288).filter (LinePackings.Certificates.Map.dartB t)).length =
       ∑ i, (contactNeighbors X i).card) (i j : Fin N) (b : Bool) :
    LinePackings.Certificates.Map.Dart t (24*i.val+2*j.val+b.toNat) ↔ contactMatrix X i j = some b := by
  classical
  let pairs := (Finset.univ : Finset (Fin N)).sigma (contactNeighbors X)
  let encode (p : (a : Fin N) × Fin N) :=
    24*p.1.val+2*p.2.val + (decide (inner ℝ (X p.1) (X p.2) < 0)).toNat
  let darts := ((List.range 288).filter (LinePackings.Certificates.Map.dartB t)).toFinset
  have mem (d : ℕ) : d ∈ darts ↔ LinePackings.Certificates.Map.Dart t d := by
    change _ ∈ (List.filter _ (List.range 288)).toFinset ↔ _
    rw [List.mem_toFinset,List.mem_filter,List.mem_range]
    exact ⟨fun h => h.2,fun hd => ⟨(LinePackings.Certificates.Map.dart_iff.mp hd).1,hd⟩⟩
  have subset : darts ⊆ pairs.image encode := by
    intro d hd
    have hd' := (mem d).mp hd
    obtain ⟨hnbr,he,_⟩ := packed_dart_value H hd' hc
    exact Finset.mem_image.mpr ⟨⟨_,_⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hnbr⟩,he.symm⟩
  have eqset : darts = pairs.image encode := by
    apply Finset.eq_of_subset_of_card_le subset
    apply Finset.card_image_le.trans
    rw [show darts.card = _ from List.toFinset_card_of_nodup (List.nodup_range.filter _),
      hcount,Finset.card_sigma]
  have hi := i.isLt
  have hj := j.isLt
  have hb := Bool.toNat_le b
  let d := 24*i.val+2*j.val+b.toNat
  have ht : d / 24 = i.val := by dsimp [d]; omega
  have hh : LinePackings.Certificates.Map.hd d = j.val := by change ((24*i.val+2*j.val+b.toNat)%24)/2 = _; omega
  have hs : decide (d % 2 = 1) = b := by cases b <;> simp [d] <;> omega
  constructor
  · intro hd
    obtain ⟨_,_,h⟩ := packed_dart_value H hd hc
    change contactMatrix X ⟨d/24,_⟩ ⟨LinePackings.Certificates.Map.hd d,_⟩ = some (decide (d%2=1)) at h
    have hi' : (⟨d/24,(H.ends _ hd).1.trans_le H.fits⟩ : Fin N) = i := Fin.ext ht
    have hj' : (⟨LinePackings.Certificates.Map.hd d,(H.ends _ hd).2.trans_le H.fits⟩ : Fin N) = j := Fin.ext hh
    simpa only [hi',hj',hs] using h
  · intro he
    have hjm := (contactMatrix_ne_none_iff X i j).mp (by rw [he]; simp)
    have sign : decide (inner ℝ (X i) (X j) < 0) = b := by
      have hd := ((contactMatrix_eq_some_iff X hc i j b).mp he).2
      change inner ℝ (X i) (X j) = _ at hd
      cases b <;> simp_all [hc.not_gt]
    apply (mem _).mp
    rw [eqset]
    exact Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hjm⟩,by simp [encode,sign]⟩

/-- The exact packed census witness yields a congruent packing on the
catalogue labels, with both directions of the signed contact graph. -/
theorem SelectedPeeling.exists_exactPackedContacts {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hn : N ≤ 12) (hc : 0 < coherence s.packing.val)
    {l : PS} {tab : List ℕ} {idx : ℕ} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab s.walk.length l idx) :
    ∃ w : RotationWitness N, w.which = idx ∧ Congruent s.packing.val (s.inRotation w) ∧
      PackedContacts (s.inRotation w) (entry tab idx) ∧
      (∀ i : Fin N, (contactNeighbors (s.inRotation w) i).Nonempty ↔ i.val < LinePackings.Certificates.Map.nv (entry tab idx)) ∧
      ∀ (i j : Fin N) (b : Bool), LinePackings.Certificates.Map.Dart (entry tab idx) (24*i.val+2*j.val+b.toNat) ↔
        contactMatrix (s.inRotation w) i j = some b := by
  obtain ⟨w,hw,hg,H,ha⟩ := s.exists_packedContacts hn he hm
  have hdeg := (s.leaf.congruent.symm.trans hg).sum_contact_degrees s.leaf.indexed.property H.packing
  exact ⟨w,hw,hg,H,ha,H.dart_iff_of_count hn (hg.coherence_eq ▸ hc)
    ((s.card_packedDarts hn he hm).trans hdeg)⟩

end LinePackings
