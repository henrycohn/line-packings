module

public import LinePackings.Geometry.Contact.ContactTangents
public import LinePackings.Geometry.TangentSectorSigns

/-! # Antipodes reverse outward positive contact gaps

The actual normalized tangent changes sign. Three ambient negations reverse
the determinant; exchanging the two outgoing darts restores positivity.
-/

public section

namespace LinePackings

theorem contactTangentVector_antipode {N : ℕ} (P : LinePacking 3 N) (e : ContactDart P) :
    contactTangentVector P (contactDartAntipode P e) = -contactTangentVector P e := by
  change liftedPoint P.val (liftedAntipode e.snd)-
    coherence P.val • liftedPoint P.val (liftedAntipode e.fst) =
      -(liftedPoint P.val e.snd-coherence P.val • liftedPoint P.val e.fst)
  rw [liftedPoint_antipode,liftedPoint_antipode,smul_neg,neg_sub_neg,neg_sub]

theorem contactTangent_antipode {N : ℕ} (P : LinePacking 3 N) (e : ContactDart P) :
    contactTangent P (contactDartAntipode P e) = -contactTangent P e := by
  rw [contactTangent,contactTangentVector_antipode,NormedSpace.normalize_neg,contactTangent]

theorem neg_mem_positivePairSector_neg_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b z : E) : -z ∈ positivePairSector (-a) (-b) ↔ z ∈ positivePairSector a b := by
  constructor
  · rintro ⟨s,t,hs,ht,h⟩
    rw [smul_neg,smul_neg,← neg_add] at h
    exact ⟨s,t,hs,ht,neg_injective h⟩
  · rintro ⟨s,t,hs,ht,h⟩
    exact ⟨s,t,hs,ht,by rw [smul_neg,smul_neg,← neg_add,h]⟩

theorem positive_contact_gap_antipode {N : ℕ} (P : LinePacking 3 N)
    {e f : ContactDart P} (hf : f.fst = e.fst)
    (hpos : 0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f))
    (hempty : ∀ g : ContactDart P, g.fst = e.fst →
      contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f)) :
    0 < tripleDet (liftedPoint P.val (contactDartAntipode P f).fst)
      (contactTangent P (contactDartAntipode P f)) (contactTangent P (contactDartAntipode P e)) ∧
    ∀ g : ContactDart P, g.fst = (contactDartAntipode P f).fst →
      contactTangent P g ∉ positivePairSector
        (contactTangent P (contactDartAntipode P f)) (contactTangent P (contactDartAntipode P e)) := by
  constructor
  · change 0 < tripleDet (liftedPoint P.val (liftedAntipode f.fst)) _ _
    rw [liftedPoint_antipode,contactTangent_antipode,contactTangent_antipode,
      tripleDet_neg,tripleDet_swap_right,neg_neg,hf]
    exact hpos
  · intro g hg hmem
    have hstart : (contactDartAntipode P g).fst = e.fst := by
      change liftedAntipode g.fst = e.fst
      rw [hg]
      exact (liftedAntipode_involutive f.fst).trans hf
    apply hempty (contactDartAntipode P g) hstart
    rw [contactTangent_antipode]
    rw [contactTangent_antipode,contactTangent_antipode,positivePairSector_comm] at hmem
    exact (neg_mem_positivePairSector_neg_iff (contactTangent P e) (contactTangent P f)
      (-contactTangent P g)).mp (by simpa only [neg_neg] using hmem)

end LinePackings
