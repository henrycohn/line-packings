module

public import LinePackings.DimensionThree.Nine.FrameCertificates
public import LinePackings.Geometry.Gram.RankThreeFrameReplay
public import LinePackings.DimensionThree.Nine.AFrameEnclosures
import LinePackings.DimensionThree.Nine.CoherenceBound

/-! # A common seven-line enclosure for two remaining isolated lines -/

@[expose] public section
namespace LinePackings.NineCommonCore
open RankThreeGram EnclosedFrame RationalBounds CircleEnclosures Census

def bounds : ScaledIntervals.Bounds := (177329235327713,188408743230892)

theorem coherence_mem {r : ℝ} (hr : IsRoot9 r) (s : NinePeelingCounterexample r) :
    Contains bounds (coherence s.packing.val) := by
  have hl := nine_coherence_gt_63_div_100 _ s.packing.property.1
  have hh := (NineAFrameBounds.seed_bounds ⟨r,hr⟩).1.1
  change ((-334681159641/500000000000 : ℚ) : ℝ) ≤ -r at hh
  have he : r ≤ ((669362319282/1000000000000 : ℚ) : ℝ) := by norm_num at hh ⊢; linarith only [hh]
  have lo : (ScaledIntervals.interval bounds).1 ≤ 63/100 := by decide +kernel
  have hi : (669362319282/1000000000000 : ℚ) ≤ (ScaledIntervals.interval bounds).2 := by decide +kernel
  exact ⟨(Rat.cast_le.mpr lo).trans (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hl.le),
    s.competitive.trans (he.trans (Rat.cast_le.mpr hi))⟩

def window (i : Fin 7) (k : Fin 3) : Interval :=
  let I := NineAFrameBounds.pointInterval (Fin.castLE (by decide) i) k
  (I.1-1/10000000,I.2+1/10000000)

def Confined (P : Configuration 3 9) : Prop := ∃ Q : Configuration 3 9,
  Congruent P Q ∧ (∀ i : Fin 7, ∀ k, Mem (window i k) (Q (Fin.castLE (by decide) i) k)) ∧
  ∀ i j : Fin 9, i ≠ j → (7 ≤ i.val ∨ 7 ≤ j.val) → |inner ℝ (Q i) (Q j)| < coherence Q

def check (second : Bool) (p : FrameRelabel 9) (b : GramCertificates.Box 9) : Bool :=
  let G := p.relabelGram b
  !second && decide (0 < (seedAxis G nineSeedIndex).1 ∧ 0 < (seedRadicand G nineSeedIndex).1 ∧
    0 < (seedHeight nineSeedIndex G).1 ∧ ∀ (i : Fin 7) (k : Fin 3),
      (window i k).1 ≤ (coordinateBox nineSeedIndex G (Fin.castLE (by decide) i) k).1 ∧
      (coordinateBox nineSeedIndex G (Fin.castLE (by decide) i) k).2 ≤ (window i k).2)

def NoOuterContacts (e : CatalogueRotation 9) (p : FrameRelabel 9) : Prop :=
  ∀ i j : Fin 9, i ≠ j → (7 ≤ i.val ∨ 7 ≤ j.val) → e.pattern (p.permutation i) (p.permutation j) = none

instance decidableNoOuterContacts (e : CatalogueRotation 9) (p : FrameRelabel 9) : Decidable (NoOuterContacts e p) := by
  unfold NoOuterContacts; infer_instance

theorem confined_of_check {r : ℝ} (s : NinePeelingCounterexample r) {w : RotationWitness 9} {e : CatalogueRotation 9}
    (hm : w.Matches e s.walk.length s.leaf.state) {b : ScaledIntervals.Bounds} (hc : Contains b (coherence s.packing.val))
    {g : Grid 9} (hg : Models g (s.inRotation w)) (f : Bool) (p : FrameRelabel 9)
    (hs : NoOuterContacts e p) (ht : check f p (asBox b g) = true) : Confined s.packing.val := by
  let X := s.inRotation w
  let Y : Configuration 3 9 := fun i => signValue (p.switches i) • X (p.permutation i)
  let G := p.relabelGram (asBox b g)
  obtain ⟨hx,hco,hr,_⟩ := s.rotation_facts hm
  have hG : G.Mem Y (coherence X) := p.mem_relabelGram ⟨hco ▸ hc,hg⟩
  have hxy : Congruent X Y := (congruent_reindex _ _).trans
    (congruent_signs _ _ (fun i => signValue_unit (p.switches i)))
  have hSX : Congruent s.packing.val X := s.leaf.congruent.trans
    ((congruent_reindex _ _).trans (congruent_signs _ _ (fun i => signValue_unit (w.switches i))))
  have hsy := hSX.trans hxy
  have hy := isLinePacking_of_coherence_lt_one Y (hsy.unit_norm s.packing.property.1)
    (hsy.coherence_eq ▸ s.packing.property.coherence_lt_one)
  obtain ⟨h1,h2,h3,hbox⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
  obtain ⟨Q,hQ,hgram,_,_,_,hcoords⟩ := exists_normalized_with_gram (e := nineSeedIndex)
    (fun _ _ he => Fin.ext (congrArg (fun v : Fin 9 => v.val) he)) hy hG h1 h2 h3
  refine ⟨Q,hsy.trans hQ,fun i k => RationalBounds.weaken (hcoords _ _) (hbox i k).1 (hbox i k).2,?_⟩
  intro i j hij ho
  have hnone := hr (p.permutation i) (p.permutation j) (p.permutation.injective.ne hij)
  rw [hs i j hij ho] at hnone
  have same := congrArg (fun H : Matrix (Fin 9) (Fin 9) ℝ => H i j) hgram
  change inner ℝ (Q i) (Q j) = inner ℝ (Y i) (Y j) at same
  rw [same,← hQ.coherence_eq,← hxy.coherence_eq]
  change |inner ℝ (X (p.permutation i)) (X (p.permutation j))| < coherence X at hnone
  cases hi : p.switches i <;> cases hj : p.switches j <;>
    simpa [Y,hi,hj,signValue] using hnone

theorem confined_of_plan {r : ℝ} (s : NinePeelingCounterexample r) (hr : IsRoot9 r)
    {w : RotationWitness 9} {e : CatalogueRotation 9} (hm : w.Matches e s.walk.length s.leaf.state)
    (p : FrameProof 9) (hv : p.Valid check e bounds)
    (hout : ∀ a ∈ p.placements, NoOuterContacts e a.2) : Confined s.packing.val := by
  by_contra h
  obtain ⟨he,hjoin,hs,hcuts,hcheck⟩ := hv
  have hp := (by norm_num : (0:ℝ) < 63/100).trans (nine_coherence_gt_63_div_100 _ s.packing.property.1)
  obtain ⟨neg,hside⟩ := s.leaf.exists_rotation_face_sides hp s.stars hm hjoin
  apply p.tree.false_of_withAngles s hm (funext (fun i => funext (he i)))
    (encoded_signs_correct hside hs) hcuts _ (coherence_mem hr s) hcheck
  intro b g hc hg hf
  obtain ⟨a,ha,ht⟩ := List.any_eq_true.mp hf
  exact h (confined_of_check s hm hc hg a.1 a.2 (hout a ha) ht)

end LinePackings.NineCommonCore
