module

public import LinePackings.Geometry.Frames.EnclosedFrame
public import LinePackings.DimensionThree.Nine.PeelingSelection
import LinePackings.DimensionThree.Nine.AFrameEnclosures
import LinePackings.DimensionThree.Nine.BFrameEnclosures
import LinePackings.DimensionThree.Nine.ALocalIsolation
import LinePackings.DimensionThree.Nine.BLocalIsolation

/-! # Recognizing either nine-line packing from three enclosed Gram rows -/

@[expose] public section
namespace LinePackings.NineFrameCertificate
open RationalBounds CircleEnclosures EnclosedFrame

def tolerance (second : Bool) : ℚ := if second then 1/810 else 1/1188
def reference (second : Bool) : Fin 9 → Fin 3 → Interval :=
  if second then NineBFrameBounds.pointInterval else NineAFrameBounds.pointInterval

def difference (second : Bool) (G : GramCertificates.Box 9) (i : Fin 9) (k : Fin 3) : Interval :=
  subInterval (coordinateBox nineSeedIndex G i k) (reference second i k)

def check (p : FrameRelabel 9) (second : Bool) (b : GramCertificates.Box 9) : Bool :=
  let G := p.relabelGram b
  decide (0 < (seedAxis G nineSeedIndex).1 ∧ 0 < (seedRadicand G nineSeedIndex).1 ∧
    0 < (seedHeight nineSeedIndex G).1 ∧ ∀ (i : Fin 9) (k : Fin 3),
      -(tolerance second) ≤ (difference second G i k).1 ∧ (difference second G i k).2 ≤ tolerance second)

theorem impossible {r : ℝ} (s : NinePeelingCounterexample r) (hr : IsRoot9 r)
    {X : Configuration 3 9} (hg : Congruent s.packing.val X) {b : GramCertificates.Box 9}
    (hb : b.Mem X (coherence X)) (p : FrameRelabel 9) (second : Bool) (hc : check p second b = true) : False := by
  let R : NineRoot := ⟨r,hr⟩
  let Y : Configuration 3 9 := fun i => signValue (p.switches i) • X (p.permutation i)
  let G := p.relabelGram b
  have hG : G.Mem Y (coherence X) := p.mem_relabelGram hb
  have hxy : Congruent X Y := (congruent_reindex _ _).trans
    (congruent_signs _ _ (fun i => signValue_unit (p.switches i)))
  have hcy := hg.trans hxy
  have hy := isLinePacking_of_coherence_lt_one Y (hcy.unit_norm s.packing.property.1)
    (hcy.coherence_eq ▸ s.packing.property.coherence_lt_one)
  unfold check at hc
  obtain ⟨h1,h2,h3,hdata⟩ := of_decide_eq_true hc
  obtain ⟨Q,hQ,hz0,hz1,hz2,hbox⟩ := exists_normalized (e := nineSeedIndex)
    (fun _ _ he => Fin.ext (congrArg (fun v : Fin 9 => v.val) he)) hy hG h1 h2 h3
  have hcong := hcy.trans hQ
  have hnear (i : Fin 9) (k : Fin 3) : |Q i k-nineFrame second R i k| ≤ (tolerance second : ℝ) := by
    have href : Mem (reference second i k) (nineFrame second R i k) := by
      cases second
      · exact NineAFrameBounds.point_mem R i k
      · exact NineBFrameBounds.point_mem R i k
    have hd := mem_subInterval (hbox i k) href
    have he := hdata i k
    have hlo : -(tolerance second : ℝ) ≤ ((difference second G i k).1 : ℝ) := by
      simpa only [Rat.cast_neg] using (Rat.cast_le (K := ℝ)).mpr he.1
    exact abs_le.mpr ⟨hlo.trans hd.1,
      hd.2.trans ((Rat.cast_le (K := ℝ)).mpr he.2)⟩
  have hclass : GramMatches s.packing.val (nineGram second R.val) := by
    apply (gramMatches_nineFrame_iff second R _).mpr
    have hsame : Q = nineFrame second R := by
      cases second
      · apply NineAIsolation.framed_isolation R Q (hcong.unit_norm s.packing.property.1)
          (hcong.coherence_eq ▸ s.competitive) hz0 hz1 hz2
        simpa only [tolerance,Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hnear
      · apply NineBIsolation.framed_isolation R Q (hcong.unit_norm s.packing.property.1)
          (hcong.coherence_eq ▸ s.competitive) hz0 hz1 hz2
        simpa only [tolerance,ite_true,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hnear
    exact hsame ▸ hcong
  apply s.not_candidate
  cases second
  · exact Or.inl hclass
  · exact Or.inr hclass

end LinePackings.NineFrameCertificate
