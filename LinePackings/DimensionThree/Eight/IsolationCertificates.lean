module

public import LinePackings.DimensionThree.Eight.CatalogueRealizations
public import LinePackings.Geometry.Circles.CircleSeedEnclosures
public import LinePackings.DimensionThree.Eight.FrameEnclosures
import LinePackings.DimensionThree.Eight.LocalIsolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Checked candidate isolation from enclosed Gram entries -/

@[expose] public section

namespace LinePackings

open RationalBounds CircleEnclosures

structure EightIsolationProposal where
  permutation : Equiv.Perm (Fin 8)
  switches : Fin 8 → Bool

namespace EightIsolationProposal

def relabelGram (p : EightIsolationProposal) (G : GramCertificates.Box 8) : GramCertificates.Box 8 :=
  ⟨G.coherence,fun i j => GramCertificates.signedInterval (p.switches i ^^ p.switches j)
    (G.entry (p.permutation i) (p.permutation j))⟩

private theorem mem_relabelGram (p : EightIsolationProposal) {X : Configuration 3 8} {c : ℝ}
    {G : GramCertificates.Box 8} (hG : G.Mem X c) : (p.relabelGram G).Mem
      (fun i => signValue (p.switches i) • X (p.permutation i)) c := by
  refine ⟨hG.1,fun i j => ?_⟩
  have h := GramCertificates.mem_signedInterval (p.switches i ^^ p.switches j)
    (hG.2 (p.permutation i) (p.permutation j))
  cases hi : p.switches i <;> cases hj : p.switches j <;>
    simpa [relabelGram,hi,hj,signValue,gram,Matrix.gram_apply,real_inner_smul_left,real_inner_smul_right] using h

def seedHeight (G : GramCertificates.Box 8) : Interval := rootInterval (seedRadicand G eightSeedIndex)

def coordinateBox (G : GramCertificates.Box 8) (i : Fin 8) : VectorBox :=
  let x := G.entry 0 i
  let y := divInterval (subInterval (G.entry 1 i) (mulInterval (G.entry 0 1) x)) (seedAxis G eightSeedIndex)
  let z := divInterval (subInterval (subInterval (G.entry 2 i) (mulInterval (G.entry 0 2) x))
    (mulInterval (seedSecond G eightSeedIndex) y)) (seedHeight G)
  ![x,y,z]

def differenceBox (G : GramCertificates.Box 8) (i : Fin 8) (k : Fin 3) : Interval :=
  subInterval (coordinateBox G i k) (EightFrameBounds.pointInterval i k)

def check (p : EightIsolationProposal) (B : GramCertificates.Box 8) : Bool :=
  let G := p.relabelGram B
  decide (0 < (seedAxis G eightSeedIndex).1 ∧ 0 < (seedRadicand G eightSeedIndex).1 ∧ 0 < (seedHeight G).1 ∧
    ∀ (i : Fin 8) (k : Fin 3),
      -(1/22416:ℚ) ≤ (differenceBox G i k).1 ∧ (differenceBox G i k).2 ≤ (1/22416:ℚ))

/-- The checked Gram enclosure puts a normalized copy of the actual selected
packing in the fixed-frame isolation neighborhood. -/
theorem excludes_selected {r : ℝ} (chosen : EightCounterexample r) (hr : IsRoot8 r)
    (p : EightIsolationProposal) {X : Configuration 3 8} (hcong : Congruent chosen.packing.val X)
    {B : GramCertificates.Box 8} (hB : B.Mem X (coherence X)) (hcheck : p.check B = true) : False := by
  let Y : Configuration 3 8 := fun i => signValue (p.switches i) • X (p.permutation i)
  let G := p.relabelGram B
  have hG : G.Mem Y (coherence X) := p.mem_relabelGram hB
  have hvalid : 0 < (seedAxis G eightSeedIndex).1 ∧
      0 < (seedRadicand G eightSeedIndex).1 ∧ 0 < (seedHeight G).1 ∧ ∀ (i : Fin 8) (k : Fin 3),
        -(1/22416:ℚ) ≤ (differenceBox G i k).1 ∧ (differenceBox G i k).2 ≤ (1/22416:ℚ) :=
    of_decide_eq_true hcheck
  have hXY : Congruent X Y := (congruent_reindex _ _).trans
    (congruent_signs _ _ (fun i => signValue_unit (p.switches i)))
  have hcy := hcong.trans hXY
  have hunit := hcy.unit_norm chosen.packing.property.1
  have hY := isLinePacking_of_coherence_lt_one Y hunit (hcy.coherence_eq ▸ chosen.packing.property.coherence_lt_one)
  let a := gram Y 0 1
  let b := gram Y 0 2
  let z := gram Y 1 2
  let q := Real.sqrt (1-a^2)
  let h := (z-a*b)/q
  let rad := 1-b^2-h^2
  have hA : 0 < 1-a^2 := by
    apply sub_pos.mpr
    exact (sq_lt_one_iff_abs_lt_one a).mpr (hY.abs_inner_lt_one (by decide : (0 : Fin 8) ≠ 1))
  have hq₀ : 0 < q := Real.sqrt_pos.mpr hA
  have hq_sq : q^2 = 1-a^2 := Real.sq_sqrt hA.le
  have hseed₀ : eightSeedIndex 0 = 0 := rfl
  have hseed₁ : eightSeedIndex 1 = 1 := rfl
  have hseed₂ : eightSeedIndex 2 = 2 := rfl
  have hq : Mem (seedAxis G eightSeedIndex) q := by
    apply mem_rootInterval _ hA.le
    simpa only [parentDenominator,scalar,Rat.cast_one,hseed₀,hseed₁,a] using
      mem_subInterval (exact_mem 1) (mem_squareInterval (hG.2 0 1))
  have hh : Mem (seedSecond G eightSeedIndex) h :=
    mem_divInterval (mem_subInterval (hG.2 1 2) (mem_mulInterval (hG.2 0 1) (hG.2 0 2))) hq hvalid.1
  have hrad : Mem (seedRadicand G eightSeedIndex) rad := by
    simpa only [seedRadicand,scalar,Rat.cast_one,hseed₀,hseed₂,rad,b] using
      mem_subInterval (mem_subInterval (exact_mem 1) (mem_squareInterval (hG.2 0 2))) (mem_squareInterval hh)
  have hrad₀ : 0 < rad := (Rat.cast_pos.mpr hvalid.2.1).trans_le hrad.1
  have hpoly : q^2*rad = 1+2*a*b*z-a^2-b^2-z^2 := by
    calc
      _ = q^2*(1-b^2)-(z-a*b)^2 := by dsimp only [rad,h]; field_simp [hq₀.ne']
      _ = _ := by rw [hq_sq]; ring
  let S : SeededConfiguration eightSeedIndex :=
    ⟨Y,fun i => hunit (eightSeedIndex i),hA,hpoly ▸ mul_pos (sq_pos_of_pos hq₀) hrad₀⟩
  let Q := seedNormalize S
  let t := Real.sqrt rad
  have ht : Mem (seedHeight G) t := mem_rootInterval hrad hrad₀.le
  have hmem (i : Fin 8) (k : Fin 3) : Mem (coordinateBox G i k) (Q i k) := by
    let d := (gram Y 1 i-a*gram Y 0 i)/q
    have hd : Mem (divInterval (subInterval (G.entry 1 i) (mulInterval (G.entry 0 1) (G.entry 0 i)))
        (seedAxis G eightSeedIndex)) d :=
      mem_divInterval (mem_subInterval (hG.2 1 i) (mem_mulInterval (hG.2 0 1) (hG.2 0 i))) hq hvalid.1
    have hthird := mem_divInterval
      (mem_subInterval (mem_subInterval (hG.2 2 i) (mem_mulInterval (hG.2 0 2) (hG.2 0 i))) (mem_mulInterval hh hd))
      ht hvalid.2.2.1
    have hQ : Q i = vector3 (gram Y 0 i) d ((gram Y 2 i-b*gram Y 0 i-h*d)/t) :=
      (seedParameters S).coordinates_eq_formula _
    rw [hQ]
    fin_cases k
    · exact hG.2 0 i
    · exact hd
    · exact hthird
  let R : EightRoot := ⟨r,hr⟩
  have hclose (i : Fin 8) (k : Fin 3) : |Q i k-eightFrame R i k| ≤ (1/22416:ℝ) := by
    have hdiff : Mem (differenceBox G i k) (Q i k-eightFrame R i k) :=
      mem_subInterval (hmem i k) (EightFrameBounds.point_mem R i k)
    obtain ⟨hlo,hhi⟩ := hvalid.2.2.2 i k
    apply abs_le.mpr
    have ha : -(1/22416:ℝ) ≤ ((differenceBox G i k).1 : ℝ) := by
      simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hlo
    have hb : ((differenceBox G i k).2 : ℝ) ≤ (1/22416:ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hhi
    exact ⟨ha.trans hdiff.1,hdiff.2.trans hb⟩
  have hQ := hcy.trans (congruent_seedNormalize S)
  obtain ⟨hz₀,hz₁,hz₂⟩ := seedNormalize_gauge S
  have heq := eight_framed_isolation R Q (hQ.unit_norm chosen.packing.property.1)
    (hQ.coherence_eq ▸ chosen.competitive) hz₀ hz₁ hz₂ hclose
  exact chosen.not_candidate ((gramMatches_eightFrame_iff R _).mpr (heq ▸ hQ))

end EightIsolationProposal
end LinePackings
