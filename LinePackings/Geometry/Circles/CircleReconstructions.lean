module

public import LinePackings.Geometry.Circles.CircleSeedEnclosures
import LinePackings.Geometry.SignedQuadrilateralIdentities
import LinePackings.Optimality.LinePackingBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Checked reconstruction instructions for circle case resolutions -/

@[expose] public section

namespace LinePackings.CircleEnclosures

open RationalBounds

variable {N : ℕ}

def continueWith (next : PackingBox N → Bool) (result : Update N) : Bool :=
  match result with
  | .invalid => false
  | .excluded => true
  | .enclosed B => next B

theorem false_of_continueWith {next : PackingBox N → Bool} {result : Update N}
    {X : Configuration 3 N} {c : ℝ} (h : result.Sound X c)
    (hnext : ∀ B, B.Mem X c → next B = true → False)
    (hcheck : continueWith next result = true) : False := by
  cases result with
  | invalid => exact Bool.false_ne_true hcheck
  | excluded => exact h
  | enclosed B => exact hnext B h hcheck

def signedBox (s : Bool) (V : VectorBox) : VectorBox := fun i => GramCertificates.signedInterval s (V i)

private theorem mem_signedBox {V : VectorBox} {v : Space 3} (h : V.Mem v) (s : Bool) :
    (signedBox s V).Mem (signValue s • v) := fun i => GramCertificates.mem_signedInterval s (h i)

private theorem SignedFourCycle.lift_eq {q : SignedFourCycle N} {X : Configuration 3 N} (i : Fin 4) :
    q.lifts X i = signValue (q.sheet i) • X (q.label i) := by
  cases h : q.sheet i <;> simp [SignedFourCycle.lifts,liftedPoint,signValue,h]

private theorem mem_signedBox_of_lift {V : VectorBox} {q : SignedFourCycle N}
    {X : Configuration 3 N} {i : Fin 4} (h : V.Mem (q.lifts X i)) :
    (signedBox (q.sheet i) V).Mem (X (q.label i)) := by
  have hs := mem_signedBox h (q.sheet i)
  rw [SignedFourCycle.lift_eq i] at hs
  cases hi : q.sheet i <;> simpa [hi,signValue] using hs

def reflectBox (G : GramCertificates.Box N) (q : SignedFourCycle N) (V₀ V₂ V₃ : VectorBox) : VectorBox :=
  let factor := divInterval (mulInterval (scalar 2) G.coherence) (GramCertificates.reflectionDenominator G q)
  let lifts := addBox (signedBox (q.sheet 0) V₀) (signedBox (q.sheet 2) V₂)
  let other := scaleBox (scalar (-1)) (signedBox (q.sheet 3) V₃)
  signedBox (q.sheet 1) (addBox (scaleBox factor lifts) other)

private theorem mem_reflectBox {q : SignedFourCycle N} {X : Configuration 3 N} {c : ℝ}
    {pattern : Fin N → Fin N → Option Bool} (hX : IsLinePacking X)
    (hreal : RealizesSignedGraph X c pattern) (hq : q.Matches pattern false)
    {G : GramCertificates.Box N} (hG : G.Mem X c) {V₀ V₂ V₃ : VectorBox}
    (h₀ : V₀.Mem (X (q.label 0))) (h₂ : V₂.Mem (X (q.label 2))) (h₃ : V₃.Mem (X (q.label 3)))
    (hden : 0 < (GramCertificates.reflectionDenominator G q).1) :
    (reflectBox G q V₀ V₂ V₃).Mem (X (q.label 1)) := by
  let D := 1+inner ℝ (q.lifts X 0) (q.lifts X 2)
  have hd : Mem (GramCertificates.reflectionDenominator G q) D := by
    simpa only [GramCertificates.reflectionDenominator,GramCertificates.point,D,Rat.cast_one] using
      mem_addInterval (exact_mem 1) (GramCertificates.mem_liftedEntry hG q 0 2)
  have hd0 : D ≠ 0 := ((Rat.cast_pos.mpr hden).trans_le hd.1).ne'
  have hfactor := mem_divInterval (mem_mulInterval (exact_mem 2) hG.1) hd hden
  have hi := hq.lifts_injective hX
  have h := equilateral_quadrilateral_reflection (q.lifts X) (q.lifts_unit hX.1)
    (hq.step hreal 0) (hq.step hreal 1) (hq.step hreal 2) (hq.step hreal 3)
    (hi.ne (by decide)) (hi.ne (by decide))
  change D • (q.lifts X 1+q.lifts X 3) = (2*c) • (q.lifts X 0+q.lifts X 2) at h
  have hrefl : q.lifts X 1 = ((2:ℝ)*c/D) • (q.lifts X 0+q.lifts X 2)+(-1:ℝ) • q.lifts X 3 := by
    have ht := congrArg (fun v : Space 3 => D⁻¹ • v) h
    simp only [smul_smul,inv_mul_cancel₀ hd0,one_smul,← div_eq_inv_mul] at ht
    rw [← ht,neg_one_smul,add_neg_cancel_right]
  have hzero : (signedBox (q.sheet 0) V₀).Mem (q.lifts X 0) := by
    rw [SignedFourCycle.lift_eq 0]
    exact mem_signedBox h₀ _
  have htwo : (signedBox (q.sheet 2) V₂).Mem (q.lifts X 2) := by
    rw [SignedFourCycle.lift_eq 2]
    exact mem_signedBox h₂ _
  have hthree : (signedBox (q.sheet 3) V₃).Mem (q.lifts X 3) := by
    rw [SignedFourCycle.lift_eq 3]
    exact mem_signedBox h₃ _
  have hneg : Mem (scalar (-1)) (-1 : ℝ) := by
    simpa only [scalar,Rat.cast_neg,Rat.cast_one] using exact_mem (-1:ℚ)
  apply mem_signedBox_of_lift (i := 1)
  rw [hrefl]
  have hcoeff : Mem (divInterval (mulInterval (scalar 2) G.coherence)
      (GramCertificates.reflectionDenominator G q)) (2*c/D) := by
    simpa only [scalar,Rat.cast_ofNat] using hfactor
  exact mem_addBox (mem_scaleBox hcoeff (mem_addBox hzero htwo)) (mem_scaleBox hneg hthree)

inductive Reconstruction (N : ℕ) where
  | intersection (target left right : Fin N)
  | reflection (cycle : SignedFourCycle N)

def Reconstruction.check (step : Reconstruction N) (pattern : Fin N → Fin N → Option Bool)
    (B : PackingBox N) (next : PackingBox N → Bool) : Bool :=
  match step with
  | .intersection i j k =>
    match B.vectors j,B.vectors k with
    | some V,some W =>
      let P := B.gram.entry i j
      let Q := B.gram.entry i k
      let G := B.gram.entry j k
      if j ≠ k ∧ 0 < (parentDenominator G).1 then
        if (intersectionRadicand P Q G).2 < 0 then true else
          continueWith next (B.insert pattern i (intersectionBox V W P Q G false)) &&
          continueWith next (B.insert pattern i (intersectionBox V W P Q G true))
      else false
    | _,_ => false
  | .reflection q =>
    match B.vectors (q.label 0),B.vectors (q.label 2),B.vectors (q.label 3) with
    | some V₀,some V₂,some V₃ =>
      if q.Matches pattern false ∧ 0 < (GramCertificates.reflectionDenominator B.gram q).1 then
        continueWith next (B.insert pattern (q.label 1) (reflectBox B.gram q V₀ V₂ V₃))
      else false
    | _,_,_ => false

theorem Reconstruction.false_of_check (step : Reconstruction N)
    {pattern : Fin N → Fin N → Option Bool} {B : PackingBox N} {next : PackingBox N → Bool}
    {X : Configuration 3 N} {c : ℝ} (hX : IsLinePacking X)
    (hreal : RealizesSignedGraph X c pattern) (hB : B.Mem X c)
    (hnext : ∀ B', B'.Mem X c → next B' = true → False)
    (hcheck : step.check pattern B next = true) : False := by
  cases step with
  | intersection i j k =>
    simp only [Reconstruction.check] at hcheck
    split at hcheck
    · rename_i V W hV hW
      split at hcheck
      · rename_i hvalid
        have h := exists_mem_intersectionBox (hX.1 i) (hX.1 j) (hX.1 k)
          (hX.abs_inner_lt_one hvalid.1) (hB.2 j V hV) (hB.2 k W hW)
          (hB.1.2 i j) (hB.1.2 i k) (hB.1.2 j k) hvalid.2
        obtain ⟨hupper,s,hs,_⟩ := h
        rw [ite_eq_right (not_lt_of_ge hupper)] at hcheck
        rcases Bool.and_eq_true_iff.mp hcheck with ⟨hp,hn⟩
        cases s
        · exact false_of_continueWith (B.insert_sound hX.1 hreal hB hs) hnext hp
        · exact false_of_continueWith (B.insert_sound hX.1 hreal hB hs) hnext hn
      · contradiction
    · contradiction
  | reflection q =>
    simp only [Reconstruction.check] at hcheck
    split at hcheck
    · rename_i V₀ V₂ V₃ h₀ h₂ h₃
      split at hcheck
      · rename_i hvalid
        have h := mem_reflectBox hX hreal hvalid.1 hB.1
          (hB.2 _ V₀ h₀) (hB.2 _ V₂ h₂) (hB.2 _ V₃ h₃) hvalid.2
        exact false_of_continueWith (B.insert_sound hX.1 hreal hB h) hnext hcheck
      · contradiction
    · contradiction

def replayTo (pattern : Fin N → Fin N → Option Bool) (finish : PackingBox N → Bool) :
    List (Reconstruction N) → PackingBox N → Bool
  | [],B => finish B
  | step :: rest,B => step.check pattern B (replayTo pattern finish rest)

def replay (pattern : Fin N → Fin N → Option Bool) : List (Reconstruction N) → PackingBox N → Bool :=
  replayTo pattern (fun _ => false)

theorem false_of_replayTo {pattern : Fin N → Fin N → Option Bool} {steps : List (Reconstruction N)}
    {finish : PackingBox N → Bool}
    {B : PackingBox N} {X : Configuration 3 N} {c : ℝ} (hX : IsLinePacking X)
    (hreal : RealizesSignedGraph X c pattern) (hB : B.Mem X c)
    (hfinish : ∀ B, B.Mem X c → finish B = true → False)
    (hcheck : replayTo pattern finish steps B = true) : False := by
  induction steps generalizing B with
  | nil => exact hfinish B hB hcheck
  | cons step rest ih => exact step.false_of_check hX hreal hB (fun _ => ih) hcheck

theorem false_of_replay {pattern : Fin N → Fin N → Option Bool} {steps : List (Reconstruction N)}
    {B : PackingBox N} {X : Configuration 3 N} {c : ℝ} (hX : IsLinePacking X)
    (hreal : RealizesSignedGraph X c pattern) (hB : B.Mem X c)
    (hcheck : replay pattern steps B = true) : False :=
  false_of_replayTo hX hreal hB (fun _ _ => Bool.false_ne_true) hcheck

end LinePackings.CircleEnclosures
