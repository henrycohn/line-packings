module

public import LinePackings.Certificates.Angles.Parameters
public import LinePackings.Certificates.Angles.Sound

/-! # Exact checks of the angle tables

Two rational arguments bracket each multiple of π. Horner evaluation with
12 or 13 terms of the alternating series brackets its cosine. This verifies
all 31 chords, including their domains when the right endpoint is clipped.
-/

@[expose] public section
namespace LinePackings.Certificates.Angles
open LinePackings.Certificates.Map AngleTable

private def argument (piNumerator p d : Nat) : Rat :=
  (piNumerator * p : Nat) / ((10 ^ 20 * d : Nat) : Rat)

private def upper (p d : Nat) : Rat :=
  let q := argument piLo p d
  1 - cosH (q*q) 0 12

private def lower (p d : Nat) : Rat :=
  let q := argument piHi p d
  1 - cosH (q*q) 0 13

private def upperOk (p d : Nat) : Bool :=
  cosUB p d (argument piLo p d) (upper p d) 6

private def lowerOk (p d : Nat) : Bool :=
  cosLB p d (argument piHi p d) (lower p d) 6

private def chordOk (r : Row) (ch : Chord) : Bool :=
  let p := r.params
  let e := ch.secant r.lower r.strict
  upperOk ch.leftHeight 1000000 && upperOk ch.rightHeight 1000000 && upperOk 1 e.k &&
    lowerOk p.loN p.loD && lowerOk ch.rightEnd 1000000 &&
    secB p.loN p.loD p.hiN p.hiD e ch.leftHeight 1000000 ch.rightHeight 1000000 ch.rightEnd 1000000
      (upper ch.leftHeight 1000000) (upper ch.rightHeight 1000000) (upper 1 e.k)
      (lower p.loN p.loD) (lower ch.rightEnd 1000000) &&
    decide (3 ≤ e.k ∧ ((p.hi2N : Rat) / p.hi2D ≤ million ch.rightEnd ∨ ch.rightHeight = 1000000))

private def tableOk (r : Row) (cLo cHi : Rat) : Bool :=
  let p := r.params
  lowerOk p.loN p.loD && upperOk p.hiN p.hiD && upperOk p.hi2N p.hi2D &&
    parB p cLo cHi (lower p.loN p.loD) (upper p.hiN p.hiD) (upper p.hi2N p.hi2D) &&
    r.chords.all (chordOk r)

private theorem tableOk_sound {r : Row} {cLo rHi : ℚ} {cHi : ℝ}
    (h : tableOk r cLo rHi = true) (hhi : -1 < cHi) (hrHi : cHi ≤ (rHi : ℝ)) :
    ParOk r.params (cLo : ℝ) cHi := by
  simp only [tableOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hlo,hu⟩,hu'⟩,hp⟩,hch⟩ := h
  apply parB_sound hp rfl hhi hrHi (cosLB_sound hlo) (cosUB_sound hu) (cosUB_sound hu')
  intro e he
  obtain ⟨ch, hmem, rfl⟩ := List.mem_map.mp he
  have hc := List.all_eq_true.mp hch ch hmem
  simp only [chordOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hl,hr⟩,hk⟩,hlx⟩,hrx⟩,hsec⟩,hsides,hend⟩ := hc
  refine ⟨_, _, _, secB_sound hsec (cosUB_sound hl) (cosUB_sound hr)
    (cosUB_div_sound hk) (cosLB_sound hlx) (cosLB_sound hrx), hsides, ?_⟩
  rcases hend with h | h
  · left
    unfold million at h
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  · right
    rw [h]
    norm_num

theorem par8_ok : ParOk par8 (121/200) (647589/1000000) := by
  simpa only [par8, Rat.cast_div, Rat.cast_ofNat] using tableOk_sound (r := eight) (cLo := 121/200) (rHi := 647589/1000000)
    (by decide +kernel) (cHi := (647589/1000000 : ℝ)) (by norm_num) (by norm_num)

theorem par9_ok : ParOk par9 (63/100) (669363/1000000) := by
  simpa only [par9, Rat.cast_div, Rat.cast_ofNat] using tableOk_sound (r := nine) (cLo := 63/100) (rHi := 669363/1000000)
    (by decide +kernel) (cHi := (669363/1000000 : ℝ)) (by norm_num) (by norm_num)

theorem par10_ok : ParOk par10 (13/20) (686141/1000000) := by
  simpa only [par10, Rat.cast_div, Rat.cast_ofNat] using tableOk_sound (r := ten) (cLo := 13/20) (rHi := 686141/1000000)
    (by decide +kernel) (cHi := (686141/1000000 : ℝ)) (by norm_num) (by norm_num)

theorem par11_ok : ParOk par11 (69/100) (714435/1000000) := by
  simpa only [par11, Rat.cast_div, Rat.cast_ofNat] using tableOk_sound (r := eleven) (cLo := 69/100) (rHi := 714435/1000000)
    (by decide +kernel) (cHi := (714435/1000000 : ℝ)) (by norm_num) (by norm_num)

theorem par11c_ok : ParOk par11c (69/100) (707107/1000000) := by
  simpa only [par11c, Rat.cast_div, Rat.cast_ofNat] using tableOk_sound (r := elevenFourCycle) (cLo := 69/100) (rHi := 707107/1000000)
    (by decide +kernel) (cHi := (707107/1000000 : ℝ)) (by norm_num) (by norm_num)

theorem par12_ok : ParOk par12 (181/250) ((7+4*Real.sqrt 2)/17) := by
  have h : Real.sqrt 2 ≤ (1414213562374/1000000000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  simpa only [par12, Rat.cast_div, Rat.cast_ofNat] using tableOk_sound (r := twelve) (cLo := 181/250)
    (rHi := (7+4*(1414213562374/1000000000000))/17) (by decide +kernel)
    (cHi := (7+4*Real.sqrt 2)/17) (by linarith only [Real.sqrt_nonneg (2:ℝ)]) (by push_cast; linarith only [h])

end LinePackings.Certificates.Angles
