module

public import LinePackings.Certificates.Map.AngleSound
public import LinePackings.Certificates.Cases.AngleMasks

/-! # Angle exclusions using only the local polygon inequalities -/

@[expose] public section
namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk

def LocallyInfeasible (P : Par) (t : Nat) : Prop :=
  ¬ ∃ a x, AngleSatOn P t a x localAngleRows

theorem angleChunk_local {P : Par} {tab is hs : List Nat} {mask : Nat}
    (hb : angleChunk P tab is hs = true) (hu : localRowsB hs mask = true) :
    ∀ i ∈ selectedRows is mask, LocallyInfeasible P (entry tab i) := by
  induction is generalizing hs mask with
  | nil => simp [selectedRows]
  | cons j js ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      obtain ⟨hhead, htail⟩ := band_true (hb : band (angleB P (entry tab j) h) (angleChunk P tab js hs) = true)
      obtain ⟨hrow, hrows⟩ := Bool.and_eq_true_iff.mp hu
      cases bit : mask.testBit 0 with
      | false =>
        simpa only [selectedRows, bit, Bool.false_eq_true, ite_false] using ih htail hrows
      | true =>
        have hlocal : usesOnlyRows localAngleRows h = true := by simpa only [bit, Bool.not_true, Bool.false_or] using hrow
        intro i hi
        simp only [selectedRows, bit, ite_true, List.mem_cons] at hi
        rcases hi with rfl | hi
        · rintro ⟨a, x, hx⟩
          exact angleB_sound_on hhead hlocal hx
        · exact ih htail hrows i hi

end LinePackings.Certificates.Map
