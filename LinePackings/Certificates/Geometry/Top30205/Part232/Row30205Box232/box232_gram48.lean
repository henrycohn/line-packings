module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part232.Row30205Box232.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part232.Row30205Box232.Bounds

/-! # Gram and frame checks on coherence interval 232
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box232_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram36_right.bind (run signs 6 0x206565b360b350939543b072))).map Grid.toRows)
private def box232_gram48_run0 : Option (Grid 12) := box232_gram48_run0Rows.map Grid.ofRows
private theorem box232_gram48_run0_eq : (box232_gram36_right.bind (run signs 6 0x206565b360b350939543b072)) = box232_gram48_run0 := by decide +kernel

private theorem box232_gram48_run : box232_gram36_right.bind (run signs 6 0x206565b360b350939543b072) = box232_gram48_run0 :=
  box232_gram48_run0_eq

def box232_gram48 : Tree 12 := .close 6 0x206565b360b350939543b072
theorem box232_gram48_checked : box232_gram48.checkToFrom signs ((TwelveFrame.finish placements) bounds232) box232_gram36_right = true :=
  Tree.checkToFrom_close_eq box232_gram48_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
