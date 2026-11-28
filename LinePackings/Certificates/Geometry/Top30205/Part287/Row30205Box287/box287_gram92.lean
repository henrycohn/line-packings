module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part287.Row30205Box287.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part287.Row30205Box287.Bounds

/-! # Gram and frame checks on coherence interval 287
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box287_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box287_gram74_right.bind (run signs 10 0x206565b360b35093b0835083b6539543b0729052))).map Grid.toRows)
private def box287_gram92_run0 : Option (Grid 12) := box287_gram92_run0Rows.map Grid.ofRows
private theorem box287_gram92_run0_eq : (box287_gram74_right.bind (run signs 10 0x206565b360b35093b0835083b6539543b0729052)) = box287_gram92_run0 := by decide +kernel

private theorem box287_gram92_run : box287_gram74_right.bind (run signs 10 0x206565b360b35093b0835083b6539543b0729052) = box287_gram92_run0 :=
  box287_gram92_run0_eq

def box287_gram92 : Tree 12 := .close 10 0x206565b360b35093b0835083b6539543b0729052
theorem box287_gram92_checked : box287_gram92.checkToFrom signs ((TwelveFrame.finish placements) bounds287) box287_gram74_right = true :=
  Tree.checkToFrom_close_eq box287_gram92_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
