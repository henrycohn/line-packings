module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part310.Row30205Box310.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part310.Row30205Box310.Bounds

/-! # Gram and frame checks on coherence interval 310
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box310_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box310_gram79_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230))).map Grid.toRows)
private def box310_gram80_run0 : Option (Grid 12) := box310_gram80_run0Rows.map Grid.ofRows
private theorem box310_gram80_run0_eq : (box310_gram79_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230)) = box310_gram80_run0 := by decide +kernel

private theorem box310_gram80_run : box310_gram79_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230) = box310_gram80_run0 :=
  box310_gram80_run0_eq

def box310_gram80 : Tree 12 := .close 10 0x6320326565b360b3b093b0836582905293b18230
theorem box310_gram80_checked : box310_gram80.checkToFrom signs ((TwelveFrame.finish placements) bounds310) box310_gram79_left = true :=
  Tree.checkToFrom_close_eq box310_gram80_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
