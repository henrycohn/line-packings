module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part304.Row30205Box304.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part304.Row30205Box304.Bounds

/-! # Gram and frame checks on coherence interval 304
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box304_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box304_gram67_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230))).map Grid.toRows)
private def box304_gram68_run0 : Option (Grid 12) := box304_gram68_run0Rows.map Grid.ofRows
private theorem box304_gram68_run0_eq : (box304_gram67_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230)) = box304_gram68_run0 := by decide +kernel

private theorem box304_gram68_run : box304_gram67_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230) = box304_gram68_run0 :=
  box304_gram68_run0_eq

def box304_gram68 : Tree 12 := .close 10 0x6320326565b360b3b093b0836582905293b18230
theorem box304_gram68_checked : box304_gram68.checkToFrom signs ((TwelveFrame.finish placements) bounds304) box304_gram67_left = true :=
  Tree.checkToFrom_close_eq box304_gram68_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
