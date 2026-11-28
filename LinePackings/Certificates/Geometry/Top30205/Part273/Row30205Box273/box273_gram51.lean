module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part273.Row30205Box273.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part273.Row30205Box273.Bounds

/-! # Gram and frame checks on coherence interval 273
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box273_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box273_gram50_left.bind (run signs 7 0x6320326565b360b3b08365828230))).map Grid.toRows)
private def box273_gram51_run0 : Option (Grid 12) := box273_gram51_run0Rows.map Grid.ofRows
private theorem box273_gram51_run0_eq : (box273_gram50_left.bind (run signs 7 0x6320326565b360b3b08365828230)) = box273_gram51_run0 := by decide +kernel

private theorem box273_gram51_run : box273_gram50_left.bind (run signs 7 0x6320326565b360b3b08365828230) = box273_gram51_run0 :=
  box273_gram51_run0_eq

def box273_gram51 : Tree 12 := .close 7 0x6320326565b360b3b08365828230
theorem box273_gram51_checked : box273_gram51.checkToFrom signs ((TwelveFrame.finish placements) bounds273) box273_gram50_left = true :=
  Tree.checkToFrom_close_eq box273_gram51_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
