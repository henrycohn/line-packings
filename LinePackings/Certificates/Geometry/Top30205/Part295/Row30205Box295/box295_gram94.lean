module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part295.Row30205Box295.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part295.Row30205Box295.Bounds

/-! # Gram and frame checks on coherence interval 295
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box295_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box295_gram84_right.bind (run signs 4 0x62b565b365828230))).map Grid.toRows)
private def box295_gram94_run0 : Option (Grid 12) := box295_gram94_run0Rows.map Grid.ofRows
private theorem box295_gram94_run0_eq : (box295_gram84_right.bind (run signs 4 0x62b565b365828230)) = box295_gram94_run0 := by decide +kernel

private theorem box295_gram94_run : box295_gram84_right.bind (run signs 4 0x62b565b365828230) = box295_gram94_run0 :=
  box295_gram94_run0_eq

def box295_gram94 : Tree 12 := .close 4 0x62b565b365828230
theorem box295_gram94_checked : box295_gram94.checkToFrom signs ((TwelveFrame.finish placements) bounds295) box295_gram84_right = true :=
  Tree.checkToFrom_close_eq box295_gram94_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
