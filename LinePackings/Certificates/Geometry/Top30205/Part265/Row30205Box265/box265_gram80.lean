module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part265.Row30205Box265.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part265.Row30205Box265.Bounds

/-! # Gram and frame checks on coherence interval 265
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box265_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box265_gram72_right.bind (run signs 6 0xb296b265926595b365b36582))).map Grid.toRows)
private def box265_gram80_run0 : Option (Grid 12) := box265_gram80_run0Rows.map Grid.ofRows
private theorem box265_gram80_run0_eq : (box265_gram72_right.bind (run signs 6 0xb296b265926595b365b36582)) = box265_gram80_run0 := by decide +kernel

private theorem box265_gram80_run : box265_gram72_right.bind (run signs 6 0xb296b265926595b365b36582) = box265_gram80_run0 :=
  box265_gram80_run0_eq

def box265_gram80 : Tree 12 := .close 6 0xb296b265926595b365b36582
theorem box265_gram80_checked : box265_gram80.checkToFrom signs ((TwelveFrame.finish placements) bounds265) box265_gram72_right = true :=
  Tree.checkToFrom_close_eq box265_gram80_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
