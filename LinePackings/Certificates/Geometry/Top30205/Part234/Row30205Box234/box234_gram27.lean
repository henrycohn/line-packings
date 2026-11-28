module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

/-! # Gram and frame checks on coherence interval 234
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box234_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram26_left.bind (run signs 6 0x826585b365b3865365828230))).map Grid.toRows)
private def box234_gram27_run0 : Option (Grid 12) := box234_gram27_run0Rows.map Grid.ofRows
private theorem box234_gram27_run0_eq : (box234_gram26_left.bind (run signs 6 0x826585b365b3865365828230)) = box234_gram27_run0 := by decide +kernel

private theorem box234_gram27_run : box234_gram26_left.bind (run signs 6 0x826585b365b3865365828230) = box234_gram27_run0 :=
  box234_gram27_run0_eq

def box234_gram27 : Tree 12 := .close 6 0x826585b365b3865365828230
theorem box234_gram27_checked : box234_gram27.checkToFrom signs ((TwelveFrame.finish placements) bounds234) box234_gram26_left = true :=
  Tree.checkToFrom_close_eq box234_gram27_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
