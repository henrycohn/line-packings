module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part264.Row30205Box264.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part264.Row30205Box264.Bounds

/-! # Gram and frame checks on coherence interval 264
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box264_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box264_gram76_left.bind (run signs 5 0x635232b6b296926565b3))).map Grid.toRows)
private def box264_gram77_run0 : Option (Grid 12) := box264_gram77_run0Rows.map Grid.ofRows
private theorem box264_gram77_run0_eq : (box264_gram76_left.bind (run signs 5 0x635232b6b296926565b3)) = box264_gram77_run0 := by decide +kernel

private theorem box264_gram77_run : box264_gram76_left.bind (run signs 5 0x635232b6b296926565b3) = box264_gram77_run0 :=
  box264_gram77_run0_eq

def box264_gram77 : Tree 12 := .close 5 0x635232b6b296926565b3
theorem box264_gram77_checked : box264_gram77.checkToFrom signs ((TwelveFrame.finish placements) bounds264) box264_gram76_left = true :=
  Tree.checkToFrom_close_eq box264_gram77_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
