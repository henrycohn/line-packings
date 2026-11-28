module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part277.Row30205Box277.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part277.Row30205Box277.Bounds

/-! # Gram and frame checks on coherence interval 277
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box277_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box277_gram77_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box277_gram83_run0 : Option (Grid 12) := box277_gram83_run0Rows.map Grid.ofRows
private theorem box277_gram83_run0_eq : (box277_gram77_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box277_gram83_run0 := by decide +kernel

private theorem box277_gram83_run : box277_gram77_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box277_gram83_run0 :=
  box277_gram83_run0_eq

def box277_gram83 : Tree 12 := .close 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box277_gram83_checked : box277_gram83.checkToFrom signs ((TwelveFrame.finish placements) bounds277) box277_gram77_right = true :=
  Tree.checkToFrom_close_eq box277_gram83_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
