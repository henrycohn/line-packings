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

private def box304_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box304_gram99_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box304_gram105_run0 : Option (Grid 12) := box304_gram105_run0Rows.map Grid.ofRows
private theorem box304_gram105_run0_eq : (box304_gram99_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box304_gram105_run0 := by decide +kernel

private theorem box304_gram105_run : box304_gram99_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box304_gram105_run0 :=
  box304_gram105_run0_eq

def box304_gram105 : Tree 12 := .close 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box304_gram105_checked : box304_gram105.checkToFrom signs ((TwelveFrame.finish placements) bounds304) box304_gram99_right = true :=
  Tree.checkToFrom_close_eq box304_gram105_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
