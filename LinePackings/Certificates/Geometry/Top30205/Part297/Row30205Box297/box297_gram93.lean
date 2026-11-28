module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part297.Row30205Box297.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part297.Row30205Box297.Bounds

/-! # Gram and frame checks on coherence interval 297
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box297_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box297_gram87_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box297_gram93_run0 : Option (Grid 12) := box297_gram93_run0Rows.map Grid.ofRows
private theorem box297_gram93_run0_eq : (box297_gram87_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box297_gram93_run0 := by decide +kernel

private theorem box297_gram93_run : box297_gram87_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box297_gram93_run0 :=
  box297_gram93_run0_eq

def box297_gram93 : Tree 12 := .close 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box297_gram93_checked : box297_gram93.checkToFrom signs ((TwelveFrame.finish placements) bounds297) box297_gram87_right = true :=
  Tree.checkToFrom_close_eq box297_gram93_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
