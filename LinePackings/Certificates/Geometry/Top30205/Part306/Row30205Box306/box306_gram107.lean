module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

/-! # Gram and frame checks on coherence interval 306
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box306_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box306_gram101_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box306_gram107_run0 : Option (Grid 12) := box306_gram107_run0Rows.map Grid.ofRows
private theorem box306_gram107_run0_eq : (box306_gram101_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box306_gram107_run0 := by decide +kernel

private theorem box306_gram107_run : box306_gram101_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box306_gram107_run0 :=
  box306_gram107_run0_eq

def box306_gram107 : Tree 12 := .close 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box306_gram107_checked : box306_gram107.checkToFrom signs ((TwelveFrame.finish placements) bounds306) box306_gram101_right = true :=
  Tree.checkToFrom_close_eq box306_gram107_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
