module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part298.Row30205Box298.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part298.Row30205Box298.Bounds

/-! # Gram and frame checks on coherence interval 298
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box298_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box298_gram89_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box298_gram95_run0 : Option (Grid 12) := box298_gram95_run0Rows.map Grid.ofRows
private theorem box298_gram95_run0_eq : (box298_gram89_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box298_gram95_run0 := by decide +kernel

private theorem box298_gram95_run : box298_gram89_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box298_gram95_run0 :=
  box298_gram95_run0_eq

def box298_gram95 : Tree 12 := .close 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box298_gram95_checked : box298_gram95.checkToFrom signs ((TwelveFrame.finish placements) bounds298) box298_gram89_right = true :=
  Tree.checkToFrom_close_eq box298_gram95_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
