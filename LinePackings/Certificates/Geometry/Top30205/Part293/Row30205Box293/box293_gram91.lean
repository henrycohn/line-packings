module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part293.Row30205Box293.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part293.Row30205Box293.Bounds

/-! # Gram and frame checks on coherence interval 293
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box293_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box293_gram85_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box293_gram91_run0 : Option (Grid 12) := box293_gram91_run0Rows.map Grid.ofRows
private theorem box293_gram91_run0_eq : (box293_gram85_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box293_gram91_run0 := by decide +kernel

private theorem box293_gram91_run : box293_gram85_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box293_gram91_run0 :=
  box293_gram91_run0_eq

def box293_gram91 : Tree 12 := .close 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box293_gram91_checked : box293_gram91.checkToFrom signs ((TwelveFrame.finish placements) bounds293) box293_gram85_right = true :=
  Tree.checkToFrom_close_eq box293_gram91_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
