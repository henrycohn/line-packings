module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

/-! # Gram and frame checks on coherence interval 307
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box307_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box307_gram107_right.bind (run signs 31 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b453645395436582543131208210))).map Grid.toRows)
private def box307_gram113_run0 : Option (Grid 12) := box307_gram113_run0Rows.map Grid.ofRows
private theorem box307_gram113_run0_eq : (box307_gram107_right.bind (run signs 31 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b453645395436582543131208210)) = box307_gram113_run0 := by decide +kernel

private theorem box307_gram113_run : box307_gram107_right.bind (run signs 31 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b453645395436582543131208210) = box307_gram113_run0 :=
  box307_gram113_run0_eq

def box307_gram113 : Tree 12 := .close 31 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b453645395436582543131208210
theorem box307_gram113_checked : box307_gram113.checkToFrom signs ((TwelveFrame.finish placements) bounds307) box307_gram107_right = true :=
  Tree.checkToFrom_close_eq box307_gram113_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
