module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part279.Row30205Box279.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part279.Row30205Box279.Bounds

/-! # Gram and frame checks on coherence interval 279
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box279_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box279_gram79_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box279_gram85_run0 : Option (Grid 12) := box279_gram85_run0Rows.map Grid.ofRows
private theorem box279_gram85_run0_eq : (box279_gram79_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box279_gram85_run0 := by decide +kernel

private theorem box279_gram85_run : box279_gram79_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box279_gram85_run0 :=
  box279_gram85_run0_eq

def box279_gram85 : Tree 12 := .close 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box279_gram85_checked : box279_gram85.checkToFrom signs ((TwelveFrame.finish placements) bounds279) box279_gram79_right = true :=
  Tree.checkToFrom_close_eq box279_gram85_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
