module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part281.Row30205Box281.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part281.Row30205Box281.Bounds

/-! # Gram and frame checks on coherence interval 281
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box281_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box281_gram79_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box281_gram85_run0 : Option (Grid 12) := box281_gram85_run0Rows.map Grid.ofRows
private theorem box281_gram85_run0_eq : (box281_gram79_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box281_gram85_run0 := by decide +kernel

private theorem box281_gram85_run : box281_gram79_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box281_gram85_run0 :=
  box281_gram85_run0_eq

def box281_gram85 : Tree 12 := .close 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box281_gram85_checked : box281_gram85.checkToFrom signs ((TwelveFrame.finish placements) bounds281) box281_gram79_right = true :=
  Tree.checkToFrom_close_eq box281_gram85_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
