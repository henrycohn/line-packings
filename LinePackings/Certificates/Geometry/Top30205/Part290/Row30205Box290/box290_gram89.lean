module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part290.Row30205Box290.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part290.Row30205Box290.Bounds

/-! # Gram and frame checks on coherence interval 290
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box290_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box290_gram83_right.bind (run signs 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453))).map Grid.toRows)
private def box290_gram89_run0 : Option (Grid 12) := box290_gram89_run0Rows.map Grid.ofRows
private theorem box290_gram89_run0_eq : (box290_gram83_right.bind (run signs 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453)) = box290_gram89_run0 := by decide +kernel

private theorem box290_gram89_run : box290_gram83_right.bind (run signs 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453) = box290_gram89_run0 :=
  box290_gram89_run0_eq

def box290_gram89 : Tree 12 := .close 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453
theorem box290_gram89_checked : box290_gram89.checkToFrom signs ((TwelveFrame.finish placements) bounds290) box290_gram83_right = true :=
  Tree.checkToFrom_close_eq box290_gram89_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
