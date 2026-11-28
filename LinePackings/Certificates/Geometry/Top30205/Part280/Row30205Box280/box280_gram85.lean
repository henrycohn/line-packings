module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part280.Row30205Box280.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part280.Row30205Box280.Bounds

/-! # Gram and frame checks on coherence interval 280
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box280_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box280_gram79_right.bind (run signs 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453))).map Grid.toRows)
private def box280_gram85_run0 : Option (Grid 12) := box280_gram85_run0Rows.map Grid.ofRows
private theorem box280_gram85_run0_eq : (box280_gram79_right.bind (run signs 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453)) = box280_gram85_run0 := by decide +kernel

private theorem box280_gram85_run : box280_gram79_right.bind (run signs 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453) = box280_gram85_run0 :=
  box280_gram85_run0_eq

def box280_gram85 : Tree 12 := .close 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453
theorem box280_gram85_checked : box280_gram85.checkToFrom signs ((TwelveFrame.finish placements) bounds280) box280_gram79_right = true :=
  Tree.checkToFrom_close_eq box280_gram85_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
