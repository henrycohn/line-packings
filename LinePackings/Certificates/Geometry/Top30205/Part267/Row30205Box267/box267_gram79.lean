module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part267.Row30205Box267.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part267.Row30205Box267.Bounds

/-! # Gram and frame checks on coherence interval 267
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box267_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box267_gram75_right.bind (run signs 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453))).map Grid.toRows)
private def box267_gram79_run0 : Option (Grid 12) := box267_gram79_run0Rows.map Grid.ofRows
private theorem box267_gram79_run0_eq : (box267_gram75_right.bind (run signs 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453)) = box267_gram79_run0 := by decide +kernel

private theorem box267_gram79_run : box267_gram75_right.bind (run signs 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453) = box267_gram79_run0 :=
  box267_gram79_run0_eq

def box267_gram79 : Tree 12 := .close 23 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b165216585b365b361b3b493b4536453
theorem box267_gram79_checked : box267_gram79.checkToFrom signs ((TwelveFrame.finish placements) bounds267) box267_gram75_right = true :=
  Tree.checkToFrom_close_eq box267_gram79_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
