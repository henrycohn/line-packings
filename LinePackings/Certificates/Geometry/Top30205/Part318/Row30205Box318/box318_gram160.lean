module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part318.Row30205Box318.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part318.Row30205Box318.Bounds

/-! # Gram and frame checks on coherence interval 318
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box318_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box318_gram156_right.bind (run signs 17 0x645265425431312042b921b943b853b76485b26542653265b165216585b365b361b3))).map Grid.toRows)
private def box318_gram160_run0 : Option (Grid 12) := box318_gram160_run0Rows.map Grid.ofRows
private theorem box318_gram160_run0_eq : (box318_gram156_right.bind (run signs 17 0x645265425431312042b921b943b853b76485b26542653265b165216585b365b361b3)) = box318_gram160_run0 := by decide +kernel

private theorem box318_gram160_run : box318_gram156_right.bind (run signs 17 0x645265425431312042b921b943b853b76485b26542653265b165216585b365b361b3) = box318_gram160_run0 :=
  box318_gram160_run0_eq

def box318_gram160 : Tree 12 := .close 17 0x645265425431312042b921b943b853b76485b26542653265b165216585b365b361b3
theorem box318_gram160_checked : box318_gram160.checkToFrom signs ((TwelveFrame.finish placements) bounds318) box318_gram156_right = true :=
  Tree.checkToFrom_close_eq box318_gram160_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
