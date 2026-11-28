module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

/-! # Gram and frame checks on coherence interval 269
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box269_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box269_gram75_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b792b632b6b2966485b26592653265b165216585b365b361b3b453))).map Grid.toRows)
private def box269_gram81_run0 : Option (Grid 12) := box269_gram81_run0Rows.map Grid.ofRows
private theorem box269_gram81_run0_eq : (box269_gram75_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b792b632b6b2966485b26592653265b165216585b365b361b3b453)) = box269_gram81_run0 := by decide +kernel

private theorem box269_gram81_run : box269_gram75_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b792b632b6b2966485b26592653265b165216585b365b361b3b453) = box269_gram81_run0 :=
  box269_gram81_run0_eq

def box269_gram81 : Tree 12 := .close 22 0x645265315431312061ba42b921b943b853b792b632b6b2966485b26592653265b165216585b365b361b3b453
theorem box269_gram81_checked : box269_gram81.checkToFrom signs ((TwelveFrame.finish placements) bounds269) box269_gram75_right = true :=
  Tree.checkToFrom_close_eq box269_gram81_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
