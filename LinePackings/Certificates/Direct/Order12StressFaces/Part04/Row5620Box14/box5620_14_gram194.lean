module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram120_right.bind (run row5620Orientation.signs 8 0x91848162983282618231932121303296819498619321))).map Grid.toRows)
private def box5620_14_gram194_run0 : Option (Grid 12) := box5620_14_gram194_run0Rows.map Grid.ofRows
private theorem box5620_14_gram194_run0_eq : (box5620_14_gram120_right.bind (run row5620Orientation.signs 8 0x91848162983282618231932121303296819498619321)) = box5620_14_gram194_run0 := by decide +kernel

private def box5620_14_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram194_run0.bind (run row5620Orientation.signs 3 0x918481629832))).map Grid.toRows)
private def box5620_14_gram194_run8 : Option (Grid 12) := box5620_14_gram194_run8Rows.map Grid.ofRows
private theorem box5620_14_gram194_run8_eq : (box5620_14_gram194_run0.bind (run row5620Orientation.signs 3 0x918481629832)) = box5620_14_gram194_run8 := by decide +kernel

private theorem box5620_14_gram194_run : box5620_14_gram120_right.bind (run row5620Orientation.signs 11 0x91848162983282618231932121303296819498619321) = box5620_14_gram194_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x91848162983282618231932121303296819498619321 box5620_14_gram194_run0_eq (box5620_14_gram194_run8_eq)

def box5620_14_gram194 : Tree 12 := .close 11 0x91848162983282618231932121303296819498619321
theorem box5620_14_gram194_checked : box5620_14_gram194.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram120_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram194_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
