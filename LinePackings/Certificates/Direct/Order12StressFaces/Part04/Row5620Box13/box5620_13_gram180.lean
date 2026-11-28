module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

/-! # Gram checks for row 5620 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram104_right.bind (run row5620Orientation.signs 8 0x9184816298328261823121303296819498619321))).map Grid.toRows)
private def box5620_13_gram180_run0 : Option (Grid 12) := box5620_13_gram180_run0Rows.map Grid.ofRows
private theorem box5620_13_gram180_run0_eq : (box5620_13_gram104_right.bind (run row5620Orientation.signs 8 0x9184816298328261823121303296819498619321)) = box5620_13_gram180_run0 := by decide +kernel

private def box5620_13_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram180_run0.bind (run row5620Orientation.signs 2 0x91848162))).map Grid.toRows)
private def box5620_13_gram180_run8 : Option (Grid 12) := box5620_13_gram180_run8Rows.map Grid.ofRows
private theorem box5620_13_gram180_run8_eq : (box5620_13_gram180_run0.bind (run row5620Orientation.signs 2 0x91848162)) = box5620_13_gram180_run8 := by decide +kernel

private theorem box5620_13_gram180_run : box5620_13_gram104_right.bind (run row5620Orientation.signs 10 0x9184816298328261823121303296819498619321) = box5620_13_gram180_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x9184816298328261823121303296819498619321 box5620_13_gram180_run0_eq (box5620_13_gram180_run8_eq)

def box5620_13_gram180 : Tree 12 := .close 10 0x9184816298328261823121303296819498619321
theorem box5620_13_gram180_checked : box5620_13_gram180.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram104_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram180_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
