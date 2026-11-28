module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.Bounds

/-! # Gram checks for row 5620 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram60_right.bind (run row5620Orientation.signs 7 0x8261823121303296819498329321))).map Grid.toRows)
private def box5620_9_gram96_run0 : Option (Grid 12) := box5620_9_gram96_run0Rows.map Grid.ofRows
private theorem box5620_9_gram96_run0_eq : (box5620_9_gram60_right.bind (run row5620Orientation.signs 7 0x8261823121303296819498329321)) = box5620_9_gram96_run0 := by decide +kernel

private theorem box5620_9_gram96_run : box5620_9_gram60_right.bind (run row5620Orientation.signs 7 0x8261823121303296819498329321) = box5620_9_gram96_run0 :=
  box5620_9_gram96_run0_eq

def box5620_9_gram96 : Tree 12 := .close 7 0x8261823121303296819498329321
theorem box5620_9_gram96_checked : box5620_9_gram96.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram96_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
