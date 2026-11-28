module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.Bounds

/-! # Gram checks for row 27768 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram68_right.bind (run row27768Orientation.signs 30 0x752121305210321071a521a5753275a17321532121305210321071a521a5a175753273215321502121305210321073a252a1a2515021213052103210))).map Grid.toRows)
private def box27768_14_gram112_run0 : Option (Grid 12) := box27768_14_gram112_run0Rows.map Grid.ofRows
private theorem box27768_14_gram112_run0_eq : (box27768_14_gram68_right.bind (run row27768Orientation.signs 30 0x752121305210321071a521a5753275a17321532121305210321071a521a5a175753273215321502121305210321073a252a1a2515021213052103210)) = box27768_14_gram112_run0 := by decide +kernel

private theorem box27768_14_gram112_run : box27768_14_gram68_right.bind (run row27768Orientation.signs 30 0x752121305210321071a521a5753275a17321532121305210321071a521a5a175753273215321502121305210321073a252a1a2515021213052103210) = box27768_14_gram112_run0 :=
  box27768_14_gram112_run0_eq

def box27768_14_gram112 : Tree 12 := .close 30 0x752121305210321071a521a5753275a17321532121305210321071a521a5a175753273215321502121305210321073a252a1a2515021213052103210
theorem box27768_14_gram112_checked : box27768_14_gram112.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram112_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
