module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08.Bounds

/-! # Gram checks for row 21109 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram0_left.bind (run row21109Orientation.signs 32 0xb970b73070b990b7b097b0967094b093b083607276909640934090b7b087b3757054b083b57380436052735176217450754071307385b375705484532153654353415041547074507540321070b990b7b087908770542153502121303210))).map Grid.toRows)
private def box21109_8_gram1_run0 : Option (Grid 12) := box21109_8_gram1_run0Rows.map Grid.ofRows
private theorem box21109_8_gram1_run0_eq : (box21109_8_gram0_left.bind (run row21109Orientation.signs 32 0xb970b73070b990b7b097b0967094b093b083607276909640934090b7b087b3757054b083b57380436052735176217450754071307385b375705484532153654353415041547074507540321070b990b7b087908770542153502121303210)) = box21109_8_gram1_run0 := by decide +kernel

private def box21109_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram1_run0.bind (run row21109Orientation.signs 15 0xb970b73070b990b7b097b0967094b093b083607276909640934090b7b087))).map Grid.toRows)
private def box21109_8_gram1_run32 : Option (Grid 12) := box21109_8_gram1_run32Rows.map Grid.ofRows
private theorem box21109_8_gram1_run32_eq : (box21109_8_gram1_run0.bind (run row21109Orientation.signs 15 0xb970b73070b990b7b097b0967094b093b083607276909640934090b7b087)) = box21109_8_gram1_run32 := by decide +kernel

private theorem box21109_8_gram1_run : box21109_8_gram0_left.bind (run row21109Orientation.signs 47 0xb970b73070b990b7b097b0967094b093b083607276909640934090b7b087b3757054b083b57380436052735176217450754071307385b375705484532153654353415041547074507540321070b990b7b087908770542153502121303210) = box21109_8_gram1_run32 :=
  run_from_eq row21109Orientation.signs 32 15 0xb970b73070b990b7b097b0967094b093b083607276909640934090b7b087b3757054b083b57380436052735176217450754071307385b375705484532153654353415041547074507540321070b990b7b087908770542153502121303210 box21109_8_gram1_run0_eq (box21109_8_gram1_run32_eq)

def box21109_8_gram1 : Tree 12 := .close 47 0xb970b73070b990b7b097b0967094b093b083607276909640934090b7b087b3757054b083b57380436052735176217450754071307385b375705484532153654353415041547074507540321070b990b7b087908770542153502121303210
theorem box21109_8_gram1_checked : box21109_8_gram1.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box21109_8_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
