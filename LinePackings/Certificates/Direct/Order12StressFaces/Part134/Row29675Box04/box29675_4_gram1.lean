module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box04.Bounds

/-! # Gram checks for row 29675 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram0_left.bind (run row29675Orientation.signs 15 0xba40b45154834371b0515021731021b5b185718461826082b89180418721))).map Grid.toRows)
private def box29675_4_gram1_run0 : Option (Grid 12) := box29675_4_gram1_run0Rows.map Grid.ofRows
private theorem box29675_4_gram1_run0_eq : (box29675_4_gram0_left.bind (run row29675Orientation.signs 15 0xba40b45154834371b0515021731021b5b185718461826082b89180418721)) = box29675_4_gram1_run0 := by decide +kernel

private theorem box29675_4_gram1_run : box29675_4_gram0_left.bind (run row29675Orientation.signs 15 0xba40b45154834371b0515021731021b5b185718461826082b89180418721) = box29675_4_gram1_run0 :=
  box29675_4_gram1_run0_eq

private def box29675_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram1_run0 0 0 0 8 (84079517038378) false).map Grid.toRows)
private def box29675_4_gram1_left : Option (Grid 12) := box29675_4_gram1_leftRows.map Grid.ofRows
private theorem box29675_4_gram1_left_eq : splitChild? row29675Orientation.signs box29675_4_gram1_run0 0 0 0 8 (84079517038378) false = box29675_4_gram1_left := by decide +kernel

private def box29675_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram1_run0 0 0 0 8 (84079517038378) true).map Grid.toRows)
private def box29675_4_gram1_right : Option (Grid 12) := box29675_4_gram1_rightRows.map Grid.ofRows
private theorem box29675_4_gram1_right_eq : splitChild? row29675Orientation.signs box29675_4_gram1_run0 0 0 0 8 (84079517038378) true = box29675_4_gram1_right := by decide +kernel

private def box29675_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram1_left.bind (run row29675Orientation.signs 24 0xb172b762b781b281b871b271b761217081307620618721876087b7a6b185718461837082817280728371768087408720))).map Grid.toRows)
private def box29675_4_gram2_run0 : Option (Grid 12) := box29675_4_gram2_run0Rows.map Grid.ofRows
private theorem box29675_4_gram2_run0_eq : (box29675_4_gram1_left.bind (run row29675Orientation.signs 24 0xb172b762b781b281b871b271b761217081307620618721876087b7a6b185718461837082817280728371768087408720)) = box29675_4_gram2_run0 := by decide +kernel

private theorem box29675_4_gram2_run : box29675_4_gram1_left.bind (run row29675Orientation.signs 24 0xb172b762b781b281b871b271b761217081307620618721876087b7a6b185718461837082817280728371768087408720) = box29675_4_gram2_run0 :=
  box29675_4_gram2_run0_eq

def box29675_4_gram2 : Tree 12 := .close 24 0xb172b762b781b281b871b271b761217081307620618721876087b7a6b185718461837082817280728371768087408720
private theorem box29675_4_gram2_checked : box29675_4_gram2.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram2_run (by decide +kernel)

private def box29675_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram1_right.bind (run row29675Orientation.signs 32 0xb710b7a670b5b0a4b0947562b052b7817681b851b4515041a4b0b7a0ba4075408130b7a6b0946583618376815481b451803176a0ba4081308310b485b185b094758471846183548190815081803181308310))).map Grid.toRows)
private def box29675_4_gram3_run0 : Option (Grid 12) := box29675_4_gram3_run0Rows.map Grid.ofRows
private theorem box29675_4_gram3_run0_eq : (box29675_4_gram1_right.bind (run row29675Orientation.signs 32 0xb710b7a670b5b0a4b0947562b052b7817681b851b4515041a4b0b7a0ba4075408130b7a6b0946583618376815481b451803176a0ba4081308310b485b185b094758471846183548190815081803181308310)) = box29675_4_gram3_run0 := by decide +kernel

private def box29675_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram3_run0.bind (run row29675Orientation.signs 9 0xb710b7a670b5b0a4b0947562b052b7817681))).map Grid.toRows)
private def box29675_4_gram3_run32 : Option (Grid 12) := box29675_4_gram3_run32Rows.map Grid.ofRows
private theorem box29675_4_gram3_run32_eq : (box29675_4_gram3_run0.bind (run row29675Orientation.signs 9 0xb710b7a670b5b0a4b0947562b052b7817681)) = box29675_4_gram3_run32 := by decide +kernel

private theorem box29675_4_gram3_run : box29675_4_gram1_right.bind (run row29675Orientation.signs 41 0xb710b7a670b5b0a4b0947562b052b7817681b851b4515041a4b0b7a0ba4075408130b7a6b0946583618376815481b451803176a0ba4081308310b485b185b094758471846183548190815081803181308310) = box29675_4_gram3_run32 :=
  run_from_eq row29675Orientation.signs 32 9 0xb710b7a670b5b0a4b0947562b052b7817681b851b4515041a4b0b7a0ba4075408130b7a6b0946583618376815481b451803176a0ba4081308310b485b185b094758471846183548190815081803181308310 box29675_4_gram3_run0_eq (box29675_4_gram3_run32_eq)

def box29675_4_gram3 : Tree 12 := .close 41 0xb710b7a670b5b0a4b0947562b052b7817681b851b4515041a4b0b7a0ba4075408130b7a6b0946583618376815481b451803176a0ba4081308310b485b185b094758471846183548190815081803181308310
private theorem box29675_4_gram3_checked : box29675_4_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram3_run (by decide +kernel)

def box29675_4_gram1 : Tree 12 := .split 15 0xba40b45154834371b0515021731021b5b185718461826082b89180418721 0 8 (84079517038378) box29675_4_gram2 box29675_4_gram3
theorem box29675_4_gram1_checked : box29675_4_gram1.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram1_run box29675_4_gram1_left_eq box29675_4_gram1_right_eq box29675_4_gram2_checked box29675_4_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
