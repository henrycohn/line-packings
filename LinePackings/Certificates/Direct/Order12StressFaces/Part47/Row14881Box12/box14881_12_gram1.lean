module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

/-! # Gram checks for row 14881 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram0_left.bind (run row14881Orientation.signs 32 0x70b9b097b09397838073b98070b9b09787b3b0939783807370b9b39887b3b980b398b097b09397838073b980b09787b3b09397838073b98070b9b398b09787b3b093b98070b9b398b097b093b980b093b98070b9b097b093b98070b9b097b093))).map Grid.toRows)
private def box14881_12_gram1_run0 : Option (Grid 12) := box14881_12_gram1_run0Rows.map Grid.ofRows
private theorem box14881_12_gram1_run0_eq : (box14881_12_gram0_left.bind (run row14881Orientation.signs 32 0x70b9b097b09397838073b98070b9b09787b3b0939783807370b9b39887b3b980b398b097b09397838073b980b09787b3b09397838073b98070b9b398b09787b3b093b98070b9b398b097b093b980b093b98070b9b097b093b98070b9b097b093)) = box14881_12_gram1_run0 := by decide +kernel

private def box14881_12_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram1_run0.bind (run row14881Orientation.signs 16 0x70b9b097b09397838073b98070b9b09787b3b0939783807370b9b39887b3b980))).map Grid.toRows)
private def box14881_12_gram1_run32 : Option (Grid 12) := box14881_12_gram1_run32Rows.map Grid.ofRows
private theorem box14881_12_gram1_run32_eq : (box14881_12_gram1_run0.bind (run row14881Orientation.signs 16 0x70b9b097b09397838073b98070b9b09787b3b0939783807370b9b39887b3b980)) = box14881_12_gram1_run32 := by decide +kernel

private theorem box14881_12_gram1_run : box14881_12_gram0_left.bind (run row14881Orientation.signs 48 0x70b9b097b09397838073b98070b9b09787b3b0939783807370b9b39887b3b980b398b097b09397838073b980b09787b3b09397838073b98070b9b398b09787b3b093b98070b9b398b097b093b980b093b98070b9b097b093b98070b9b097b093) = box14881_12_gram1_run32 :=
  run_from_eq row14881Orientation.signs 32 16 0x70b9b097b09397838073b98070b9b09787b3b0939783807370b9b39887b3b980b398b097b09397838073b980b09787b3b09397838073b98070b9b398b09787b3b093b98070b9b398b097b093b980b093b98070b9b097b093b98070b9b097b093 box14881_12_gram1_run0_eq (box14881_12_gram1_run32_eq)

private def box14881_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram1_run32 0 0 1 11 (72627379091220) false).map Grid.toRows)
private def box14881_12_gram1_left : Option (Grid 12) := box14881_12_gram1_leftRows.map Grid.ofRows
private theorem box14881_12_gram1_left_eq : splitChild? row14881Orientation.signs box14881_12_gram1_run32 0 0 1 11 (72627379091220) false = box14881_12_gram1_left := by decide +kernel

private def box14881_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram1_run32 0 0 1 11 (72627379091220) true).map Grid.toRows)
private def box14881_12_gram1_right : Option (Grid 12) := box14881_12_gram1_rightRows.map Grid.ofRows
private theorem box14881_12_gram1_right_eq : splitChild? row14881Orientation.signs box14881_12_gram1_run32 0 0 1 11 (72627379091220) true = box14881_12_gram1_right := by decide +kernel

private def box14881_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram1_left.bind (run row14881Orientation.signs 21 0xb0858073705350b2b052b081b25075b853b850b8b097b387978370838173807350b287b1b08181b0b980))).map Grid.toRows)
private def box14881_12_gram2_run0 : Option (Grid 12) := box14881_12_gram2_run0Rows.map Grid.ofRows
private theorem box14881_12_gram2_run0_eq : (box14881_12_gram1_left.bind (run row14881Orientation.signs 21 0xb0858073705350b2b052b081b25075b853b850b8b097b387978370838173807350b287b1b08181b0b980)) = box14881_12_gram2_run0 := by decide +kernel

private theorem box14881_12_gram2_run : box14881_12_gram1_left.bind (run row14881Orientation.signs 21 0xb0858073705350b2b052b081b25075b853b850b8b097b387978370838173807350b287b1b08181b0b980) = box14881_12_gram2_run0 :=
  box14881_12_gram2_run0_eq

def box14881_12_gram2 : Tree 12 := .close 21 0xb0858073705350b2b052b081b25075b853b850b8b097b387978370838173807350b287b1b08181b0b980
private theorem box14881_12_gram2_checked : box14881_12_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram2_run (by decide +kernel)

private def box14881_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram1_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_12_gram3_run0 : Option (Grid 12) := box14881_12_gram3_run0Rows.map Grid.ofRows
private theorem box14881_12_gram3_run0_eq : (box14881_12_gram1_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_12_gram3_run0 := by decide +kernel

private theorem box14881_12_gram3_run : box14881_12_gram1_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_12_gram3_run0 :=
  box14881_12_gram3_run0_eq

def box14881_12_gram3 : Tree 12 := .close 1 0xb031
private theorem box14881_12_gram3_checked : box14881_12_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram3_run (by decide +kernel)

def box14881_12_gram1 : Tree 12 := .split 48 0x70b9b097b09397838073b98070b9b09787b3b0939783807370b9b39887b3b980b398b097b09397838073b980b09787b3b09397838073b98070b9b398b09787b3b093b98070b9b398b097b093b980b093b98070b9b097b093b98070b9b097b093 1 11 (72627379091220) box14881_12_gram2 box14881_12_gram3
theorem box14881_12_gram1_checked : box14881_12_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram1_run box14881_12_gram1_left_eq box14881_12_gram1_right_eq box14881_12_gram2_checked box14881_12_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
