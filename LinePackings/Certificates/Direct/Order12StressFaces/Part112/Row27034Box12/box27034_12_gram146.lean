module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

/-! # Gram checks for row 27034 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram145_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_12_gram146_run0 : Option (Grid 12) := box27034_12_gram146_run0Rows.map Grid.ofRows
private theorem box27034_12_gram146_run0_eq : (box27034_12_gram145_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_12_gram146_run0 := by decide +kernel

private theorem box27034_12_gram146_run : box27034_12_gram145_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_12_gram146_run0 :=
  box27034_12_gram146_run0_eq

private def box27034_12_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram146_run0 0 0 4 6 (-117589355706549) false).map Grid.toRows)
private def box27034_12_gram146_left : Option (Grid 12) := box27034_12_gram146_leftRows.map Grid.ofRows
private theorem box27034_12_gram146_left_eq : splitChild? row27034Orientation.signs box27034_12_gram146_run0 0 0 4 6 (-117589355706549) false = box27034_12_gram146_left := by decide +kernel

private def box27034_12_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram146_run0 0 0 4 6 (-117589355706549) true).map Grid.toRows)
private def box27034_12_gram146_right : Option (Grid 12) := box27034_12_gram146_rightRows.map Grid.ofRows
private theorem box27034_12_gram146_right_eq : splitChild? row27034Orientation.signs box27034_12_gram146_run0 0 0 4 6 (-117589355706549) true = box27034_12_gram146_right := by decide +kernel

private def box27034_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram146_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_12_gram147_run0 : Option (Grid 12) := box27034_12_gram147_run0Rows.map Grid.ofRows
private theorem box27034_12_gram147_run0_eq : (box27034_12_gram146_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_12_gram147_run0 := by decide +kernel

private theorem box27034_12_gram147_run : box27034_12_gram146_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_12_gram147_run0 :=
  box27034_12_gram147_run0_eq

private def box27034_12_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram147_run0 0 0 0 11 (68557402938539) false).map Grid.toRows)
private def box27034_12_gram147_left : Option (Grid 12) := box27034_12_gram147_leftRows.map Grid.ofRows
private theorem box27034_12_gram147_left_eq : splitChild? row27034Orientation.signs box27034_12_gram147_run0 0 0 0 11 (68557402938539) false = box27034_12_gram147_left := by decide +kernel

private def box27034_12_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram147_run0 0 0 0 11 (68557402938539) true).map Grid.toRows)
private def box27034_12_gram147_right : Option (Grid 12) := box27034_12_gram147_rightRows.map Grid.ofRows
private theorem box27034_12_gram147_right_eq : splitChild? row27034Orientation.signs box27034_12_gram147_run0 0 0 0 11 (68557402938539) true = box27034_12_gram147_right := by decide +kernel

private def box27034_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram147_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_12_gram148_run0 : Option (Grid 12) := box27034_12_gram148_run0Rows.map Grid.ofRows
private theorem box27034_12_gram148_run0_eq : (box27034_12_gram147_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_12_gram148_run0 := by decide +kernel

private theorem box27034_12_gram148_run : box27034_12_gram147_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_12_gram148_run0 :=
  box27034_12_gram148_run0_eq

private def box27034_12_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram148_run0 0 0 0 6 (72088758595503) false).map Grid.toRows)
private def box27034_12_gram148_left : Option (Grid 12) := box27034_12_gram148_leftRows.map Grid.ofRows
private theorem box27034_12_gram148_left_eq : splitChild? row27034Orientation.signs box27034_12_gram148_run0 0 0 0 6 (72088758595503) false = box27034_12_gram148_left := by decide +kernel

private def box27034_12_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram148_run0 0 0 0 6 (72088758595503) true).map Grid.toRows)
private def box27034_12_gram148_right : Option (Grid 12) := box27034_12_gram148_rightRows.map Grid.ofRows
private theorem box27034_12_gram148_right_eq : splitChild? row27034Orientation.signs box27034_12_gram148_run0 0 0 0 6 (72088758595503) true = box27034_12_gram148_right := by decide +kernel

private def box27034_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram148_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_12_gram149_run0 : Option (Grid 12) := box27034_12_gram149_run0Rows.map Grid.ofRows
private theorem box27034_12_gram149_run0_eq : (box27034_12_gram148_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_12_gram149_run0 := by decide +kernel

private theorem box27034_12_gram149_run : box27034_12_gram148_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_12_gram149_run0 :=
  box27034_12_gram149_run0_eq

private def box27034_12_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram149_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram149_left : Option (Grid 12) := box27034_12_gram149_leftRows.map Grid.ofRows
private theorem box27034_12_gram149_left_eq : splitChild? row27034Orientation.signs box27034_12_gram149_run0 0 0 4 6 (-163089952817595) false = box27034_12_gram149_left := by decide +kernel

private def box27034_12_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram149_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram149_right : Option (Grid 12) := box27034_12_gram149_rightRows.map Grid.ofRows
private theorem box27034_12_gram149_right_eq : splitChild? row27034Orientation.signs box27034_12_gram149_run0 0 0 4 6 (-163089952817595) true = box27034_12_gram149_right := by decide +kernel

private def box27034_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram149_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_12_gram150_run0 : Option (Grid 12) := box27034_12_gram150_run0Rows.map Grid.ofRows
private theorem box27034_12_gram150_run0_eq : (box27034_12_gram149_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_12_gram150_run0 := by decide +kernel

private theorem box27034_12_gram150_run : box27034_12_gram149_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_12_gram150_run0 :=
  box27034_12_gram150_run0_eq

def box27034_12_gram150 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_12_gram150_checked : box27034_12_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram149_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram150_run (by decide +kernel)

private def box27034_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram149_right.bind (run row27034Orientation.signs 9 0x109690b460b4b964b46064b9b49664b0b460))).map Grid.toRows)
private def box27034_12_gram151_run0 : Option (Grid 12) := box27034_12_gram151_run0Rows.map Grid.ofRows
private theorem box27034_12_gram151_run0_eq : (box27034_12_gram149_right.bind (run row27034Orientation.signs 9 0x109690b460b4b964b46064b9b49664b0b460)) = box27034_12_gram151_run0 := by decide +kernel

private theorem box27034_12_gram151_run : box27034_12_gram149_right.bind (run row27034Orientation.signs 9 0x109690b460b4b964b46064b9b49664b0b460) = box27034_12_gram151_run0 :=
  box27034_12_gram151_run0_eq

def box27034_12_gram151 : Tree 12 := .close 9 0x109690b460b4b964b46064b9b49664b0b460
private theorem box27034_12_gram151_checked : box27034_12_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram149_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram151_run (by decide +kernel)

def box27034_12_gram149 : Tree 12 := .split 1 0x90b6 4 6 (-163089952817595) box27034_12_gram150 box27034_12_gram151
private theorem box27034_12_gram149_checked : box27034_12_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram148_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram149_run box27034_12_gram149_left_eq box27034_12_gram149_right_eq box27034_12_gram150_checked box27034_12_gram151_checked

private theorem box27034_12_gram152_run : box27034_12_gram148_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram148_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram148_right

private def box27034_12_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram148_right 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram152_left : Option (Grid 12) := box27034_12_gram152_leftRows.map Grid.ofRows
private theorem box27034_12_gram152_left_eq : splitChild? row27034Orientation.signs box27034_12_gram148_right 0 0 4 6 (-163089952817595) false = box27034_12_gram152_left := by decide +kernel

private def box27034_12_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram148_right 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram152_right : Option (Grid 12) := box27034_12_gram152_rightRows.map Grid.ofRows
private theorem box27034_12_gram152_right_eq : splitChild? row27034Orientation.signs box27034_12_gram148_right 0 0 4 6 (-163089952817595) true = box27034_12_gram152_right := by decide +kernel

private def box27034_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram152_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_12_gram153_run0 : Option (Grid 12) := box27034_12_gram153_run0Rows.map Grid.ofRows
private theorem box27034_12_gram153_run0_eq : (box27034_12_gram152_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_12_gram153_run0 := by decide +kernel

private theorem box27034_12_gram153_run : box27034_12_gram152_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_12_gram153_run0 :=
  box27034_12_gram153_run0_eq

private def box27034_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram153_run0 0 0 0 11 (45218545106856) false).map Grid.toRows)
private def box27034_12_gram153_left : Option (Grid 12) := box27034_12_gram153_leftRows.map Grid.ofRows
private theorem box27034_12_gram153_left_eq : splitChild? row27034Orientation.signs box27034_12_gram153_run0 0 0 0 11 (45218545106856) false = box27034_12_gram153_left := by decide +kernel

private def box27034_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram153_run0 0 0 0 11 (45218545106856) true).map Grid.toRows)
private def box27034_12_gram153_right : Option (Grid 12) := box27034_12_gram153_rightRows.map Grid.ofRows
private theorem box27034_12_gram153_right_eq : splitChild? row27034Orientation.signs box27034_12_gram153_run0 0 0 0 11 (45218545106856) true = box27034_12_gram153_right := by decide +kernel

private theorem box27034_12_gram154_run : box27034_12_gram153_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram153_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram153_left

private def box27034_12_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram153_left 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27034_12_gram154_left : Option (Grid 12) := box27034_12_gram154_leftRows.map Grid.ofRows
private theorem box27034_12_gram154_left_eq : splitChild? row27034Orientation.signs box27034_12_gram153_left 0 0 0 6 (94839057151026) false = box27034_12_gram154_left := by decide +kernel

private def box27034_12_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram153_left 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27034_12_gram154_right : Option (Grid 12) := box27034_12_gram154_rightRows.map Grid.ofRows
private theorem box27034_12_gram154_right_eq : splitChild? row27034Orientation.signs box27034_12_gram153_left 0 0 0 6 (94839057151026) true = box27034_12_gram154_right := by decide +kernel

private def box27034_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram154_left.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_12_gram155_run0 : Option (Grid 12) := box27034_12_gram155_run0Rows.map Grid.ofRows
private theorem box27034_12_gram155_run0_eq : (box27034_12_gram154_left.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_12_gram155_run0 := by decide +kernel

private theorem box27034_12_gram155_run : box27034_12_gram154_left.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_12_gram155_run0 :=
  box27034_12_gram155_run0_eq

private def box27034_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram155_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram155_left : Option (Grid 12) := box27034_12_gram155_leftRows.map Grid.ofRows
private theorem box27034_12_gram155_left_eq : splitChild? row27034Orientation.signs box27034_12_gram155_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram155_left := by decide +kernel

private def box27034_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram155_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram155_right : Option (Grid 12) := box27034_12_gram155_rightRows.map Grid.ofRows
private theorem box27034_12_gram155_right_eq : splitChild? row27034Orientation.signs box27034_12_gram155_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram155_right := by decide +kernel

private def box27034_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram155_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b496))).map Grid.toRows)
private def box27034_12_gram156_run0 : Option (Grid 12) := box27034_12_gram156_run0Rows.map Grid.ofRows
private theorem box27034_12_gram156_run0_eq : (box27034_12_gram155_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b496)) = box27034_12_gram156_run0 := by decide +kernel

private theorem box27034_12_gram156_run : box27034_12_gram155_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b496) = box27034_12_gram156_run0 :=
  box27034_12_gram156_run0_eq

def box27034_12_gram156 : Tree 12 := .close 5 0x429692b4b96442b0b496
private theorem box27034_12_gram156_checked : box27034_12_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram155_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram156_run (by decide +kernel)

private def box27034_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram155_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_12_gram157_run0 : Option (Grid 12) := box27034_12_gram157_run0Rows.map Grid.ofRows
private theorem box27034_12_gram157_run0_eq : (box27034_12_gram155_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_12_gram157_run0 := by decide +kernel

private theorem box27034_12_gram157_run : box27034_12_gram155_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_12_gram157_run0 :=
  box27034_12_gram157_run0_eq

def box27034_12_gram157 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_12_gram157_checked : box27034_12_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram155_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram157_run (by decide +kernel)

def box27034_12_gram155 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-185840251373118) box27034_12_gram156 box27034_12_gram157
private theorem box27034_12_gram155_checked : box27034_12_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram154_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram155_run box27034_12_gram155_left_eq box27034_12_gram155_right_eq box27034_12_gram156_checked box27034_12_gram157_checked

private def box27034_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram154_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_12_gram158_run0 : Option (Grid 12) := box27034_12_gram158_run0Rows.map Grid.ofRows
private theorem box27034_12_gram158_run0_eq : (box27034_12_gram154_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_12_gram158_run0 := by decide +kernel

private theorem box27034_12_gram158_run : box27034_12_gram154_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_12_gram158_run0 :=
  box27034_12_gram158_run0_eq

private def box27034_12_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram158_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram158_left : Option (Grid 12) := box27034_12_gram158_leftRows.map Grid.ofRows
private theorem box27034_12_gram158_left_eq : splitChild? row27034Orientation.signs box27034_12_gram158_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram158_left := by decide +kernel

private def box27034_12_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram158_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram158_right : Option (Grid 12) := box27034_12_gram158_rightRows.map Grid.ofRows
private theorem box27034_12_gram158_right_eq : splitChild? row27034Orientation.signs box27034_12_gram158_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram158_right := by decide +kernel

private def box27034_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram158_left.bind (run row27034Orientation.signs 12 0x60949064906292b090b4b9649063b49663949364b4606340))).map Grid.toRows)
private def box27034_12_gram159_run0 : Option (Grid 12) := box27034_12_gram159_run0Rows.map Grid.ofRows
private theorem box27034_12_gram159_run0_eq : (box27034_12_gram158_left.bind (run row27034Orientation.signs 12 0x60949064906292b090b4b9649063b49663949364b4606340)) = box27034_12_gram159_run0 := by decide +kernel

private theorem box27034_12_gram159_run : box27034_12_gram158_left.bind (run row27034Orientation.signs 12 0x60949064906292b090b4b9649063b49663949364b4606340) = box27034_12_gram159_run0 :=
  box27034_12_gram159_run0_eq

def box27034_12_gram159 : Tree 12 := .close 12 0x60949064906292b090b4b9649063b49663949364b4606340
private theorem box27034_12_gram159_checked : box27034_12_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram158_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram159_run (by decide +kernel)

private def box27034_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram158_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460))).map Grid.toRows)
private def box27034_12_gram160_run0 : Option (Grid 12) := box27034_12_gram160_run0Rows.map Grid.ofRows
private theorem box27034_12_gram160_run0_eq : (box27034_12_gram158_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460)) = box27034_12_gram160_run0 := by decide +kernel

private theorem box27034_12_gram160_run : box27034_12_gram158_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460) = box27034_12_gram160_run0 :=
  box27034_12_gram160_run0_eq

def box27034_12_gram160 : Tree 12 := .close 5 0xb92092b690b4b964b460
private theorem box27034_12_gram160_checked : box27034_12_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram158_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram160_run (by decide +kernel)

def box27034_12_gram158 : Tree 12 := .split 2 0x90b6b260 4 6 (-185840251373118) box27034_12_gram159 box27034_12_gram160
private theorem box27034_12_gram158_checked : box27034_12_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram154_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram158_run box27034_12_gram158_left_eq box27034_12_gram158_right_eq box27034_12_gram159_checked box27034_12_gram160_checked

def box27034_12_gram154 : Tree 12 := .split 0 0x0 0 6 (94839057151026) box27034_12_gram155 box27034_12_gram158
private theorem box27034_12_gram154_checked : box27034_12_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram153_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram154_run box27034_12_gram154_left_eq box27034_12_gram154_right_eq box27034_12_gram155_checked box27034_12_gram158_checked

private theorem box27034_12_gram161_run : box27034_12_gram153_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram153_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram153_right

private def box27034_12_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram153_right 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27034_12_gram161_left : Option (Grid 12) := box27034_12_gram161_leftRows.map Grid.ofRows
private theorem box27034_12_gram161_left_eq : splitChild? row27034Orientation.signs box27034_12_gram153_right 0 0 0 6 (94839057151026) false = box27034_12_gram161_left := by decide +kernel

private def box27034_12_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram153_right 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27034_12_gram161_right : Option (Grid 12) := box27034_12_gram161_rightRows.map Grid.ofRows
private theorem box27034_12_gram161_right_eq : splitChild? row27034Orientation.signs box27034_12_gram153_right 0 0 0 6 (94839057151026) true = box27034_12_gram161_right := by decide +kernel

private def box27034_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram161_left.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_12_gram162_run0 : Option (Grid 12) := box27034_12_gram162_run0Rows.map Grid.ofRows
private theorem box27034_12_gram162_run0_eq : (box27034_12_gram161_left.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_12_gram162_run0 := by decide +kernel

private theorem box27034_12_gram162_run : box27034_12_gram161_left.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_12_gram162_run0 :=
  box27034_12_gram162_run0_eq

private def box27034_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram162_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram162_left : Option (Grid 12) := box27034_12_gram162_leftRows.map Grid.ofRows
private theorem box27034_12_gram162_left_eq : splitChild? row27034Orientation.signs box27034_12_gram162_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram162_left := by decide +kernel

private def box27034_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram162_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram162_right : Option (Grid 12) := box27034_12_gram162_rightRows.map Grid.ofRows
private theorem box27034_12_gram162_right_eq : splitChild? row27034Orientation.signs box27034_12_gram162_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram162_right := by decide +kernel

private def box27034_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram162_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496))).map Grid.toRows)
private def box27034_12_gram163_run0 : Option (Grid 12) := box27034_12_gram163_run0Rows.map Grid.ofRows
private theorem box27034_12_gram163_run0_eq : (box27034_12_gram162_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496)) = box27034_12_gram163_run0 := by decide +kernel

private theorem box27034_12_gram163_run : box27034_12_gram162_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496) = box27034_12_gram163_run0 :=
  box27034_12_gram163_run0_eq

def box27034_12_gram163 : Tree 12 := .close 6 0x209692b490b4b96442b0b496
private theorem box27034_12_gram163_checked : box27034_12_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram162_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram163_run (by decide +kernel)

private def box27034_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram162_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_12_gram164_run0 : Option (Grid 12) := box27034_12_gram164_run0Rows.map Grid.ofRows
private theorem box27034_12_gram164_run0_eq : (box27034_12_gram162_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_12_gram164_run0 := by decide +kernel

private theorem box27034_12_gram164_run : box27034_12_gram162_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_12_gram164_run0 :=
  box27034_12_gram164_run0_eq

def box27034_12_gram164 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_12_gram164_checked : box27034_12_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram162_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram164_run (by decide +kernel)

def box27034_12_gram162 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-185840251373118) box27034_12_gram163 box27034_12_gram164
private theorem box27034_12_gram162_checked : box27034_12_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram161_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram162_run box27034_12_gram162_left_eq box27034_12_gram162_right_eq box27034_12_gram163_checked box27034_12_gram164_checked

private def box27034_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram161_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_12_gram165_run0 : Option (Grid 12) := box27034_12_gram165_run0Rows.map Grid.ofRows
private theorem box27034_12_gram165_run0_eq : (box27034_12_gram161_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_12_gram165_run0 := by decide +kernel

private theorem box27034_12_gram165_run : box27034_12_gram161_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_12_gram165_run0 :=
  box27034_12_gram165_run0_eq

private def box27034_12_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram165_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram165_left : Option (Grid 12) := box27034_12_gram165_leftRows.map Grid.ofRows
private theorem box27034_12_gram165_left_eq : splitChild? row27034Orientation.signs box27034_12_gram165_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram165_left := by decide +kernel

private def box27034_12_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram165_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram165_right : Option (Grid 12) := box27034_12_gram165_rightRows.map Grid.ofRows
private theorem box27034_12_gram165_right_eq : splitChild? row27034Orientation.signs box27034_12_gram165_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram165_right := by decide +kernel

private def box27034_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram165_left.bind (run row27034Orientation.signs 7 0x6094906292b090b4b964b496b460))).map Grid.toRows)
private def box27034_12_gram166_run0 : Option (Grid 12) := box27034_12_gram166_run0Rows.map Grid.ofRows
private theorem box27034_12_gram166_run0_eq : (box27034_12_gram165_left.bind (run row27034Orientation.signs 7 0x6094906292b090b4b964b496b460)) = box27034_12_gram166_run0 := by decide +kernel

private theorem box27034_12_gram166_run : box27034_12_gram165_left.bind (run row27034Orientation.signs 7 0x6094906292b090b4b964b496b460) = box27034_12_gram166_run0 :=
  box27034_12_gram166_run0_eq

def box27034_12_gram166 : Tree 12 := .close 7 0x6094906292b090b4b964b496b460
private theorem box27034_12_gram166_checked : box27034_12_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram165_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram166_run (by decide +kernel)

private def box27034_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram165_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_12_gram167_run0 : Option (Grid 12) := box27034_12_gram167_run0Rows.map Grid.ofRows
private theorem box27034_12_gram167_run0_eq : (box27034_12_gram165_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_12_gram167_run0 := by decide +kernel

private theorem box27034_12_gram167_run : box27034_12_gram165_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_12_gram167_run0 :=
  box27034_12_gram167_run0_eq

def box27034_12_gram167 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_12_gram167_checked : box27034_12_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram165_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram167_run (by decide +kernel)

def box27034_12_gram165 : Tree 12 := .split 2 0x90b6b260 4 6 (-185840251373118) box27034_12_gram166 box27034_12_gram167
private theorem box27034_12_gram165_checked : box27034_12_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram161_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram165_run box27034_12_gram165_left_eq box27034_12_gram165_right_eq box27034_12_gram166_checked box27034_12_gram167_checked

def box27034_12_gram161 : Tree 12 := .split 0 0x0 0 6 (94839057151026) box27034_12_gram162 box27034_12_gram165
private theorem box27034_12_gram161_checked : box27034_12_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram153_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram161_run box27034_12_gram161_left_eq box27034_12_gram161_right_eq box27034_12_gram162_checked box27034_12_gram165_checked

def box27034_12_gram153 : Tree 12 := .split 1 0xb496 0 11 (45218545106856) box27034_12_gram154 box27034_12_gram161
private theorem box27034_12_gram153_checked : box27034_12_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram152_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram153_run box27034_12_gram153_left_eq box27034_12_gram153_right_eq box27034_12_gram154_checked box27034_12_gram161_checked

private theorem box27034_12_gram168_run : box27034_12_gram152_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram152_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram152_right

private def box27034_12_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram152_right 0 0 0 11 (45218545106856) false).map Grid.toRows)
private def box27034_12_gram168_left : Option (Grid 12) := box27034_12_gram168_leftRows.map Grid.ofRows
private theorem box27034_12_gram168_left_eq : splitChild? row27034Orientation.signs box27034_12_gram152_right 0 0 0 11 (45218545106856) false = box27034_12_gram168_left := by decide +kernel

private def box27034_12_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram152_right 0 0 0 11 (45218545106856) true).map Grid.toRows)
private def box27034_12_gram168_right : Option (Grid 12) := box27034_12_gram168_rightRows.map Grid.ofRows
private theorem box27034_12_gram168_right_eq : splitChild? row27034Orientation.signs box27034_12_gram152_right 0 0 0 11 (45218545106856) true = box27034_12_gram168_right := by decide +kernel

private def box27034_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram168_left.bind (run row27034Orientation.signs 8 0x936463406310614061b0b340b140b460))).map Grid.toRows)
private def box27034_12_gram169_run0 : Option (Grid 12) := box27034_12_gram169_run0Rows.map Grid.ofRows
private theorem box27034_12_gram169_run0_eq : (box27034_12_gram168_left.bind (run row27034Orientation.signs 8 0x936463406310614061b0b340b140b460)) = box27034_12_gram169_run0 := by decide +kernel

private theorem box27034_12_gram169_run : box27034_12_gram168_left.bind (run row27034Orientation.signs 8 0x936463406310614061b0b340b140b460) = box27034_12_gram169_run0 :=
  box27034_12_gram169_run0_eq

private def box27034_12_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram169_run0 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27034_12_gram169_left : Option (Grid 12) := box27034_12_gram169_leftRows.map Grid.ofRows
private theorem box27034_12_gram169_left_eq : splitChild? row27034Orientation.signs box27034_12_gram169_run0 0 0 0 6 (94839057151026) false = box27034_12_gram169_left := by decide +kernel

private def box27034_12_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram169_run0 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27034_12_gram169_right : Option (Grid 12) := box27034_12_gram169_rightRows.map Grid.ofRows
private theorem box27034_12_gram169_right_eq : splitChild? row27034Orientation.signs box27034_12_gram169_run0 0 0 0 6 (94839057151026) true = box27034_12_gram169_right := by decide +kernel

private def box27034_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram169_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340))).map Grid.toRows)
private def box27034_12_gram170_run0 : Option (Grid 12) := box27034_12_gram170_run0Rows.map Grid.ofRows
private theorem box27034_12_gram170_run0_eq : (box27034_12_gram169_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340)) = box27034_12_gram170_run0 := by decide +kernel

private theorem box27034_12_gram170_run : box27034_12_gram169_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340) = box27034_12_gram170_run0 :=
  box27034_12_gram170_run0_eq

def box27034_12_gram170 : Tree 12 := .close 8 0x6420429692b3b96342b032b0b2606340
private theorem box27034_12_gram170_checked : box27034_12_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram169_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram170_run (by decide +kernel)

private def box27034_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram169_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340))).map Grid.toRows)
private def box27034_12_gram171_run0 : Option (Grid 12) := box27034_12_gram171_run0Rows.map Grid.ofRows
private theorem box27034_12_gram171_run0_eq : (box27034_12_gram169_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340)) = box27034_12_gram171_run0 := by decide +kernel

private theorem box27034_12_gram171_run : box27034_12_gram169_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340) = box27034_12_gram171_run0 :=
  box27034_12_gram171_run0_eq

def box27034_12_gram171 : Tree 12 := .close 7 0x429692b3b96342b032b0b2606340
private theorem box27034_12_gram171_checked : box27034_12_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram169_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram171_run (by decide +kernel)

def box27034_12_gram169 : Tree 12 := .split 8 0x936463406310614061b0b340b140b460 0 6 (94839057151026) box27034_12_gram170 box27034_12_gram171
private theorem box27034_12_gram169_checked : box27034_12_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram168_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram169_run box27034_12_gram169_left_eq box27034_12_gram169_right_eq box27034_12_gram170_checked box27034_12_gram171_checked

private def box27034_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram168_right.bind (run row27034Orientation.signs 21 0xb420b496429692b3b940906292b3b9639043936463406310614032b061b0b3403240b14042b0b460b260))).map Grid.toRows)
private def box27034_12_gram172_run0 : Option (Grid 12) := box27034_12_gram172_run0Rows.map Grid.ofRows
private theorem box27034_12_gram172_run0_eq : (box27034_12_gram168_right.bind (run row27034Orientation.signs 21 0xb420b496429692b3b940906292b3b9639043936463406310614032b061b0b3403240b14042b0b460b260)) = box27034_12_gram172_run0 := by decide +kernel

private theorem box27034_12_gram172_run : box27034_12_gram168_right.bind (run row27034Orientation.signs 21 0xb420b496429692b3b940906292b3b9639043936463406310614032b061b0b3403240b14042b0b460b260) = box27034_12_gram172_run0 :=
  box27034_12_gram172_run0_eq

def box27034_12_gram172 : Tree 12 := .close 21 0xb420b496429692b3b940906292b3b9639043936463406310614032b061b0b3403240b14042b0b460b260
private theorem box27034_12_gram172_checked : box27034_12_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram168_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram172_run (by decide +kernel)

def box27034_12_gram168 : Tree 12 := .split 0 0x0 0 11 (45218545106856) box27034_12_gram169 box27034_12_gram172
private theorem box27034_12_gram168_checked : box27034_12_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram152_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram168_run box27034_12_gram168_left_eq box27034_12_gram168_right_eq box27034_12_gram169_checked box27034_12_gram172_checked

def box27034_12_gram152 : Tree 12 := .split 0 0x0 4 6 (-163089952817595) box27034_12_gram153 box27034_12_gram168
private theorem box27034_12_gram152_checked : box27034_12_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram148_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram152_run box27034_12_gram152_left_eq box27034_12_gram152_right_eq box27034_12_gram153_checked box27034_12_gram168_checked

def box27034_12_gram148 : Tree 12 := .split 1 0xb410 0 6 (72088758595503) box27034_12_gram149 box27034_12_gram152
private theorem box27034_12_gram148_checked : box27034_12_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram147_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram148_run box27034_12_gram148_left_eq box27034_12_gram148_right_eq box27034_12_gram149_checked box27034_12_gram152_checked

private theorem box27034_12_gram173_run : box27034_12_gram147_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram147_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram147_right

private def box27034_12_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram147_right 0 0 0 6 (72088758595503) false).map Grid.toRows)
private def box27034_12_gram173_left : Option (Grid 12) := box27034_12_gram173_leftRows.map Grid.ofRows
private theorem box27034_12_gram173_left_eq : splitChild? row27034Orientation.signs box27034_12_gram147_right 0 0 0 6 (72088758595503) false = box27034_12_gram173_left := by decide +kernel

private def box27034_12_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram147_right 0 0 0 6 (72088758595503) true).map Grid.toRows)
private def box27034_12_gram173_right : Option (Grid 12) := box27034_12_gram173_rightRows.map Grid.ofRows
private theorem box27034_12_gram173_right_eq : splitChild? row27034Orientation.signs box27034_12_gram147_right 0 0 0 6 (72088758595503) true = box27034_12_gram173_right := by decide +kernel

private theorem box27034_12_gram174_run : box27034_12_gram173_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram173_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram173_left

private def box27034_12_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram173_left 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram174_left : Option (Grid 12) := box27034_12_gram174_leftRows.map Grid.ofRows
private theorem box27034_12_gram174_left_eq : splitChild? row27034Orientation.signs box27034_12_gram173_left 0 0 4 6 (-163089952817595) false = box27034_12_gram174_left := by decide +kernel

private def box27034_12_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram173_left 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram174_right : Option (Grid 12) := box27034_12_gram174_rightRows.map Grid.ofRows
private theorem box27034_12_gram174_right_eq : splitChild? row27034Orientation.signs box27034_12_gram173_left 0 0 4 6 (-163089952817595) true = box27034_12_gram174_right := by decide +kernel

private def box27034_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram174_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_12_gram175_run0 : Option (Grid 12) := box27034_12_gram175_run0Rows.map Grid.ofRows
private theorem box27034_12_gram175_run0_eq : (box27034_12_gram174_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_12_gram175_run0 := by decide +kernel

private theorem box27034_12_gram175_run : box27034_12_gram174_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_12_gram175_run0 :=
  box27034_12_gram175_run0_eq

private def box27034_12_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram175_run0 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram175_left : Option (Grid 12) := box27034_12_gram175_leftRows.map Grid.ofRows
private theorem box27034_12_gram175_left_eq : splitChild? row27034Orientation.signs box27034_12_gram175_run0 0 0 0 11 (91896260770222) false = box27034_12_gram175_left := by decide +kernel

private def box27034_12_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram175_run0 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram175_right : Option (Grid 12) := box27034_12_gram175_rightRows.map Grid.ofRows
private theorem box27034_12_gram175_right_eq : splitChild? row27034Orientation.signs box27034_12_gram175_run0 0 0 0 11 (91896260770222) true = box27034_12_gram175_right := by decide +kernel

private def box27034_12_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram175_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_12_gram176_run0 : Option (Grid 12) := box27034_12_gram176_run0Rows.map Grid.ofRows
private theorem box27034_12_gram176_run0_eq : (box27034_12_gram175_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_12_gram176_run0 := by decide +kernel

private theorem box27034_12_gram176_run : box27034_12_gram175_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_12_gram176_run0 :=
  box27034_12_gram176_run0_eq

private def box27034_12_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram176_run0 0 0 0 6 (49338460039980) false).map Grid.toRows)
private def box27034_12_gram176_left : Option (Grid 12) := box27034_12_gram176_leftRows.map Grid.ofRows
private theorem box27034_12_gram176_left_eq : splitChild? row27034Orientation.signs box27034_12_gram176_run0 0 0 0 6 (49338460039980) false = box27034_12_gram176_left := by decide +kernel

private def box27034_12_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram176_run0 0 0 0 6 (49338460039980) true).map Grid.toRows)
private def box27034_12_gram176_right : Option (Grid 12) := box27034_12_gram176_rightRows.map Grid.ofRows
private theorem box27034_12_gram176_right_eq : splitChild? row27034Orientation.signs box27034_12_gram176_run0 0 0 0 6 (49338460039980) true = box27034_12_gram176_right := by decide +kernel

private def box27034_12_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram176_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_12_gram177_run0 : Option (Grid 12) := box27034_12_gram177_run0Rows.map Grid.ofRows
private theorem box27034_12_gram177_run0_eq : (box27034_12_gram176_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_12_gram177_run0 := by decide +kernel

private theorem box27034_12_gram177_run : box27034_12_gram176_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_12_gram177_run0 :=
  box27034_12_gram177_run0_eq

def box27034_12_gram177 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_12_gram177_checked : box27034_12_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram176_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram177_run (by decide +kernel)

private def box27034_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram176_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_12_gram178_run0 : Option (Grid 12) := box27034_12_gram178_run0Rows.map Grid.ofRows
private theorem box27034_12_gram178_run0_eq : (box27034_12_gram176_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460)) = box27034_12_gram178_run0 := by decide +kernel

private theorem box27034_12_gram178_run : box27034_12_gram176_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460) = box27034_12_gram178_run0 :=
  box27034_12_gram178_run0_eq

def box27034_12_gram178 : Tree 12 := .close 6 0xb46064b9b496b96464b0b460
private theorem box27034_12_gram178_checked : box27034_12_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram176_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram178_run (by decide +kernel)

def box27034_12_gram176 : Tree 12 := .split 1 0xb410 0 6 (49338460039980) box27034_12_gram177 box27034_12_gram178
private theorem box27034_12_gram176_checked : box27034_12_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram175_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram176_run box27034_12_gram176_left_eq box27034_12_gram176_right_eq box27034_12_gram177_checked box27034_12_gram178_checked

private def box27034_12_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram175_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_12_gram179_run0 : Option (Grid 12) := box27034_12_gram179_run0Rows.map Grid.ofRows
private theorem box27034_12_gram179_run0_eq : (box27034_12_gram175_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_12_gram179_run0 := by decide +kernel

private theorem box27034_12_gram179_run : box27034_12_gram175_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_12_gram179_run0 :=
  box27034_12_gram179_run0_eq

private def box27034_12_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram179_run0 0 0 0 6 (49338460039980) false).map Grid.toRows)
private def box27034_12_gram179_left : Option (Grid 12) := box27034_12_gram179_leftRows.map Grid.ofRows
private theorem box27034_12_gram179_left_eq : splitChild? row27034Orientation.signs box27034_12_gram179_run0 0 0 0 6 (49338460039980) false = box27034_12_gram179_left := by decide +kernel

private def box27034_12_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram179_run0 0 0 0 6 (49338460039980) true).map Grid.toRows)
private def box27034_12_gram179_right : Option (Grid 12) := box27034_12_gram179_rightRows.map Grid.ofRows
private theorem box27034_12_gram179_right_eq : splitChild? row27034Orientation.signs box27034_12_gram179_run0 0 0 0 6 (49338460039980) true = box27034_12_gram179_right := by decide +kernel

private theorem box27034_12_gram180_run : box27034_12_gram179_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram179_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram179_left

private def box27034_12_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram179_left 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram180_left : Option (Grid 12) := box27034_12_gram180_leftRows.map Grid.ofRows
private theorem box27034_12_gram180_left_eq : splitChild? row27034Orientation.signs box27034_12_gram179_left 0 0 4 6 (-185840251373118) false = box27034_12_gram180_left := by decide +kernel

private def box27034_12_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram179_left 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram180_right : Option (Grid 12) := box27034_12_gram180_rightRows.map Grid.ofRows
private theorem box27034_12_gram180_right_eq : splitChild? row27034Orientation.signs box27034_12_gram179_left 0 0 4 6 (-185840251373118) true = box27034_12_gram180_right := by decide +kernel

private def box27034_12_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram180_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_12_gram181_run0 : Option (Grid 12) := box27034_12_gram181_run0Rows.map Grid.ofRows
private theorem box27034_12_gram181_run0_eq : (box27034_12_gram180_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_12_gram181_run0 := by decide +kernel

private theorem box27034_12_gram181_run : box27034_12_gram180_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_12_gram181_run0 :=
  box27034_12_gram181_run0_eq

def box27034_12_gram181 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_12_gram181_checked : box27034_12_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram180_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram181_run (by decide +kernel)

private def box27034_12_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram180_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_12_gram182_run0 : Option (Grid 12) := box27034_12_gram182_run0Rows.map Grid.ofRows
private theorem box27034_12_gram182_run0_eq : (box27034_12_gram180_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_12_gram182_run0 := by decide +kernel

private theorem box27034_12_gram182_run : box27034_12_gram180_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_12_gram182_run0 :=
  box27034_12_gram182_run0_eq

def box27034_12_gram182 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_12_gram182_checked : box27034_12_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram180_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram182_run (by decide +kernel)

def box27034_12_gram180 : Tree 12 := .split 0 0x0 4 6 (-185840251373118) box27034_12_gram181 box27034_12_gram182
private theorem box27034_12_gram180_checked : box27034_12_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram179_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram180_run box27034_12_gram180_left_eq box27034_12_gram180_right_eq box27034_12_gram181_checked box27034_12_gram182_checked

private theorem box27034_12_gram183_run : box27034_12_gram179_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram179_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram179_right

private def box27034_12_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram179_right 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram183_left : Option (Grid 12) := box27034_12_gram183_leftRows.map Grid.ofRows
private theorem box27034_12_gram183_left_eq : splitChild? row27034Orientation.signs box27034_12_gram179_right 0 0 4 6 (-185840251373118) false = box27034_12_gram183_left := by decide +kernel

private def box27034_12_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram179_right 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram183_right : Option (Grid 12) := box27034_12_gram183_rightRows.map Grid.ofRows
private theorem box27034_12_gram183_right_eq : splitChild? row27034Orientation.signs box27034_12_gram179_right 0 0 4 6 (-185840251373118) true = box27034_12_gram183_right := by decide +kernel

private def box27034_12_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram183_left.bind (run row27034Orientation.signs 3 0xb041b460b496))).map Grid.toRows)
private def box27034_12_gram184_run0 : Option (Grid 12) := box27034_12_gram184_run0Rows.map Grid.ofRows
private theorem box27034_12_gram184_run0_eq : (box27034_12_gram183_left.bind (run row27034Orientation.signs 3 0xb041b460b496)) = box27034_12_gram184_run0 := by decide +kernel

private theorem box27034_12_gram184_run : box27034_12_gram183_left.bind (run row27034Orientation.signs 3 0xb041b460b496) = box27034_12_gram184_run0 :=
  box27034_12_gram184_run0_eq

def box27034_12_gram184 : Tree 12 := .close 3 0xb041b460b496
private theorem box27034_12_gram184_checked : box27034_12_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram183_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram184_run (by decide +kernel)

private def box27034_12_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram183_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_12_gram185_run0 : Option (Grid 12) := box27034_12_gram185_run0Rows.map Grid.ofRows
private theorem box27034_12_gram185_run0_eq : (box27034_12_gram183_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_12_gram185_run0 := by decide +kernel

private theorem box27034_12_gram185_run : box27034_12_gram183_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_12_gram185_run0 :=
  box27034_12_gram185_run0_eq

def box27034_12_gram185 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_12_gram185_checked : box27034_12_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram183_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram185_run (by decide +kernel)

def box27034_12_gram183 : Tree 12 := .split 0 0x0 4 6 (-185840251373118) box27034_12_gram184 box27034_12_gram185
private theorem box27034_12_gram183_checked : box27034_12_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram179_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram183_run box27034_12_gram183_left_eq box27034_12_gram183_right_eq box27034_12_gram184_checked box27034_12_gram185_checked

def box27034_12_gram179 : Tree 12 := .split 1 0xb410 0 6 (49338460039980) box27034_12_gram180 box27034_12_gram183
private theorem box27034_12_gram179_checked : box27034_12_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram175_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram179_run box27034_12_gram179_left_eq box27034_12_gram179_right_eq box27034_12_gram180_checked box27034_12_gram183_checked

def box27034_12_gram175 : Tree 12 := .split 1 0xb496 0 11 (91896260770222) box27034_12_gram176 box27034_12_gram179
private theorem box27034_12_gram175_checked : box27034_12_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram174_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram175_run box27034_12_gram175_left_eq box27034_12_gram175_right_eq box27034_12_gram176_checked box27034_12_gram179_checked

private theorem box27034_12_gram186_run : box27034_12_gram174_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram174_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram174_right

private def box27034_12_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram174_right 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram186_left : Option (Grid 12) := box27034_12_gram186_leftRows.map Grid.ofRows
private theorem box27034_12_gram186_left_eq : splitChild? row27034Orientation.signs box27034_12_gram174_right 0 0 0 11 (91896260770222) false = box27034_12_gram186_left := by decide +kernel

private def box27034_12_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram174_right 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram186_right : Option (Grid 12) := box27034_12_gram186_rightRows.map Grid.ofRows
private theorem box27034_12_gram186_right_eq : splitChild? row27034Orientation.signs box27034_12_gram174_right 0 0 0 11 (91896260770222) true = box27034_12_gram186_right := by decide +kernel

private def box27034_12_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram186_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_12_gram187_run0 : Option (Grid 12) := box27034_12_gram187_run0Rows.map Grid.ofRows
private theorem box27034_12_gram187_run0_eq : (box27034_12_gram186_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_12_gram187_run0 := by decide +kernel

private theorem box27034_12_gram187_run : box27034_12_gram186_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_12_gram187_run0 :=
  box27034_12_gram187_run0_eq

private def box27034_12_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram187_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram187_left : Option (Grid 12) := box27034_12_gram187_leftRows.map Grid.ofRows
private theorem box27034_12_gram187_left_eq : splitChild? row27034Orientation.signs box27034_12_gram187_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram187_left := by decide +kernel

private def box27034_12_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram187_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram187_right : Option (Grid 12) := box27034_12_gram187_rightRows.map Grid.ofRows
private theorem box27034_12_gram187_right_eq : splitChild? row27034Orientation.signs box27034_12_gram187_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram187_right := by decide +kernel

private def box27034_12_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram187_left.bind (run row27034Orientation.signs 3 0x40b6b496b460))).map Grid.toRows)
private def box27034_12_gram188_run0 : Option (Grid 12) := box27034_12_gram188_run0Rows.map Grid.ofRows
private theorem box27034_12_gram188_run0_eq : (box27034_12_gram187_left.bind (run row27034Orientation.signs 3 0x40b6b496b460)) = box27034_12_gram188_run0 := by decide +kernel

private theorem box27034_12_gram188_run : box27034_12_gram187_left.bind (run row27034Orientation.signs 3 0x40b6b496b460) = box27034_12_gram188_run0 :=
  box27034_12_gram188_run0_eq

def box27034_12_gram188 : Tree 12 := .close 3 0x40b6b496b460
private theorem box27034_12_gram188_checked : box27034_12_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram187_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram188_run (by decide +kernel)

private def box27034_12_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram187_right.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_12_gram189_run0 : Option (Grid 12) := box27034_12_gram189_run0Rows.map Grid.ofRows
private theorem box27034_12_gram189_run0_eq : (box27034_12_gram187_right.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_12_gram189_run0 := by decide +kernel

private theorem box27034_12_gram189_run : box27034_12_gram187_right.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_12_gram189_run0 :=
  box27034_12_gram189_run0_eq

def box27034_12_gram189 : Tree 12 := .close 2 0xb064b460
private theorem box27034_12_gram189_checked : box27034_12_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram187_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram189_run (by decide +kernel)

def box27034_12_gram187 : Tree 12 := .split 1 0xb410 4 6 (-140339654262072) box27034_12_gram188 box27034_12_gram189
private theorem box27034_12_gram187_checked : box27034_12_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram186_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram187_run box27034_12_gram187_left_eq box27034_12_gram187_right_eq box27034_12_gram188_checked box27034_12_gram189_checked

private theorem box27034_12_gram190_run : box27034_12_gram186_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram186_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram186_right

private def box27034_12_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram186_right 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram190_left : Option (Grid 12) := box27034_12_gram190_leftRows.map Grid.ofRows
private theorem box27034_12_gram190_left_eq : splitChild? row27034Orientation.signs box27034_12_gram186_right 0 0 4 6 (-140339654262072) false = box27034_12_gram190_left := by decide +kernel

private def box27034_12_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram186_right 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram190_right : Option (Grid 12) := box27034_12_gram190_rightRows.map Grid.ofRows
private theorem box27034_12_gram190_right_eq : splitChild? row27034Orientation.signs box27034_12_gram186_right 0 0 4 6 (-140339654262072) true = box27034_12_gram190_right := by decide +kernel

private def box27034_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram190_left.bind (run row27034Orientation.signs 28 0x9064904364b0b460b41090b6b9649364b431b160614063106143631061436310614363106143631061436310614361b0b140b49663946340))).map Grid.toRows)
private def box27034_12_gram191_run0 : Option (Grid 12) := box27034_12_gram191_run0Rows.map Grid.ofRows
private theorem box27034_12_gram191_run0_eq : (box27034_12_gram190_left.bind (run row27034Orientation.signs 28 0x9064904364b0b460b41090b6b9649364b431b160614063106143631061436310614363106143631061436310614361b0b140b49663946340)) = box27034_12_gram191_run0 := by decide +kernel

private theorem box27034_12_gram191_run : box27034_12_gram190_left.bind (run row27034Orientation.signs 28 0x9064904364b0b460b41090b6b9649364b431b160614063106143631061436310614363106143631061436310614361b0b140b49663946340) = box27034_12_gram191_run0 :=
  box27034_12_gram191_run0_eq

def box27034_12_gram191 : Tree 12 := .close 28 0x9064904364b0b460b41090b6b9649364b431b160614063106143631061436310614363106143631061436310614361b0b140b49663946340
private theorem box27034_12_gram191_checked : box27034_12_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram190_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram191_run (by decide +kernel)

private def box27034_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram190_right.bind (run row27034Orientation.signs 13 0x60b4b064b463b351b16063406140631061436310614363406140))).map Grid.toRows)
private def box27034_12_gram192_run0 : Option (Grid 12) := box27034_12_gram192_run0Rows.map Grid.ofRows
private theorem box27034_12_gram192_run0_eq : (box27034_12_gram190_right.bind (run row27034Orientation.signs 13 0x60b4b064b463b351b16063406140631061436310614363406140)) = box27034_12_gram192_run0 := by decide +kernel

private theorem box27034_12_gram192_run : box27034_12_gram190_right.bind (run row27034Orientation.signs 13 0x60b4b064b463b351b16063406140631061436310614363406140) = box27034_12_gram192_run0 :=
  box27034_12_gram192_run0_eq

def box27034_12_gram192 : Tree 12 := .close 13 0x60b4b064b463b351b16063406140631061436310614363406140
private theorem box27034_12_gram192_checked : box27034_12_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram190_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram192_run (by decide +kernel)

def box27034_12_gram190 : Tree 12 := .split 0 0x0 4 6 (-140339654262072) box27034_12_gram191 box27034_12_gram192
private theorem box27034_12_gram190_checked : box27034_12_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram186_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram190_run box27034_12_gram190_left_eq box27034_12_gram190_right_eq box27034_12_gram191_checked box27034_12_gram192_checked

def box27034_12_gram186 : Tree 12 := .split 0 0x0 0 11 (91896260770222) box27034_12_gram187 box27034_12_gram190
private theorem box27034_12_gram186_checked : box27034_12_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram174_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram186_run box27034_12_gram186_left_eq box27034_12_gram186_right_eq box27034_12_gram187_checked box27034_12_gram190_checked

def box27034_12_gram174 : Tree 12 := .split 0 0x0 4 6 (-163089952817595) box27034_12_gram175 box27034_12_gram186
private theorem box27034_12_gram174_checked : box27034_12_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram173_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram174_run box27034_12_gram174_left_eq box27034_12_gram174_right_eq box27034_12_gram175_checked box27034_12_gram186_checked

private theorem box27034_12_gram193_run : box27034_12_gram173_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram173_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram173_right

private def box27034_12_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram173_right 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram193_left : Option (Grid 12) := box27034_12_gram193_leftRows.map Grid.ofRows
private theorem box27034_12_gram193_left_eq : splitChild? row27034Orientation.signs box27034_12_gram173_right 0 0 4 6 (-163089952817595) false = box27034_12_gram193_left := by decide +kernel

private def box27034_12_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram173_right 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram193_right : Option (Grid 12) := box27034_12_gram193_rightRows.map Grid.ofRows
private theorem box27034_12_gram193_right_eq : splitChild? row27034Orientation.signs box27034_12_gram173_right 0 0 4 6 (-163089952817595) true = box27034_12_gram193_right := by decide +kernel

private def box27034_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram193_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_12_gram194_run0 : Option (Grid 12) := box27034_12_gram194_run0Rows.map Grid.ofRows
private theorem box27034_12_gram194_run0_eq : (box27034_12_gram193_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_12_gram194_run0 := by decide +kernel

private theorem box27034_12_gram194_run : box27034_12_gram193_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_12_gram194_run0 :=
  box27034_12_gram194_run0_eq

private def box27034_12_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram194_run0 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram194_left : Option (Grid 12) := box27034_12_gram194_leftRows.map Grid.ofRows
private theorem box27034_12_gram194_left_eq : splitChild? row27034Orientation.signs box27034_12_gram194_run0 0 0 0 11 (91896260770222) false = box27034_12_gram194_left := by decide +kernel

private def box27034_12_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram194_run0 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram194_right : Option (Grid 12) := box27034_12_gram194_rightRows.map Grid.ofRows
private theorem box27034_12_gram194_right_eq : splitChild? row27034Orientation.signs box27034_12_gram194_run0 0 0 0 11 (91896260770222) true = box27034_12_gram194_right := by decide +kernel

private def box27034_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram194_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_12_gram195_run0 : Option (Grid 12) := box27034_12_gram195_run0Rows.map Grid.ofRows
private theorem box27034_12_gram195_run0_eq : (box27034_12_gram194_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_12_gram195_run0 := by decide +kernel

private theorem box27034_12_gram195_run : box27034_12_gram194_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_12_gram195_run0 :=
  box27034_12_gram195_run0_eq

private def box27034_12_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram195_run0 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27034_12_gram195_left : Option (Grid 12) := box27034_12_gram195_leftRows.map Grid.ofRows
private theorem box27034_12_gram195_left_eq : splitChild? row27034Orientation.signs box27034_12_gram195_run0 0 0 0 6 (94839057151026) false = box27034_12_gram195_left := by decide +kernel

private def box27034_12_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram195_run0 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27034_12_gram195_right : Option (Grid 12) := box27034_12_gram195_rightRows.map Grid.ofRows
private theorem box27034_12_gram195_right_eq : splitChild? row27034Orientation.signs box27034_12_gram195_run0 0 0 0 6 (94839057151026) true = box27034_12_gram195_right := by decide +kernel

private def box27034_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram195_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_12_gram196_run0 : Option (Grid 12) := box27034_12_gram196_run0Rows.map Grid.ofRows
private theorem box27034_12_gram196_run0_eq : (box27034_12_gram195_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_12_gram196_run0 := by decide +kernel

private theorem box27034_12_gram196_run : box27034_12_gram195_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_12_gram196_run0 :=
  box27034_12_gram196_run0_eq

private def box27034_12_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram196_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram196_left : Option (Grid 12) := box27034_12_gram196_leftRows.map Grid.ofRows
private theorem box27034_12_gram196_left_eq : splitChild? row27034Orientation.signs box27034_12_gram196_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram196_left := by decide +kernel

private def box27034_12_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram196_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram196_right : Option (Grid 12) := box27034_12_gram196_rightRows.map Grid.ofRows
private theorem box27034_12_gram196_right_eq : splitChild? row27034Orientation.signs box27034_12_gram196_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram196_right := by decide +kernel

private def box27034_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram196_left.bind (run row27034Orientation.signs 4 0xb964b940b496b460))).map Grid.toRows)
private def box27034_12_gram197_run0 : Option (Grid 12) := box27034_12_gram197_run0Rows.map Grid.ofRows
private theorem box27034_12_gram197_run0_eq : (box27034_12_gram196_left.bind (run row27034Orientation.signs 4 0xb964b940b496b460)) = box27034_12_gram197_run0 := by decide +kernel

private theorem box27034_12_gram197_run : box27034_12_gram196_left.bind (run row27034Orientation.signs 4 0xb964b940b496b460) = box27034_12_gram197_run0 :=
  box27034_12_gram197_run0_eq

def box27034_12_gram197 : Tree 12 := .close 4 0xb964b940b496b460
private theorem box27034_12_gram197_checked : box27034_12_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram196_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram197_run (by decide +kernel)

private def box27034_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram196_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_12_gram198_run0 : Option (Grid 12) := box27034_12_gram198_run0Rows.map Grid.ofRows
private theorem box27034_12_gram198_run0_eq : (box27034_12_gram196_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_12_gram198_run0 := by decide +kernel

private theorem box27034_12_gram198_run : box27034_12_gram196_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_12_gram198_run0 :=
  box27034_12_gram198_run0_eq

def box27034_12_gram198 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_12_gram198_checked : box27034_12_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram196_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram198_run (by decide +kernel)

def box27034_12_gram196 : Tree 12 := .split 1 0x90b6 4 6 (-185840251373118) box27034_12_gram197 box27034_12_gram198
private theorem box27034_12_gram196_checked : box27034_12_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram195_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram196_run box27034_12_gram196_left_eq box27034_12_gram196_right_eq box27034_12_gram197_checked box27034_12_gram198_checked

private def box27034_12_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram195_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_12_gram199_run0 : Option (Grid 12) := box27034_12_gram199_run0Rows.map Grid.ofRows
private theorem box27034_12_gram199_run0_eq : (box27034_12_gram195_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_12_gram199_run0 := by decide +kernel

private theorem box27034_12_gram199_run : box27034_12_gram195_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_12_gram199_run0 :=
  box27034_12_gram199_run0_eq

private def box27034_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram199_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram199_left : Option (Grid 12) := box27034_12_gram199_leftRows.map Grid.ofRows
private theorem box27034_12_gram199_left_eq : splitChild? row27034Orientation.signs box27034_12_gram199_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram199_left := by decide +kernel

private def box27034_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram199_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram199_right : Option (Grid 12) := box27034_12_gram199_rightRows.map Grid.ofRows
private theorem box27034_12_gram199_right_eq : splitChild? row27034Orientation.signs box27034_12_gram199_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram199_right := by decide +kernel

private def box27034_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram199_left.bind (run row27034Orientation.signs 25 0x9140913090629231903191b02140429692b3b96390639143906292314231b31032109364914321b0b140b496639493646340))).map Grid.toRows)
private def box27034_12_gram200_run0 : Option (Grid 12) := box27034_12_gram200_run0Rows.map Grid.ofRows
private theorem box27034_12_gram200_run0_eq : (box27034_12_gram199_left.bind (run row27034Orientation.signs 25 0x9140913090629231903191b02140429692b3b96390639143906292314231b31032109364914321b0b140b496639493646340)) = box27034_12_gram200_run0 := by decide +kernel

private theorem box27034_12_gram200_run : box27034_12_gram199_left.bind (run row27034Orientation.signs 25 0x9140913090629231903191b02140429692b3b96390639143906292314231b31032109364914321b0b140b496639493646340) = box27034_12_gram200_run0 :=
  box27034_12_gram200_run0_eq

def box27034_12_gram200 : Tree 12 := .close 25 0x9140913090629231903191b02140429692b3b96390639143906292314231b31032109364914321b0b140b496639493646340
private theorem box27034_12_gram200_checked : box27034_12_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram199_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram200_run (by decide +kernel)

private def box27034_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram199_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340))).map Grid.toRows)
private def box27034_12_gram201_run0 : Option (Grid 12) := box27034_12_gram201_run0Rows.map Grid.ofRows
private theorem box27034_12_gram201_run0_eq : (box27034_12_gram199_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340)) = box27034_12_gram201_run0 := by decide +kernel

private theorem box27034_12_gram201_run : box27034_12_gram199_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340) = box27034_12_gram201_run0 :=
  box27034_12_gram201_run0_eq

def box27034_12_gram201 : Tree 12 := .close 8 0x209692b490b4b964906342b0b4606340
private theorem box27034_12_gram201_checked : box27034_12_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram199_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram201_run (by decide +kernel)

def box27034_12_gram199 : Tree 12 := .split 1 0xb260 4 6 (-185840251373118) box27034_12_gram200 box27034_12_gram201
private theorem box27034_12_gram199_checked : box27034_12_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram195_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram199_run box27034_12_gram199_left_eq box27034_12_gram199_right_eq box27034_12_gram200_checked box27034_12_gram201_checked

def box27034_12_gram195 : Tree 12 := .split 1 0xb410 0 6 (94839057151026) box27034_12_gram196 box27034_12_gram199
private theorem box27034_12_gram195_checked : box27034_12_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram194_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram195_run box27034_12_gram195_left_eq box27034_12_gram195_right_eq box27034_12_gram196_checked box27034_12_gram199_checked

private def box27034_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram194_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_12_gram202_run0 : Option (Grid 12) := box27034_12_gram202_run0Rows.map Grid.ofRows
private theorem box27034_12_gram202_run0_eq : (box27034_12_gram194_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_12_gram202_run0 := by decide +kernel

private theorem box27034_12_gram202_run : box27034_12_gram194_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_12_gram202_run0 :=
  box27034_12_gram202_run0_eq

private def box27034_12_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram202_run0 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27034_12_gram202_left : Option (Grid 12) := box27034_12_gram202_leftRows.map Grid.ofRows
private theorem box27034_12_gram202_left_eq : splitChild? row27034Orientation.signs box27034_12_gram202_run0 0 0 0 6 (94839057151026) false = box27034_12_gram202_left := by decide +kernel

private def box27034_12_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram202_run0 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27034_12_gram202_right : Option (Grid 12) := box27034_12_gram202_rightRows.map Grid.ofRows
private theorem box27034_12_gram202_right_eq : splitChild? row27034Orientation.signs box27034_12_gram202_run0 0 0 0 6 (94839057151026) true = box27034_12_gram202_right := by decide +kernel

private theorem box27034_12_gram203_run : box27034_12_gram202_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram202_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram202_left

private def box27034_12_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram202_left 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram203_left : Option (Grid 12) := box27034_12_gram203_leftRows.map Grid.ofRows
private theorem box27034_12_gram203_left_eq : splitChild? row27034Orientation.signs box27034_12_gram202_left 0 0 4 6 (-185840251373118) false = box27034_12_gram203_left := by decide +kernel

private def box27034_12_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram202_left 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram203_right : Option (Grid 12) := box27034_12_gram203_rightRows.map Grid.ofRows
private theorem box27034_12_gram203_right_eq : splitChild? row27034Orientation.signs box27034_12_gram202_left 0 0 4 6 (-185840251373118) true = box27034_12_gram203_right := by decide +kernel

private def box27034_12_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram203_left.bind (run row27034Orientation.signs 15 0xb490b460b940b41090b6b9639043b1606140b364936461436340b4966394))).map Grid.toRows)
private def box27034_12_gram204_run0 : Option (Grid 12) := box27034_12_gram204_run0Rows.map Grid.ofRows
private theorem box27034_12_gram204_run0_eq : (box27034_12_gram203_left.bind (run row27034Orientation.signs 15 0xb490b460b940b41090b6b9639043b1606140b364936461436340b4966394)) = box27034_12_gram204_run0 := by decide +kernel

private theorem box27034_12_gram204_run : box27034_12_gram203_left.bind (run row27034Orientation.signs 15 0xb490b460b940b41090b6b9639043b1606140b364936461436340b4966394) = box27034_12_gram204_run0 :=
  box27034_12_gram204_run0_eq

def box27034_12_gram204 : Tree 12 := .close 15 0xb490b460b940b41090b6b9639043b1606140b364936461436340b4966394
private theorem box27034_12_gram204_checked : box27034_12_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram203_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram204_run (by decide +kernel)

private def box27034_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram203_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340))).map Grid.toRows)
private def box27034_12_gram205_run0 : Option (Grid 12) := box27034_12_gram205_run0Rows.map Grid.ofRows
private theorem box27034_12_gram205_run0_eq : (box27034_12_gram203_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340)) = box27034_12_gram205_run0 := by decide +kernel

private theorem box27034_12_gram205_run : box27034_12_gram203_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340) = box27034_12_gram205_run0 :=
  box27034_12_gram205_run0_eq

def box27034_12_gram205 : Tree 12 := .close 4 0xb460b064b4636340
private theorem box27034_12_gram205_checked : box27034_12_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram203_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram205_run (by decide +kernel)

def box27034_12_gram203 : Tree 12 := .split 0 0x0 4 6 (-185840251373118) box27034_12_gram204 box27034_12_gram205
private theorem box27034_12_gram203_checked : box27034_12_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram202_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram203_run box27034_12_gram203_left_eq box27034_12_gram203_right_eq box27034_12_gram204_checked box27034_12_gram205_checked

private def box27034_12_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram202_right.bind (run row27034Orientation.signs 2 0xb2606120))).map Grid.toRows)
private def box27034_12_gram206_run0 : Option (Grid 12) := box27034_12_gram206_run0Rows.map Grid.ofRows
private theorem box27034_12_gram206_run0_eq : (box27034_12_gram202_right.bind (run row27034Orientation.signs 2 0xb2606120)) = box27034_12_gram206_run0 := by decide +kernel

private theorem box27034_12_gram206_run : box27034_12_gram202_right.bind (run row27034Orientation.signs 2 0xb2606120) = box27034_12_gram206_run0 :=
  box27034_12_gram206_run0_eq

private def box27034_12_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram206_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram206_left : Option (Grid 12) := box27034_12_gram206_leftRows.map Grid.ofRows
private theorem box27034_12_gram206_left_eq : splitChild? row27034Orientation.signs box27034_12_gram206_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram206_left := by decide +kernel

private def box27034_12_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram206_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram206_right : Option (Grid 12) := box27034_12_gram206_rightRows.map Grid.ofRows
private theorem box27034_12_gram206_right_eq : splitChild? row27034Orientation.signs box27034_12_gram206_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram206_right := by decide +kernel

private def box27034_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram206_left.bind (run row27034Orientation.signs 25 0x109490649162906260429231423191b0214090b6429692b3b963906391434231b3103210936421b0b140b496639463406140))).map Grid.toRows)
private def box27034_12_gram207_run0 : Option (Grid 12) := box27034_12_gram207_run0Rows.map Grid.ofRows
private theorem box27034_12_gram207_run0_eq : (box27034_12_gram206_left.bind (run row27034Orientation.signs 25 0x109490649162906260429231423191b0214090b6429692b3b963906391434231b3103210936421b0b140b496639463406140)) = box27034_12_gram207_run0 := by decide +kernel

private theorem box27034_12_gram207_run : box27034_12_gram206_left.bind (run row27034Orientation.signs 25 0x109490649162906260429231423191b0214090b6429692b3b963906391434231b3103210936421b0b140b496639463406140) = box27034_12_gram207_run0 :=
  box27034_12_gram207_run0_eq

def box27034_12_gram207 : Tree 12 := .close 25 0x109490649162906260429231423191b0214090b6429692b3b963906391434231b3103210936421b0b140b496639463406140
private theorem box27034_12_gram207_checked : box27034_12_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram206_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram207_run (by decide +kernel)

private def box27034_12_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram206_right.bind (run row27034Orientation.signs 9 0xb094b9649063b46090b6b9649364b4636340))).map Grid.toRows)
private def box27034_12_gram208_run0 : Option (Grid 12) := box27034_12_gram208_run0Rows.map Grid.ofRows
private theorem box27034_12_gram208_run0_eq : (box27034_12_gram206_right.bind (run row27034Orientation.signs 9 0xb094b9649063b46090b6b9649364b4636340)) = box27034_12_gram208_run0 := by decide +kernel

private theorem box27034_12_gram208_run : box27034_12_gram206_right.bind (run row27034Orientation.signs 9 0xb094b9649063b46090b6b9649364b4636340) = box27034_12_gram208_run0 :=
  box27034_12_gram208_run0_eq

def box27034_12_gram208 : Tree 12 := .close 9 0xb094b9649063b46090b6b9649364b4636340
private theorem box27034_12_gram208_checked : box27034_12_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram206_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram208_run (by decide +kernel)

def box27034_12_gram206 : Tree 12 := .split 2 0xb2606120 4 6 (-185840251373118) box27034_12_gram207 box27034_12_gram208
private theorem box27034_12_gram206_checked : box27034_12_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram202_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram206_run box27034_12_gram206_left_eq box27034_12_gram206_right_eq box27034_12_gram207_checked box27034_12_gram208_checked

def box27034_12_gram202 : Tree 12 := .split 1 0xb310 0 6 (94839057151026) box27034_12_gram203 box27034_12_gram206
private theorem box27034_12_gram202_checked : box27034_12_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram194_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram202_run box27034_12_gram202_left_eq box27034_12_gram202_right_eq box27034_12_gram203_checked box27034_12_gram206_checked

def box27034_12_gram194 : Tree 12 := .split 2 0xb4966394 0 11 (91896260770222) box27034_12_gram195 box27034_12_gram202
private theorem box27034_12_gram194_checked : box27034_12_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram193_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram194_run box27034_12_gram194_left_eq box27034_12_gram194_right_eq box27034_12_gram195_checked box27034_12_gram202_checked

private theorem box27034_12_gram209_run : box27034_12_gram193_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram193_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram193_right

private def box27034_12_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram193_right 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram209_left : Option (Grid 12) := box27034_12_gram209_leftRows.map Grid.ofRows
private theorem box27034_12_gram209_left_eq : splitChild? row27034Orientation.signs box27034_12_gram193_right 0 0 0 11 (91896260770222) false = box27034_12_gram209_left := by decide +kernel

private def box27034_12_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram193_right 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram209_right : Option (Grid 12) := box27034_12_gram209_rightRows.map Grid.ofRows
private theorem box27034_12_gram209_right_eq : splitChild? row27034Orientation.signs box27034_12_gram193_right 0 0 0 11 (91896260770222) true = box27034_12_gram209_right := by decide +kernel

private def box27034_12_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram209_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_12_gram210_run0 : Option (Grid 12) := box27034_12_gram210_run0Rows.map Grid.ofRows
private theorem box27034_12_gram210_run0_eq : (box27034_12_gram209_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_12_gram210_run0 := by decide +kernel

private theorem box27034_12_gram210_run : box27034_12_gram209_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_12_gram210_run0 :=
  box27034_12_gram210_run0_eq

private def box27034_12_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram210_run0 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27034_12_gram210_left : Option (Grid 12) := box27034_12_gram210_leftRows.map Grid.ofRows
private theorem box27034_12_gram210_left_eq : splitChild? row27034Orientation.signs box27034_12_gram210_run0 0 0 0 6 (94839057151026) false = box27034_12_gram210_left := by decide +kernel

private def box27034_12_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram210_run0 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27034_12_gram210_right : Option (Grid 12) := box27034_12_gram210_rightRows.map Grid.ofRows
private theorem box27034_12_gram210_right_eq : splitChild? row27034Orientation.signs box27034_12_gram210_run0 0 0 0 6 (94839057151026) true = box27034_12_gram210_right := by decide +kernel

private def box27034_12_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram210_left.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460))).map Grid.toRows)
private def box27034_12_gram211_run0 : Option (Grid 12) := box27034_12_gram211_run0Rows.map Grid.ofRows
private theorem box27034_12_gram211_run0_eq : (box27034_12_gram210_left.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460)) = box27034_12_gram211_run0 := by decide +kernel

private theorem box27034_12_gram211_run : box27034_12_gram210_left.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460) = box27034_12_gram211_run0 :=
  box27034_12_gram211_run0_eq

def box27034_12_gram211 : Tree 12 := .close 6 0xb06464b9b496b96464b0b460
private theorem box27034_12_gram211_checked : box27034_12_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram210_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram211_run (by decide +kernel)

private def box27034_12_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram210_right.bind (run row27034Orientation.signs 21 0x209690b492b3b9639063b4606340324064b9b964936463b042b0b460b340634064b990b663b4b460b260))).map Grid.toRows)
private def box27034_12_gram212_run0 : Option (Grid 12) := box27034_12_gram212_run0Rows.map Grid.ofRows
private theorem box27034_12_gram212_run0_eq : (box27034_12_gram210_right.bind (run row27034Orientation.signs 21 0x209690b492b3b9639063b4606340324064b9b964936463b042b0b460b340634064b990b663b4b460b260)) = box27034_12_gram212_run0 := by decide +kernel

private theorem box27034_12_gram212_run : box27034_12_gram210_right.bind (run row27034Orientation.signs 21 0x209690b492b3b9639063b4606340324064b9b964936463b042b0b460b340634064b990b663b4b460b260) = box27034_12_gram212_run0 :=
  box27034_12_gram212_run0_eq

def box27034_12_gram212 : Tree 12 := .close 21 0x209690b492b3b9639063b4606340324064b9b964936463b042b0b460b340634064b990b663b4b460b260
private theorem box27034_12_gram212_checked : box27034_12_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram210_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram212_run (by decide +kernel)

def box27034_12_gram210 : Tree 12 := .split 1 0xb410 0 6 (94839057151026) box27034_12_gram211 box27034_12_gram212
private theorem box27034_12_gram210_checked : box27034_12_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram209_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram210_run box27034_12_gram210_left_eq box27034_12_gram210_right_eq box27034_12_gram211_checked box27034_12_gram212_checked

private def box27034_12_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram209_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_12_gram213_run0 : Option (Grid 12) := box27034_12_gram213_run0Rows.map Grid.ofRows
private theorem box27034_12_gram213_run0_eq : (box27034_12_gram209_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_12_gram213_run0 := by decide +kernel

private theorem box27034_12_gram213_run : box27034_12_gram209_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_12_gram213_run0 :=
  box27034_12_gram213_run0_eq

private def box27034_12_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram213_run0 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27034_12_gram213_left : Option (Grid 12) := box27034_12_gram213_leftRows.map Grid.ofRows
private theorem box27034_12_gram213_left_eq : splitChild? row27034Orientation.signs box27034_12_gram213_run0 0 0 0 6 (94839057151026) false = box27034_12_gram213_left := by decide +kernel

private def box27034_12_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram213_run0 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27034_12_gram213_right : Option (Grid 12) := box27034_12_gram213_rightRows.map Grid.ofRows
private theorem box27034_12_gram213_right_eq : splitChild? row27034Orientation.signs box27034_12_gram213_run0 0 0 0 6 (94839057151026) true = box27034_12_gram213_right := by decide +kernel

private def box27034_12_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram213_left.bind (run row27034Orientation.signs 1 0x61b0))).map Grid.toRows)
private def box27034_12_gram214_run0 : Option (Grid 12) := box27034_12_gram214_run0Rows.map Grid.ofRows
private theorem box27034_12_gram214_run0_eq : (box27034_12_gram213_left.bind (run row27034Orientation.signs 1 0x61b0)) = box27034_12_gram214_run0 := by decide +kernel

private theorem box27034_12_gram214_run : box27034_12_gram213_left.bind (run row27034Orientation.signs 1 0x61b0) = box27034_12_gram214_run0 :=
  box27034_12_gram214_run0_eq

private def box27034_12_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram214_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram214_left : Option (Grid 12) := box27034_12_gram214_leftRows.map Grid.ofRows
private theorem box27034_12_gram214_left_eq : splitChild? row27034Orientation.signs box27034_12_gram214_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram214_left := by decide +kernel

private def box27034_12_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram214_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram214_right : Option (Grid 12) := box27034_12_gram214_rightRows.map Grid.ofRows
private theorem box27034_12_gram214_right_eq : splitChild? row27034Orientation.signs box27034_12_gram214_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram214_right := by decide +kernel

private def box27034_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram214_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_12_gram215_run0 : Option (Grid 12) := box27034_12_gram215_run0Rows.map Grid.ofRows
private theorem box27034_12_gram215_run0_eq : (box27034_12_gram214_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_12_gram215_run0 := by decide +kernel

private theorem box27034_12_gram215_run : box27034_12_gram214_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_12_gram215_run0 :=
  box27034_12_gram215_run0_eq

def box27034_12_gram215 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_12_gram215_checked : box27034_12_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram214_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram215_run (by decide +kernel)

private def box27034_12_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram214_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340))).map Grid.toRows)
private def box27034_12_gram216_run0 : Option (Grid 12) := box27034_12_gram216_run0Rows.map Grid.ofRows
private theorem box27034_12_gram216_run0_eq : (box27034_12_gram214_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340)) = box27034_12_gram216_run0 := by decide +kernel

private theorem box27034_12_gram216_run : box27034_12_gram214_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340) = box27034_12_gram216_run0 :=
  box27034_12_gram216_run0_eq

def box27034_12_gram216 : Tree 12 := .close 6 0xb064b4636340631061436340
private theorem box27034_12_gram216_checked : box27034_12_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram214_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram216_run (by decide +kernel)

def box27034_12_gram214 : Tree 12 := .split 1 0x61b0 4 6 (-140339654262072) box27034_12_gram215 box27034_12_gram216
private theorem box27034_12_gram214_checked : box27034_12_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram213_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram214_run box27034_12_gram214_left_eq box27034_12_gram214_right_eq box27034_12_gram215_checked box27034_12_gram216_checked

private def box27034_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram213_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_12_gram217_run0 : Option (Grid 12) := box27034_12_gram217_run0Rows.map Grid.ofRows
private theorem box27034_12_gram217_run0_eq : (box27034_12_gram213_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_12_gram217_run0 := by decide +kernel

private theorem box27034_12_gram217_run : box27034_12_gram213_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_12_gram217_run0 :=
  box27034_12_gram217_run0_eq

private def box27034_12_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram217_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram217_left : Option (Grid 12) := box27034_12_gram217_leftRows.map Grid.ofRows
private theorem box27034_12_gram217_left_eq : splitChild? row27034Orientation.signs box27034_12_gram217_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram217_left := by decide +kernel

private def box27034_12_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram217_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram217_right : Option (Grid 12) := box27034_12_gram217_rightRows.map Grid.ofRows
private theorem box27034_12_gram217_right_eq : splitChild? row27034Orientation.signs box27034_12_gram217_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram217_right := by decide +kernel

private def box27034_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram217_left.bind (run row27034Orientation.signs 12 0x9064904364b0b46090b6b9649364b064b4636340b4966394))).map Grid.toRows)
private def box27034_12_gram218_run0 : Option (Grid 12) := box27034_12_gram218_run0Rows.map Grid.ofRows
private theorem box27034_12_gram218_run0_eq : (box27034_12_gram217_left.bind (run row27034Orientation.signs 12 0x9064904364b0b46090b6b9649364b064b4636340b4966394)) = box27034_12_gram218_run0 := by decide +kernel

private theorem box27034_12_gram218_run : box27034_12_gram217_left.bind (run row27034Orientation.signs 12 0x9064904364b0b46090b6b9649364b064b4636340b4966394) = box27034_12_gram218_run0 :=
  box27034_12_gram218_run0_eq

def box27034_12_gram218 : Tree 12 := .close 12 0x9064904364b0b46090b6b9649364b064b4636340b4966394
private theorem box27034_12_gram218_checked : box27034_12_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram217_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram218_run (by decide +kernel)

private def box27034_12_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram217_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b69364b064b4636340))).map Grid.toRows)
private def box27034_12_gram219_run0 : Option (Grid 12) := box27034_12_gram219_run0Rows.map Grid.ofRows
private theorem box27034_12_gram219_run0_eq : (box27034_12_gram217_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b69364b064b4636340)) = box27034_12_gram219_run0 := by decide +kernel

private theorem box27034_12_gram219_run : box27034_12_gram217_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b69364b064b4636340) = box27034_12_gram219_run0 :=
  box27034_12_gram219_run0_eq

def box27034_12_gram219 : Tree 12 := .close 9 0x9064904364b0b46090b69364b064b4636340
private theorem box27034_12_gram219_checked : box27034_12_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram217_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram219_run (by decide +kernel)

def box27034_12_gram217 : Tree 12 := .split 3 0x631061406120 4 6 (-140339654262072) box27034_12_gram218 box27034_12_gram219
private theorem box27034_12_gram217_checked : box27034_12_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram213_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram217_run box27034_12_gram217_left_eq box27034_12_gram217_right_eq box27034_12_gram218_checked box27034_12_gram219_checked

def box27034_12_gram213 : Tree 12 := .split 1 0xb310 0 6 (94839057151026) box27034_12_gram214 box27034_12_gram217
private theorem box27034_12_gram213_checked : box27034_12_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram209_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram213_run box27034_12_gram213_left_eq box27034_12_gram213_right_eq box27034_12_gram214_checked box27034_12_gram217_checked

def box27034_12_gram209 : Tree 12 := .split 0 0x0 0 11 (91896260770222) box27034_12_gram210 box27034_12_gram213
private theorem box27034_12_gram209_checked : box27034_12_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram193_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram209_run box27034_12_gram209_left_eq box27034_12_gram209_right_eq box27034_12_gram210_checked box27034_12_gram213_checked

def box27034_12_gram193 : Tree 12 := .split 0 0x0 4 6 (-163089952817595) box27034_12_gram194 box27034_12_gram209
private theorem box27034_12_gram193_checked : box27034_12_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram173_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram193_run box27034_12_gram193_left_eq box27034_12_gram193_right_eq box27034_12_gram194_checked box27034_12_gram209_checked

def box27034_12_gram173 : Tree 12 := .split 0 0x0 0 6 (72088758595503) box27034_12_gram174 box27034_12_gram193
private theorem box27034_12_gram173_checked : box27034_12_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram147_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram173_run box27034_12_gram173_left_eq box27034_12_gram173_right_eq box27034_12_gram174_checked box27034_12_gram193_checked

def box27034_12_gram147 : Tree 12 := .split 2 0xb4966394 0 11 (68557402938539) box27034_12_gram148 box27034_12_gram173
private theorem box27034_12_gram147_checked : box27034_12_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram146_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram147_run box27034_12_gram147_left_eq box27034_12_gram147_right_eq box27034_12_gram148_checked box27034_12_gram173_checked

private theorem box27034_12_gram220_run : box27034_12_gram146_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram146_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram146_right

private def box27034_12_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram146_right 0 0 0 11 (68557402938539) false).map Grid.toRows)
private def box27034_12_gram220_left : Option (Grid 12) := box27034_12_gram220_leftRows.map Grid.ofRows
private theorem box27034_12_gram220_left_eq : splitChild? row27034Orientation.signs box27034_12_gram146_right 0 0 0 11 (68557402938539) false = box27034_12_gram220_left := by decide +kernel

private def box27034_12_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram146_right 0 0 0 11 (68557402938539) true).map Grid.toRows)
private def box27034_12_gram220_right : Option (Grid 12) := box27034_12_gram220_rightRows.map Grid.ofRows
private theorem box27034_12_gram220_right_eq : splitChild? row27034Orientation.signs box27034_12_gram146_right 0 0 0 11 (68557402938539) true = box27034_12_gram220_right := by decide +kernel

private def box27034_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram220_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_12_gram221_run0 : Option (Grid 12) := box27034_12_gram221_run0Rows.map Grid.ofRows
private theorem box27034_12_gram221_run0_eq : (box27034_12_gram220_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_12_gram221_run0 := by decide +kernel

private theorem box27034_12_gram221_run : box27034_12_gram220_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_12_gram221_run0 :=
  box27034_12_gram221_run0_eq

private def box27034_12_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram221_run0 0 0 0 6 (72088758595503) false).map Grid.toRows)
private def box27034_12_gram221_left : Option (Grid 12) := box27034_12_gram221_leftRows.map Grid.ofRows
private theorem box27034_12_gram221_left_eq : splitChild? row27034Orientation.signs box27034_12_gram221_run0 0 0 0 6 (72088758595503) false = box27034_12_gram221_left := by decide +kernel

private def box27034_12_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram221_run0 0 0 0 6 (72088758595503) true).map Grid.toRows)
private def box27034_12_gram221_right : Option (Grid 12) := box27034_12_gram221_rightRows.map Grid.ofRows
private theorem box27034_12_gram221_right_eq : splitChild? row27034Orientation.signs box27034_12_gram221_run0 0 0 0 6 (72088758595503) true = box27034_12_gram221_right := by decide +kernel

private def box27034_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram221_left.bind (run row27034Orientation.signs 18 0xb064b05454b0b450504154b0b460b41050b1b16061406143634063106143634061406320))).map Grid.toRows)
private def box27034_12_gram222_run0 : Option (Grid 12) := box27034_12_gram222_run0Rows.map Grid.ofRows
private theorem box27034_12_gram222_run0_eq : (box27034_12_gram221_left.bind (run row27034Orientation.signs 18 0xb064b05454b0b450504154b0b460b41050b1b16061406143634063106143634061406320)) = box27034_12_gram222_run0 := by decide +kernel

private theorem box27034_12_gram222_run : box27034_12_gram221_left.bind (run row27034Orientation.signs 18 0xb064b05454b0b450504154b0b460b41050b1b16061406143634063106143634061406320) = box27034_12_gram222_run0 :=
  box27034_12_gram222_run0_eq

def box27034_12_gram222 : Tree 12 := .close 18 0xb064b05454b0b450504154b0b460b41050b1b16061406143634063106143634061406320
private theorem box27034_12_gram222_checked : box27034_12_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram221_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram222_run (by decide +kernel)

private def box27034_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram221_right.bind (run row27034Orientation.signs 2 0x61406320))).map Grid.toRows)
private def box27034_12_gram223_run0 : Option (Grid 12) := box27034_12_gram223_run0Rows.map Grid.ofRows
private theorem box27034_12_gram223_run0_eq : (box27034_12_gram221_right.bind (run row27034Orientation.signs 2 0x61406320)) = box27034_12_gram223_run0 := by decide +kernel

private theorem box27034_12_gram223_run : box27034_12_gram221_right.bind (run row27034Orientation.signs 2 0x61406320) = box27034_12_gram223_run0 :=
  box27034_12_gram223_run0_eq

private def box27034_12_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram223_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram223_left : Option (Grid 12) := box27034_12_gram223_leftRows.map Grid.ofRows
private theorem box27034_12_gram223_left_eq : splitChild? row27034Orientation.signs box27034_12_gram223_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram223_left := by decide +kernel

private def box27034_12_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram223_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram223_right : Option (Grid 12) := box27034_12_gram223_rightRows.map Grid.ofRows
private theorem box27034_12_gram223_right_eq : splitChild? row27034Orientation.signs box27034_12_gram223_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram223_right := by decide +kernel

private def box27034_12_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram223_left.bind (run row27034Orientation.signs 2 0xb4966340))).map Grid.toRows)
private def box27034_12_gram224_run0 : Option (Grid 12) := box27034_12_gram224_run0Rows.map Grid.ofRows
private theorem box27034_12_gram224_run0_eq : (box27034_12_gram223_left.bind (run row27034Orientation.signs 2 0xb4966340)) = box27034_12_gram224_run0 := by decide +kernel

private theorem box27034_12_gram224_run : box27034_12_gram223_left.bind (run row27034Orientation.signs 2 0xb4966340) = box27034_12_gram224_run0 :=
  box27034_12_gram224_run0_eq

private def box27034_12_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram224_run0 0 0 0 11 (45218545106856) false).map Grid.toRows)
private def box27034_12_gram224_left : Option (Grid 12) := box27034_12_gram224_leftRows.map Grid.ofRows
private theorem box27034_12_gram224_left_eq : splitChild? row27034Orientation.signs box27034_12_gram224_run0 0 0 0 11 (45218545106856) false = box27034_12_gram224_left := by decide +kernel

private def box27034_12_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram224_run0 0 0 0 11 (45218545106856) true).map Grid.toRows)
private def box27034_12_gram224_right : Option (Grid 12) := box27034_12_gram224_rightRows.map Grid.ofRows
private theorem box27034_12_gram224_right_eq : splitChild? row27034Orientation.signs box27034_12_gram224_run0 0 0 0 11 (45218545106856) true = box27034_12_gram224_right := by decide +kernel

private def box27034_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram224_left.bind (run row27034Orientation.signs 21 0xb064604264b042b0b4506420429692b3504154b0936450b132b0b340b14063b4b96442b0b460b260b410))).map Grid.toRows)
private def box27034_12_gram225_run0 : Option (Grid 12) := box27034_12_gram225_run0Rows.map Grid.ofRows
private theorem box27034_12_gram225_run0_eq : (box27034_12_gram224_left.bind (run row27034Orientation.signs 21 0xb064604264b042b0b4506420429692b3504154b0936450b132b0b340b14063b4b96442b0b460b260b410)) = box27034_12_gram225_run0 := by decide +kernel

private theorem box27034_12_gram225_run : box27034_12_gram224_left.bind (run row27034Orientation.signs 21 0xb064604264b042b0b4506420429692b3504154b0936450b132b0b340b14063b4b96442b0b460b260b410) = box27034_12_gram225_run0 :=
  box27034_12_gram225_run0_eq

def box27034_12_gram225 : Tree 12 := .close 21 0xb064604264b042b0b4506420429692b3504154b0936450b132b0b340b14063b4b96442b0b460b260b410
private theorem box27034_12_gram225_checked : box27034_12_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram224_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram225_run (by decide +kernel)

private def box27034_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram224_right.bind (run row27034Orientation.signs 16 0x429692b364b042b0b450936450b350b132b0b340b14063b4b964b460b260b410))).map Grid.toRows)
private def box27034_12_gram226_run0 : Option (Grid 12) := box27034_12_gram226_run0Rows.map Grid.ofRows
private theorem box27034_12_gram226_run0_eq : (box27034_12_gram224_right.bind (run row27034Orientation.signs 16 0x429692b364b042b0b450936450b350b132b0b340b14063b4b964b460b260b410)) = box27034_12_gram226_run0 := by decide +kernel

private theorem box27034_12_gram226_run : box27034_12_gram224_right.bind (run row27034Orientation.signs 16 0x429692b364b042b0b450936450b350b132b0b340b14063b4b964b460b260b410) = box27034_12_gram226_run0 :=
  box27034_12_gram226_run0_eq

def box27034_12_gram226 : Tree 12 := .close 16 0x429692b364b042b0b450936450b350b132b0b340b14063b4b964b460b260b410
private theorem box27034_12_gram226_checked : box27034_12_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram224_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram226_run (by decide +kernel)

def box27034_12_gram224 : Tree 12 := .split 2 0xb4966340 0 11 (45218545106856) box27034_12_gram225 box27034_12_gram226
private theorem box27034_12_gram224_checked : box27034_12_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram223_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram224_run box27034_12_gram224_left_eq box27034_12_gram224_right_eq box27034_12_gram225_checked box27034_12_gram226_checked

private def box27034_12_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram223_right.bind (run row27034Orientation.signs 14 0xb054504154b0b04350b1b460b1606140b46361436340631061436340))).map Grid.toRows)
private def box27034_12_gram227_run0 : Option (Grid 12) := box27034_12_gram227_run0Rows.map Grid.ofRows
private theorem box27034_12_gram227_run0_eq : (box27034_12_gram223_right.bind (run row27034Orientation.signs 14 0xb054504154b0b04350b1b460b1606140b46361436340631061436340)) = box27034_12_gram227_run0 := by decide +kernel

private theorem box27034_12_gram227_run : box27034_12_gram223_right.bind (run row27034Orientation.signs 14 0xb054504154b0b04350b1b460b1606140b46361436340631061436340) = box27034_12_gram227_run0 :=
  box27034_12_gram227_run0_eq

def box27034_12_gram227 : Tree 12 := .close 14 0xb054504154b0b04350b1b460b1606140b46361436340631061436340
private theorem box27034_12_gram227_checked : box27034_12_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram223_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram227_run (by decide +kernel)

def box27034_12_gram223 : Tree 12 := .split 2 0x61406320 4 6 (-72088758595504) box27034_12_gram224 box27034_12_gram227
private theorem box27034_12_gram223_checked : box27034_12_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram221_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram223_run box27034_12_gram223_left_eq box27034_12_gram223_right_eq box27034_12_gram224_checked box27034_12_gram227_checked

def box27034_12_gram221 : Tree 12 := .split 2 0xb430b310 0 6 (72088758595503) box27034_12_gram222 box27034_12_gram223
private theorem box27034_12_gram221_checked : box27034_12_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram220_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram221_run box27034_12_gram221_left_eq box27034_12_gram221_right_eq box27034_12_gram222_checked box27034_12_gram223_checked

private def box27034_12_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram220_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_12_gram228_run0 : Option (Grid 12) := box27034_12_gram228_run0Rows.map Grid.ofRows
private theorem box27034_12_gram228_run0_eq : (box27034_12_gram220_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_12_gram228_run0 := by decide +kernel

private theorem box27034_12_gram228_run : box27034_12_gram220_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_12_gram228_run0 :=
  box27034_12_gram228_run0_eq

private def box27034_12_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram228_run0 0 0 0 6 (72088758595503) false).map Grid.toRows)
private def box27034_12_gram228_left : Option (Grid 12) := box27034_12_gram228_leftRows.map Grid.ofRows
private theorem box27034_12_gram228_left_eq : splitChild? row27034Orientation.signs box27034_12_gram228_run0 0 0 0 6 (72088758595503) false = box27034_12_gram228_left := by decide +kernel

private def box27034_12_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram228_run0 0 0 0 6 (72088758595503) true).map Grid.toRows)
private def box27034_12_gram228_right : Option (Grid 12) := box27034_12_gram228_rightRows.map Grid.ofRows
private theorem box27034_12_gram228_right_eq : splitChild? row27034Orientation.signs box27034_12_gram228_run0 0 0 0 6 (72088758595503) true = box27034_12_gram228_right := by decide +kernel

private def box27034_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram228_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b1606140614363406310614361b063406320))).map Grid.toRows)
private def box27034_12_gram229_run0 : Option (Grid 12) := box27034_12_gram229_run0Rows.map Grid.ofRows
private theorem box27034_12_gram229_run0_eq : (box27034_12_gram228_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b1606140614363406310614361b063406320)) = box27034_12_gram229_run0 := by decide +kernel

private theorem box27034_12_gram229_run : box27034_12_gram228_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b1606140614363406310614361b063406320) = box27034_12_gram229_run0 :=
  box27034_12_gram229_run0_eq

def box27034_12_gram229 : Tree 12 := .close 13 0xb064b043b460b410b1606140614363406310614361b063406320
private theorem box27034_12_gram229_checked : box27034_12_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram228_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram229_run (by decide +kernel)

private def box27034_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram228_right.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_12_gram230_run0 : Option (Grid 12) := box27034_12_gram230_run0Rows.map Grid.ofRows
private theorem box27034_12_gram230_run0_eq : (box27034_12_gram228_right.bind (run row27034Orientation.signs 1 0x6320)) = box27034_12_gram230_run0 := by decide +kernel

private theorem box27034_12_gram230_run : box27034_12_gram228_right.bind (run row27034Orientation.signs 1 0x6320) = box27034_12_gram230_run0 :=
  box27034_12_gram230_run0_eq

private def box27034_12_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram230_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram230_left : Option (Grid 12) := box27034_12_gram230_leftRows.map Grid.ofRows
private theorem box27034_12_gram230_left_eq : splitChild? row27034Orientation.signs box27034_12_gram230_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram230_left := by decide +kernel

private def box27034_12_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram230_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram230_right : Option (Grid 12) := box27034_12_gram230_rightRows.map Grid.ofRows
private theorem box27034_12_gram230_right_eq : splitChild? row27034Orientation.signs box27034_12_gram230_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram230_right := by decide +kernel

private theorem box27034_12_gram231_run : box27034_12_gram230_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram230_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram230_left

private def box27034_12_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram230_left 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram231_left : Option (Grid 12) := box27034_12_gram231_leftRows.map Grid.ofRows
private theorem box27034_12_gram231_left_eq : splitChild? row27034Orientation.signs box27034_12_gram230_left 0 0 0 11 (91896260770222) false = box27034_12_gram231_left := by decide +kernel

private def box27034_12_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram230_left 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram231_right : Option (Grid 12) := box27034_12_gram231_rightRows.map Grid.ofRows
private theorem box27034_12_gram231_right_eq : splitChild? row27034Orientation.signs box27034_12_gram230_left 0 0 0 11 (91896260770222) true = box27034_12_gram231_right := by decide +kernel

private def box27034_12_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram231_left.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_12_gram232_run0 : Option (Grid 12) := box27034_12_gram232_run0Rows.map Grid.ofRows
private theorem box27034_12_gram232_run0_eq : (box27034_12_gram231_left.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_12_gram232_run0 := by decide +kernel

private theorem box27034_12_gram232_run : box27034_12_gram231_left.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_12_gram232_run0 :=
  box27034_12_gram232_run0_eq

private def box27034_12_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram232_run0 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27034_12_gram232_left : Option (Grid 12) := box27034_12_gram232_leftRows.map Grid.ofRows
private theorem box27034_12_gram232_left_eq : splitChild? row27034Orientation.signs box27034_12_gram232_run0 0 0 0 6 (94839057151026) false = box27034_12_gram232_left := by decide +kernel

private def box27034_12_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram232_run0 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27034_12_gram232_right : Option (Grid 12) := box27034_12_gram232_rightRows.map Grid.ofRows
private theorem box27034_12_gram232_right_eq : splitChild? row27034Orientation.signs box27034_12_gram232_run0 0 0 0 6 (94839057151026) true = box27034_12_gram232_right := by decide +kernel

private def box27034_12_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram232_left.bind (run row27034Orientation.signs 2 0xb043b460))).map Grid.toRows)
private def box27034_12_gram233_run0 : Option (Grid 12) := box27034_12_gram233_run0Rows.map Grid.ofRows
private theorem box27034_12_gram233_run0_eq : (box27034_12_gram232_left.bind (run row27034Orientation.signs 2 0xb043b460)) = box27034_12_gram233_run0 := by decide +kernel

private theorem box27034_12_gram233_run : box27034_12_gram232_left.bind (run row27034Orientation.signs 2 0xb043b460) = box27034_12_gram233_run0 :=
  box27034_12_gram233_run0_eq

def box27034_12_gram233 : Tree 12 := .close 2 0xb043b460
private theorem box27034_12_gram233_checked : box27034_12_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram232_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram233_run (by decide +kernel)

private def box27034_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram232_right.bind (run row27034Orientation.signs 10 0x209692b490b4b9649264906464b042b0b460b260))).map Grid.toRows)
private def box27034_12_gram234_run0 : Option (Grid 12) := box27034_12_gram234_run0Rows.map Grid.ofRows
private theorem box27034_12_gram234_run0_eq : (box27034_12_gram232_right.bind (run row27034Orientation.signs 10 0x209692b490b4b9649264906464b042b0b460b260)) = box27034_12_gram234_run0 := by decide +kernel

private theorem box27034_12_gram234_run : box27034_12_gram232_right.bind (run row27034Orientation.signs 10 0x209692b490b4b9649264906464b042b0b460b260) = box27034_12_gram234_run0 :=
  box27034_12_gram234_run0_eq

def box27034_12_gram234 : Tree 12 := .close 10 0x209692b490b4b9649264906464b042b0b460b260
private theorem box27034_12_gram234_checked : box27034_12_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram232_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram234_run (by decide +kernel)

def box27034_12_gram232 : Tree 12 := .split 2 0xb430b410 0 6 (94839057151026) box27034_12_gram233 box27034_12_gram234
private theorem box27034_12_gram232_checked : box27034_12_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram231_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram232_run box27034_12_gram232_left_eq box27034_12_gram232_right_eq box27034_12_gram233_checked box27034_12_gram234_checked

private def box27034_12_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram231_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410))).map Grid.toRows)
private def box27034_12_gram235_run0 : Option (Grid 12) := box27034_12_gram235_run0Rows.map Grid.ofRows
private theorem box27034_12_gram235_run0_eq : (box27034_12_gram231_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410)) = box27034_12_gram235_run0 := by decide +kernel

private theorem box27034_12_gram235_run : box27034_12_gram231_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410) = box27034_12_gram235_run0 :=
  box27034_12_gram235_run0_eq

def box27034_12_gram235 : Tree 12 := .close 4 0x64b0b460b430b410
private theorem box27034_12_gram235_checked : box27034_12_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram231_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram235_run (by decide +kernel)

def box27034_12_gram231 : Tree 12 := .split 0 0x0 0 11 (91896260770222) box27034_12_gram232 box27034_12_gram235
private theorem box27034_12_gram231_checked : box27034_12_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram230_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram231_run box27034_12_gram231_left_eq box27034_12_gram231_right_eq box27034_12_gram232_checked box27034_12_gram235_checked

private def box27034_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram230_right.bind (run row27034Orientation.signs 6 0x643161b0b1406143b4606340))).map Grid.toRows)
private def box27034_12_gram236_run0 : Option (Grid 12) := box27034_12_gram236_run0Rows.map Grid.ofRows
private theorem box27034_12_gram236_run0_eq : (box27034_12_gram230_right.bind (run row27034Orientation.signs 6 0x643161b0b1406143b4606340)) = box27034_12_gram236_run0 := by decide +kernel

private theorem box27034_12_gram236_run : box27034_12_gram230_right.bind (run row27034Orientation.signs 6 0x643161b0b1406143b4606340) = box27034_12_gram236_run0 :=
  box27034_12_gram236_run0_eq

def box27034_12_gram236 : Tree 12 := .close 6 0x643161b0b1406143b4606340
private theorem box27034_12_gram236_checked : box27034_12_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram230_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram236_run (by decide +kernel)

def box27034_12_gram230 : Tree 12 := .split 1 0x6320 4 6 (-72088758595504) box27034_12_gram231 box27034_12_gram236
private theorem box27034_12_gram230_checked : box27034_12_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram228_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram230_run box27034_12_gram230_left_eq box27034_12_gram230_right_eq box27034_12_gram231_checked box27034_12_gram236_checked

def box27034_12_gram228 : Tree 12 := .split 1 0xb430 0 6 (72088758595503) box27034_12_gram229 box27034_12_gram230
private theorem box27034_12_gram228_checked : box27034_12_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram220_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram228_run box27034_12_gram228_left_eq box27034_12_gram228_right_eq box27034_12_gram229_checked box27034_12_gram230_checked

def box27034_12_gram220 : Tree 12 := .split 0 0x0 0 11 (68557402938539) box27034_12_gram221 box27034_12_gram228
private theorem box27034_12_gram220_checked : box27034_12_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram146_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram220_run box27034_12_gram220_left_eq box27034_12_gram220_right_eq box27034_12_gram221_checked box27034_12_gram228_checked

def box27034_12_gram146 : Tree 12 := .split 1 0x9062 4 6 (-117589355706549) box27034_12_gram147 box27034_12_gram220
theorem box27034_12_gram146_checked : box27034_12_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram145_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram146_run box27034_12_gram146_left_eq box27034_12_gram146_right_eq box27034_12_gram147_checked box27034_12_gram220_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
