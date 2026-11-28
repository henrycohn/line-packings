module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

/-! # Gram checks for row 27031 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram131_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_1_gram132_run0 : Option (Grid 12) := box27031_1_gram132_run0Rows.map Grid.ofRows
private theorem box27031_1_gram132_run0_eq : (box27031_1_gram131_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_1_gram132_run0 := by decide +kernel

private theorem box27031_1_gram132_run : box27031_1_gram131_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_1_gram132_run0 :=
  box27031_1_gram132_run0_eq

private def box27031_1_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram132_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box27031_1_gram132_left : Option (Grid 12) := box27031_1_gram132_leftRows.map Grid.ofRows
private theorem box27031_1_gram132_left_eq : splitChild? row27031Orientation.signs box27031_1_gram132_run0 0 0 4 7 (-109603744591010) false = box27031_1_gram132_left := by decide +kernel

private def box27031_1_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram132_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box27031_1_gram132_right : Option (Grid 12) := box27031_1_gram132_rightRows.map Grid.ofRows
private theorem box27031_1_gram132_right_eq : splitChild? row27031Orientation.signs box27031_1_gram132_run0 0 0 4 7 (-109603744591010) true = box27031_1_gram132_right := by decide +kernel

private def box27031_1_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram132_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_1_gram133_run0 : Option (Grid 12) := box27031_1_gram133_run0Rows.map Grid.ofRows
private theorem box27031_1_gram133_run0_eq : (box27031_1_gram132_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_1_gram133_run0 := by decide +kernel

private theorem box27031_1_gram133_run : box27031_1_gram132_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_1_gram133_run0 :=
  box27031_1_gram133_run0_eq

private def box27031_1_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram133_run0 0 0 0 10 (-61158944150462) false).map Grid.toRows)
private def box27031_1_gram133_left : Option (Grid 12) := box27031_1_gram133_leftRows.map Grid.ofRows
private theorem box27031_1_gram133_left_eq : splitChild? row27031Orientation.signs box27031_1_gram133_run0 0 0 0 10 (-61158944150462) false = box27031_1_gram133_left := by decide +kernel

private def box27031_1_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram133_run0 0 0 0 10 (-61158944150462) true).map Grid.toRows)
private def box27031_1_gram133_right : Option (Grid 12) := box27031_1_gram133_rightRows.map Grid.ofRows
private theorem box27031_1_gram133_right_eq : splitChild? row27031Orientation.signs box27031_1_gram133_run0 0 0 0 10 (-61158944150462) true = box27031_1_gram133_right := by decide +kernel

private theorem box27031_1_gram134_run : box27031_1_gram133_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram133_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram133_left

private def box27031_1_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram133_left 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27031_1_gram134_left : Option (Grid 12) := box27031_1_gram134_leftRows.map Grid.ofRows
private theorem box27031_1_gram134_left_eq : splitChild? row27031Orientation.signs box27031_1_gram133_left 0 0 0 7 (62142239410324) false = box27031_1_gram134_left := by decide +kernel

private def box27031_1_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram133_left 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27031_1_gram134_right : Option (Grid 12) := box27031_1_gram134_rightRows.map Grid.ofRows
private theorem box27031_1_gram134_right_eq : splitChild? row27031Orientation.signs box27031_1_gram133_left 0 0 0 7 (62142239410324) true = box27031_1_gram134_right := by decide +kernel

private def box27031_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram134_left.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_1_gram135_run0 : Option (Grid 12) := box27031_1_gram135_run0Rows.map Grid.ofRows
private theorem box27031_1_gram135_run0_eq : (box27031_1_gram134_left.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_1_gram135_run0 := by decide +kernel

private theorem box27031_1_gram135_run : box27031_1_gram134_left.bind (run row27031Orientation.signs 2 0x73407120) = box27031_1_gram135_run0 :=
  box27031_1_gram135_run0_eq

private def box27031_1_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram135_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram135_left : Option (Grid 12) := box27031_1_gram135_leftRows.map Grid.ofRows
private theorem box27031_1_gram135_left_eq : splitChild? row27031Orientation.signs box27031_1_gram135_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram135_left := by decide +kernel

private def box27031_1_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram135_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram135_right : Option (Grid 12) := box27031_1_gram135_rightRows.map Grid.ofRows
private theorem box27031_1_gram135_right_eq : splitChild? row27031Orientation.signs box27031_1_gram135_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram135_right := by decide +kernel

private def box27031_1_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram135_left.bind (run row27031Orientation.signs 4 0x90419174a4977194))).map Grid.toRows)
private def box27031_1_gram136_run0 : Option (Grid 12) := box27031_1_gram136_run0Rows.map Grid.ofRows
private theorem box27031_1_gram136_run0_eq : (box27031_1_gram135_left.bind (run row27031Orientation.signs 4 0x90419174a4977194)) = box27031_1_gram136_run0 := by decide +kernel

private theorem box27031_1_gram136_run : box27031_1_gram135_left.bind (run row27031Orientation.signs 4 0x90419174a4977194) = box27031_1_gram136_run0 :=
  box27031_1_gram136_run0_eq

private def box27031_1_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram136_run0 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram136_left : Option (Grid 12) := box27031_1_gram136_leftRows.map Grid.ofRows
private theorem box27031_1_gram136_left_eq : splitChild? row27031Orientation.signs box27031_1_gram136_run0 0 0 0 10 (-85053579284115) false = box27031_1_gram136_left := by decide +kernel

private def box27031_1_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram136_run0 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram136_right : Option (Grid 12) := box27031_1_gram136_rightRows.map Grid.ofRows
private theorem box27031_1_gram136_right_eq : splitChild? row27031Orientation.signs box27031_1_gram136_run0 0 0 0 10 (-85053579284115) true = box27031_1_gram136_right := by decide +kernel

private theorem box27031_1_gram137_run : box27031_1_gram136_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram136_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram136_left

private def box27031_1_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram136_left 0 0 0 7 (38411486819982) false).map Grid.toRows)
private def box27031_1_gram137_left : Option (Grid 12) := box27031_1_gram137_leftRows.map Grid.ofRows
private theorem box27031_1_gram137_left_eq : splitChild? row27031Orientation.signs box27031_1_gram136_left 0 0 0 7 (38411486819982) false = box27031_1_gram137_left := by decide +kernel

private def box27031_1_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram136_left 0 0 0 7 (38411486819982) true).map Grid.toRows)
private def box27031_1_gram137_right : Option (Grid 12) := box27031_1_gram137_rightRows.map Grid.ofRows
private theorem box27031_1_gram137_right_eq : splitChild? row27031Orientation.signs box27031_1_gram136_left 0 0 0 7 (38411486819982) true = box27031_1_gram137_right := by decide +kernel

private theorem box27031_1_gram138_run : box27031_1_gram137_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram137_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram137_left

private def box27031_1_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram137_left 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram138_left : Option (Grid 12) := box27031_1_gram138_leftRows.map Grid.ofRows
private theorem box27031_1_gram138_left_eq : splitChild? row27031Orientation.signs box27031_1_gram137_left 0 0 4 7 (-180796002362037) false = box27031_1_gram138_left := by decide +kernel

private def box27031_1_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram137_left 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram138_right : Option (Grid 12) := box27031_1_gram138_rightRows.map Grid.ofRows
private theorem box27031_1_gram138_right_eq : splitChild? row27031Orientation.signs box27031_1_gram137_left 0 0 4 7 (-180796002362037) true = box27031_1_gram138_right := by decide +kernel

private def box27031_1_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram138_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_1_gram139_run0 : Option (Grid 12) := box27031_1_gram139_run0Rows.map Grid.ofRows
private theorem box27031_1_gram139_run0_eq : (box27031_1_gram138_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_1_gram139_run0 := by decide +kernel

private theorem box27031_1_gram139_run : box27031_1_gram138_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_1_gram139_run0 :=
  box27031_1_gram139_run0_eq

def box27031_1_gram139 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_1_gram139_checked : box27031_1_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram138_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram139_run (by decide +kernel)

private def box27031_1_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram138_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_1_gram140_run0 : Option (Grid 12) := box27031_1_gram140_run0Rows.map Grid.ofRows
private theorem box27031_1_gram140_run0_eq : (box27031_1_gram138_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_1_gram140_run0 := by decide +kernel

private theorem box27031_1_gram140_run : box27031_1_gram138_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_1_gram140_run0 :=
  box27031_1_gram140_run0_eq

def box27031_1_gram140 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_1_gram140_checked : box27031_1_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram138_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram140_run (by decide +kernel)

def box27031_1_gram138 : Tree 12 := .split 0 0x0 4 7 (-180796002362037) box27031_1_gram139 box27031_1_gram140
private theorem box27031_1_gram138_checked : box27031_1_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram137_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram138_run box27031_1_gram138_left_eq box27031_1_gram138_right_eq box27031_1_gram139_checked box27031_1_gram140_checked

private theorem box27031_1_gram141_run : box27031_1_gram137_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram137_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram137_right

private def box27031_1_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram137_right 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram141_left : Option (Grid 12) := box27031_1_gram141_leftRows.map Grid.ofRows
private theorem box27031_1_gram141_left_eq : splitChild? row27031Orientation.signs box27031_1_gram137_right 0 0 4 7 (-180796002362037) false = box27031_1_gram141_left := by decide +kernel

private def box27031_1_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram137_right 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram141_right : Option (Grid 12) := box27031_1_gram141_rightRows.map Grid.ofRows
private theorem box27031_1_gram141_right_eq : splitChild? row27031Orientation.signs box27031_1_gram137_right 0 0 4 7 (-180796002362037) true = box27031_1_gram141_right := by decide +kernel

private def box27031_1_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram141_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_1_gram142_run0 : Option (Grid 12) := box27031_1_gram142_run0Rows.map Grid.ofRows
private theorem box27031_1_gram142_run0_eq : (box27031_1_gram141_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_1_gram142_run0 := by decide +kernel

private theorem box27031_1_gram142_run : box27031_1_gram141_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_1_gram142_run0 :=
  box27031_1_gram142_run0_eq

def box27031_1_gram142 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_1_gram142_checked : box27031_1_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram141_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram142_run (by decide +kernel)

private def box27031_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram141_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_1_gram143_run0 : Option (Grid 12) := box27031_1_gram143_run0Rows.map Grid.ofRows
private theorem box27031_1_gram143_run0_eq : (box27031_1_gram141_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_1_gram143_run0 := by decide +kernel

private theorem box27031_1_gram143_run : box27031_1_gram141_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_1_gram143_run0 :=
  box27031_1_gram143_run0_eq

def box27031_1_gram143 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_1_gram143_checked : box27031_1_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram141_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram143_run (by decide +kernel)

def box27031_1_gram141 : Tree 12 := .split 0 0x0 4 7 (-180796002362037) box27031_1_gram142 box27031_1_gram143
private theorem box27031_1_gram141_checked : box27031_1_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram137_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram141_run box27031_1_gram141_left_eq box27031_1_gram141_right_eq box27031_1_gram142_checked box27031_1_gram143_checked

def box27031_1_gram137 : Tree 12 := .split 0 0x0 0 7 (38411486819982) box27031_1_gram138 box27031_1_gram141
private theorem box27031_1_gram137_checked : box27031_1_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram136_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram137_run box27031_1_gram137_left_eq box27031_1_gram137_right_eq box27031_1_gram138_checked box27031_1_gram141_checked

private def box27031_1_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram136_right.bind (run row27031Orientation.signs 2 0x90a7a430))).map Grid.toRows)
private def box27031_1_gram144_run0 : Option (Grid 12) := box27031_1_gram144_run0Rows.map Grid.ofRows
private theorem box27031_1_gram144_run0_eq : (box27031_1_gram136_right.bind (run row27031Orientation.signs 2 0x90a7a430)) = box27031_1_gram144_run0 := by decide +kernel

private theorem box27031_1_gram144_run : box27031_1_gram136_right.bind (run row27031Orientation.signs 2 0x90a7a430) = box27031_1_gram144_run0 :=
  box27031_1_gram144_run0_eq

private def box27031_1_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram144_run0 0 0 0 7 (38411486819982) false).map Grid.toRows)
private def box27031_1_gram144_left : Option (Grid 12) := box27031_1_gram144_leftRows.map Grid.ofRows
private theorem box27031_1_gram144_left_eq : splitChild? row27031Orientation.signs box27031_1_gram144_run0 0 0 0 7 (38411486819982) false = box27031_1_gram144_left := by decide +kernel

private def box27031_1_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram144_run0 0 0 0 7 (38411486819982) true).map Grid.toRows)
private def box27031_1_gram144_right : Option (Grid 12) := box27031_1_gram144_rightRows.map Grid.ofRows
private theorem box27031_1_gram144_right_eq : splitChild? row27031Orientation.signs box27031_1_gram144_run0 0 0 0 7 (38411486819982) true = box27031_1_gram144_right := by decide +kernel

private def box27031_1_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram144_left.bind (run row27031Orientation.signs 4 0xa094a97474a0a470))).map Grid.toRows)
private def box27031_1_gram145_run0 : Option (Grid 12) := box27031_1_gram145_run0Rows.map Grid.ofRows
private theorem box27031_1_gram145_run0_eq : (box27031_1_gram144_left.bind (run row27031Orientation.signs 4 0xa094a97474a0a470)) = box27031_1_gram145_run0 := by decide +kernel

private theorem box27031_1_gram145_run : box27031_1_gram144_left.bind (run row27031Orientation.signs 4 0xa094a97474a0a470) = box27031_1_gram145_run0 :=
  box27031_1_gram145_run0_eq

def box27031_1_gram145 : Tree 12 := .close 4 0xa094a97474a0a470
private theorem box27031_1_gram145_checked : box27031_1_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram144_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram145_run (by decide +kernel)

private def box27031_1_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram144_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470))).map Grid.toRows)
private def box27031_1_gram146_run0 : Option (Grid 12) := box27031_1_gram146_run0Rows.map Grid.ofRows
private theorem box27031_1_gram146_run0_eq : (box27031_1_gram144_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470)) = box27031_1_gram146_run0 := by decide +kernel

private theorem box27031_1_gram146_run : box27031_1_gram144_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470) = box27031_1_gram146_run0 :=
  box27031_1_gram146_run0_eq

def box27031_1_gram146 : Tree 12 := .close 5 0x109790a4a97474a0a470
private theorem box27031_1_gram146_checked : box27031_1_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram144_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram146_run (by decide +kernel)

def box27031_1_gram144 : Tree 12 := .split 2 0x90a7a430 0 7 (38411486819982) box27031_1_gram145 box27031_1_gram146
private theorem box27031_1_gram144_checked : box27031_1_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram136_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram144_run box27031_1_gram144_left_eq box27031_1_gram144_right_eq box27031_1_gram145_checked box27031_1_gram146_checked

def box27031_1_gram136 : Tree 12 := .split 4 0x90419174a4977194 0 10 (-85053579284115) box27031_1_gram137 box27031_1_gram144
private theorem box27031_1_gram136_checked : box27031_1_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram135_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram136_run box27031_1_gram136_left_eq box27031_1_gram136_right_eq box27031_1_gram137_checked box27031_1_gram144_checked

private theorem box27031_1_gram147_run : box27031_1_gram135_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram135_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram135_right

private def box27031_1_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram135_right 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram147_left : Option (Grid 12) := box27031_1_gram147_leftRows.map Grid.ofRows
private theorem box27031_1_gram147_left_eq : splitChild? row27031Orientation.signs box27031_1_gram135_right 0 0 0 10 (-85053579284115) false = box27031_1_gram147_left := by decide +kernel

private def box27031_1_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram135_right 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram147_right : Option (Grid 12) := box27031_1_gram147_rightRows.map Grid.ofRows
private theorem box27031_1_gram147_right_eq : splitChild? row27031Orientation.signs box27031_1_gram135_right 0 0 0 10 (-85053579284115) true = box27031_1_gram147_right := by decide +kernel

private def box27031_1_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram147_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_1_gram148_run0 : Option (Grid 12) := box27031_1_gram148_run0Rows.map Grid.ofRows
private theorem box27031_1_gram148_run0_eq : (box27031_1_gram147_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_1_gram148_run0 := by decide +kernel

private theorem box27031_1_gram148_run : box27031_1_gram147_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_1_gram148_run0 :=
  box27031_1_gram148_run0_eq

private def box27031_1_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram148_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram148_left : Option (Grid 12) := box27031_1_gram148_leftRows.map Grid.ofRows
private theorem box27031_1_gram148_left_eq : splitChild? row27031Orientation.signs box27031_1_gram148_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram148_left := by decide +kernel

private def box27031_1_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram148_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram148_right : Option (Grid 12) := box27031_1_gram148_rightRows.map Grid.ofRows
private theorem box27031_1_gram148_right_eq : splitChild? row27031Orientation.signs box27031_1_gram148_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram148_right := by decide +kernel

private def box27031_1_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram148_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_1_gram149_run0 : Option (Grid 12) := box27031_1_gram149_run0Rows.map Grid.ofRows
private theorem box27031_1_gram149_run0_eq : (box27031_1_gram148_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_1_gram149_run0 := by decide +kernel

private theorem box27031_1_gram149_run : box27031_1_gram148_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_1_gram149_run0 :=
  box27031_1_gram149_run0_eq

def box27031_1_gram149 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_1_gram149_checked : box27031_1_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram148_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram149_run (by decide +kernel)

private def box27031_1_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram148_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140))).map Grid.toRows)
private def box27031_1_gram150_run0 : Option (Grid 12) := box27031_1_gram150_run0Rows.map Grid.ofRows
private theorem box27031_1_gram150_run0_eq : (box27031_1_gram148_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140)) = box27031_1_gram150_run0 := by decide +kernel

private theorem box27031_1_gram150_run : box27031_1_gram148_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140) = box27031_1_gram150_run0 :=
  box27031_1_gram150_run0_eq

def box27031_1_gram150 : Tree 12 := .close 6 0x40a7a4717140713073417140
private theorem box27031_1_gram150_checked : box27031_1_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram148_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram150_run (by decide +kernel)

def box27031_1_gram148 : Tree 12 := .split 1 0xa130 4 7 (-133334497181353) box27031_1_gram149 box27031_1_gram150
private theorem box27031_1_gram148_checked : box27031_1_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram147_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram148_run box27031_1_gram148_left_eq box27031_1_gram148_right_eq box27031_1_gram149_checked box27031_1_gram150_checked

private def box27031_1_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram147_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_1_gram151_run0 : Option (Grid 12) := box27031_1_gram151_run0Rows.map Grid.ofRows
private theorem box27031_1_gram151_run0_eq : (box27031_1_gram147_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_1_gram151_run0 := by decide +kernel

private theorem box27031_1_gram151_run : box27031_1_gram147_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_1_gram151_run0 :=
  box27031_1_gram151_run0_eq

private def box27031_1_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram151_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram151_left : Option (Grid 12) := box27031_1_gram151_leftRows.map Grid.ofRows
private theorem box27031_1_gram151_left_eq : splitChild? row27031Orientation.signs box27031_1_gram151_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram151_left := by decide +kernel

private def box27031_1_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram151_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram151_right : Option (Grid 12) := box27031_1_gram151_rightRows.map Grid.ofRows
private theorem box27031_1_gram151_right_eq : splitChild? row27031Orientation.signs box27031_1_gram151_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram151_right := by decide +kernel

private def box27031_1_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram151_left.bind (run row27031Orientation.signs 2 0xa497a470))).map Grid.toRows)
private def box27031_1_gram152_run0 : Option (Grid 12) := box27031_1_gram152_run0Rows.map Grid.ofRows
private theorem box27031_1_gram152_run0_eq : (box27031_1_gram151_left.bind (run row27031Orientation.signs 2 0xa497a470)) = box27031_1_gram152_run0 := by decide +kernel

private theorem box27031_1_gram152_run : box27031_1_gram151_left.bind (run row27031Orientation.signs 2 0xa497a470) = box27031_1_gram152_run0 :=
  box27031_1_gram152_run0_eq

def box27031_1_gram152 : Tree 12 := .close 2 0xa497a470
private theorem box27031_1_gram152_checked : box27031_1_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram151_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram152_run (by decide +kernel)

private def box27031_1_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram151_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_1_gram153_run0 : Option (Grid 12) := box27031_1_gram153_run0Rows.map Grid.ofRows
private theorem box27031_1_gram153_run0_eq : (box27031_1_gram151_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_1_gram153_run0 := by decide +kernel

private theorem box27031_1_gram153_run : box27031_1_gram151_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_1_gram153_run0 :=
  box27031_1_gram153_run0_eq

def box27031_1_gram153 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_1_gram153_checked : box27031_1_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram151_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram153_run (by decide +kernel)

def box27031_1_gram151 : Tree 12 := .split 1 0xa430 4 7 (-133334497181353) box27031_1_gram152 box27031_1_gram153
private theorem box27031_1_gram151_checked : box27031_1_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram147_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram151_run box27031_1_gram151_left_eq box27031_1_gram151_right_eq box27031_1_gram152_checked box27031_1_gram153_checked

def box27031_1_gram147 : Tree 12 := .split 0 0x0 0 10 (-85053579284115) box27031_1_gram148 box27031_1_gram151
private theorem box27031_1_gram147_checked : box27031_1_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram135_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram147_run box27031_1_gram147_left_eq box27031_1_gram147_right_eq box27031_1_gram148_checked box27031_1_gram151_checked

def box27031_1_gram135 : Tree 12 := .split 2 0x73407120 4 7 (-157065249771695) box27031_1_gram136 box27031_1_gram147
private theorem box27031_1_gram135_checked : box27031_1_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram134_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram135_run box27031_1_gram135_left_eq box27031_1_gram135_right_eq box27031_1_gram136_checked box27031_1_gram147_checked

private theorem box27031_1_gram154_run : box27031_1_gram134_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram134_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram134_right

private def box27031_1_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram134_right 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram154_left : Option (Grid 12) := box27031_1_gram154_leftRows.map Grid.ofRows
private theorem box27031_1_gram154_left_eq : splitChild? row27031Orientation.signs box27031_1_gram134_right 0 0 4 7 (-157065249771695) false = box27031_1_gram154_left := by decide +kernel

private def box27031_1_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram134_right 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram154_right : Option (Grid 12) := box27031_1_gram154_rightRows.map Grid.ofRows
private theorem box27031_1_gram154_right_eq : splitChild? row27031Orientation.signs box27031_1_gram134_right 0 0 4 7 (-157065249771695) true = box27031_1_gram154_right := by decide +kernel

private def box27031_1_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram154_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_1_gram155_run0 : Option (Grid 12) := box27031_1_gram155_run0Rows.map Grid.ofRows
private theorem box27031_1_gram155_run0_eq : (box27031_1_gram154_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_1_gram155_run0 := by decide +kernel

private theorem box27031_1_gram155_run : box27031_1_gram154_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_1_gram155_run0 :=
  box27031_1_gram155_run0_eq

private def box27031_1_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram155_run0 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram155_left : Option (Grid 12) := box27031_1_gram155_leftRows.map Grid.ofRows
private theorem box27031_1_gram155_left_eq : splitChild? row27031Orientation.signs box27031_1_gram155_run0 0 0 0 10 (-85053579284115) false = box27031_1_gram155_left := by decide +kernel

private def box27031_1_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram155_run0 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram155_right : Option (Grid 12) := box27031_1_gram155_rightRows.map Grid.ofRows
private theorem box27031_1_gram155_right_eq : splitChild? row27031Orientation.signs box27031_1_gram155_run0 0 0 0 10 (-85053579284115) true = box27031_1_gram155_right := by decide +kernel

private def box27031_1_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram155_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_1_gram156_run0 : Option (Grid 12) := box27031_1_gram156_run0Rows.map Grid.ofRows
private theorem box27031_1_gram156_run0_eq : (box27031_1_gram155_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_1_gram156_run0 := by decide +kernel

private theorem box27031_1_gram156_run : box27031_1_gram155_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_1_gram156_run0 :=
  box27031_1_gram156_run0_eq

private def box27031_1_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram156_run0 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27031_1_gram156_left : Option (Grid 12) := box27031_1_gram156_leftRows.map Grid.ofRows
private theorem box27031_1_gram156_left_eq : splitChild? row27031Orientation.signs box27031_1_gram156_run0 0 0 0 7 (85872992000666) false = box27031_1_gram156_left := by decide +kernel

private def box27031_1_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram156_run0 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27031_1_gram156_right : Option (Grid 12) := box27031_1_gram156_rightRows.map Grid.ofRows
private theorem box27031_1_gram156_right_eq : splitChild? row27031Orientation.signs box27031_1_gram156_run0 0 0 0 7 (85872992000666) true = box27031_1_gram156_right := by decide +kernel

private theorem box27031_1_gram157_run : box27031_1_gram156_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram156_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram156_left

private def box27031_1_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram156_left 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram157_left : Option (Grid 12) := box27031_1_gram157_leftRows.map Grid.ofRows
private theorem box27031_1_gram157_left_eq : splitChild? row27031Orientation.signs box27031_1_gram156_left 0 0 4 7 (-180796002362037) false = box27031_1_gram157_left := by decide +kernel

private def box27031_1_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram156_left 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram157_right : Option (Grid 12) := box27031_1_gram157_rightRows.map Grid.ofRows
private theorem box27031_1_gram157_right_eq : splitChild? row27031Orientation.signs box27031_1_gram156_left 0 0 4 7 (-180796002362037) true = box27031_1_gram157_right := by decide +kernel

private def box27031_1_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram157_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_1_gram158_run0 : Option (Grid 12) := box27031_1_gram158_run0Rows.map Grid.ofRows
private theorem box27031_1_gram158_run0_eq : (box27031_1_gram157_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_1_gram158_run0 := by decide +kernel

private theorem box27031_1_gram158_run : box27031_1_gram157_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_1_gram158_run0 :=
  box27031_1_gram158_run0_eq

def box27031_1_gram158 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_1_gram158_checked : box27031_1_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram157_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram158_run (by decide +kernel)

private def box27031_1_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram157_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_1_gram159_run0 : Option (Grid 12) := box27031_1_gram159_run0Rows.map Grid.ofRows
private theorem box27031_1_gram159_run0_eq : (box27031_1_gram157_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_1_gram159_run0 := by decide +kernel

private theorem box27031_1_gram159_run : box27031_1_gram157_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_1_gram159_run0 :=
  box27031_1_gram159_run0_eq

def box27031_1_gram159 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_1_gram159_checked : box27031_1_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram157_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram159_run (by decide +kernel)

def box27031_1_gram157 : Tree 12 := .split 0 0x0 4 7 (-180796002362037) box27031_1_gram158 box27031_1_gram159
private theorem box27031_1_gram157_checked : box27031_1_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram156_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram157_run box27031_1_gram157_left_eq box27031_1_gram157_right_eq box27031_1_gram158_checked box27031_1_gram159_checked

private def box27031_1_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram156_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_1_gram160_run0 : Option (Grid 12) := box27031_1_gram160_run0Rows.map Grid.ofRows
private theorem box27031_1_gram160_run0_eq : (box27031_1_gram156_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_1_gram160_run0 := by decide +kernel

private theorem box27031_1_gram160_run : box27031_1_gram156_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_1_gram160_run0 :=
  box27031_1_gram160_run0_eq

private def box27031_1_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram160_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram160_left : Option (Grid 12) := box27031_1_gram160_leftRows.map Grid.ofRows
private theorem box27031_1_gram160_left_eq : splitChild? row27031Orientation.signs box27031_1_gram160_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram160_left := by decide +kernel

private def box27031_1_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram160_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram160_right : Option (Grid 12) := box27031_1_gram160_rightRows.map Grid.ofRows
private theorem box27031_1_gram160_right_eq : splitChild? row27031Orientation.signs box27031_1_gram160_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram160_right := by decide +kernel

private def box27031_1_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram160_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194))).map Grid.toRows)
private def box27031_1_gram161_run0 : Option (Grid 12) := box27031_1_gram161_run0Rows.map Grid.ofRows
private theorem box27031_1_gram161_run0_eq : (box27031_1_gram160_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194)) = box27031_1_gram161_run0 := by decide +kernel

private theorem box27031_1_gram161_run : box27031_1_gram160_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194) = box27031_1_gram161_run0 :=
  box27031_1_gram161_run0_eq

def box27031_1_gram161 : Tree 12 := .close 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194
private theorem box27031_1_gram161_checked : box27031_1_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram160_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram161_run (by decide +kernel)

private def box27031_1_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram160_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_1_gram162_run0 : Option (Grid 12) := box27031_1_gram162_run0Rows.map Grid.ofRows
private theorem box27031_1_gram162_run0_eq : (box27031_1_gram160_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_1_gram162_run0 := by decide +kernel

private theorem box27031_1_gram162_run : box27031_1_gram160_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_1_gram162_run0 :=
  box27031_1_gram162_run0_eq

def box27031_1_gram162 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_1_gram162_checked : box27031_1_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram160_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram162_run (by decide +kernel)

def box27031_1_gram160 : Tree 12 := .split 1 0xa270 4 7 (-180796002362037) box27031_1_gram161 box27031_1_gram162
private theorem box27031_1_gram160_checked : box27031_1_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram156_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram160_run box27031_1_gram160_left_eq box27031_1_gram160_right_eq box27031_1_gram161_checked box27031_1_gram162_checked

def box27031_1_gram156 : Tree 12 := .split 1 0xa130 0 7 (85872992000666) box27031_1_gram157 box27031_1_gram160
private theorem box27031_1_gram156_checked : box27031_1_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram155_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram156_run box27031_1_gram156_left_eq box27031_1_gram156_right_eq box27031_1_gram157_checked box27031_1_gram160_checked

private def box27031_1_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram155_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_1_gram163_run0 : Option (Grid 12) := box27031_1_gram163_run0Rows.map Grid.ofRows
private theorem box27031_1_gram163_run0_eq : (box27031_1_gram155_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_1_gram163_run0 := by decide +kernel

private theorem box27031_1_gram163_run : box27031_1_gram155_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_1_gram163_run0 :=
  box27031_1_gram163_run0_eq

private def box27031_1_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram163_run0 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27031_1_gram163_left : Option (Grid 12) := box27031_1_gram163_leftRows.map Grid.ofRows
private theorem box27031_1_gram163_left_eq : splitChild? row27031Orientation.signs box27031_1_gram163_run0 0 0 0 7 (85872992000666) false = box27031_1_gram163_left := by decide +kernel

private def box27031_1_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram163_run0 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27031_1_gram163_right : Option (Grid 12) := box27031_1_gram163_rightRows.map Grid.ofRows
private theorem box27031_1_gram163_right_eq : splitChild? row27031Orientation.signs box27031_1_gram163_run0 0 0 0 7 (85872992000666) true = box27031_1_gram163_right := by decide +kernel

private def box27031_1_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram163_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_1_gram164_run0 : Option (Grid 12) := box27031_1_gram164_run0Rows.map Grid.ofRows
private theorem box27031_1_gram164_run0_eq : (box27031_1_gram163_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_1_gram164_run0 := by decide +kernel

private theorem box27031_1_gram164_run : box27031_1_gram163_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_1_gram164_run0 :=
  box27031_1_gram164_run0_eq

private def box27031_1_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram164_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram164_left : Option (Grid 12) := box27031_1_gram164_leftRows.map Grid.ofRows
private theorem box27031_1_gram164_left_eq : splitChild? row27031Orientation.signs box27031_1_gram164_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram164_left := by decide +kernel

private def box27031_1_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram164_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram164_right : Option (Grid 12) := box27031_1_gram164_rightRows.map Grid.ofRows
private theorem box27031_1_gram164_right_eq : splitChild? row27031Orientation.signs box27031_1_gram164_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram164_right := by decide +kernel

private def box27031_1_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram164_left.bind (run row27031Orientation.signs 4 0x109790a4a974a470))).map Grid.toRows)
private def box27031_1_gram165_run0 : Option (Grid 12) := box27031_1_gram165_run0Rows.map Grid.ofRows
private theorem box27031_1_gram165_run0_eq : (box27031_1_gram164_left.bind (run row27031Orientation.signs 4 0x109790a4a974a470)) = box27031_1_gram165_run0 := by decide +kernel

private theorem box27031_1_gram165_run : box27031_1_gram164_left.bind (run row27031Orientation.signs 4 0x109790a4a974a470) = box27031_1_gram165_run0 :=
  box27031_1_gram165_run0_eq

def box27031_1_gram165 : Tree 12 := .close 4 0x109790a4a974a470
private theorem box27031_1_gram165_checked : box27031_1_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram164_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram165_run (by decide +kernel)

private def box27031_1_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram164_right.bind (run row27031Orientation.signs 1 0xa470))).map Grid.toRows)
private def box27031_1_gram166_run0 : Option (Grid 12) := box27031_1_gram166_run0Rows.map Grid.ofRows
private theorem box27031_1_gram166_run0_eq : (box27031_1_gram164_right.bind (run row27031Orientation.signs 1 0xa470)) = box27031_1_gram166_run0 := by decide +kernel

private theorem box27031_1_gram166_run : box27031_1_gram164_right.bind (run row27031Orientation.signs 1 0xa470) = box27031_1_gram166_run0 :=
  box27031_1_gram166_run0_eq

def box27031_1_gram166 : Tree 12 := .close 1 0xa470
private theorem box27031_1_gram166_checked : box27031_1_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram164_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram166_run (by decide +kernel)

def box27031_1_gram164 : Tree 12 := .split 1 0x90a7 4 7 (-180796002362037) box27031_1_gram165 box27031_1_gram166
private theorem box27031_1_gram164_checked : box27031_1_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram163_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram164_run box27031_1_gram164_left_eq box27031_1_gram164_right_eq box27031_1_gram165_checked box27031_1_gram166_checked

private def box27031_1_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram163_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_1_gram167_run0 : Option (Grid 12) := box27031_1_gram167_run0Rows.map Grid.ofRows
private theorem box27031_1_gram167_run0_eq : (box27031_1_gram163_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_1_gram167_run0 := by decide +kernel

private theorem box27031_1_gram167_run : box27031_1_gram163_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_1_gram167_run0 :=
  box27031_1_gram167_run0_eq

private def box27031_1_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram167_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram167_left : Option (Grid 12) := box27031_1_gram167_leftRows.map Grid.ofRows
private theorem box27031_1_gram167_left_eq : splitChild? row27031Orientation.signs box27031_1_gram167_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram167_left := by decide +kernel

private def box27031_1_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram167_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram167_right : Option (Grid 12) := box27031_1_gram167_rightRows.map Grid.ofRows
private theorem box27031_1_gram167_right_eq : splitChild? row27031Orientation.signs box27031_1_gram167_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram167_right := by decide +kernel

private def box27031_1_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram167_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194))).map Grid.toRows)
private def box27031_1_gram168_run0 : Option (Grid 12) := box27031_1_gram168_run0Rows.map Grid.ofRows
private theorem box27031_1_gram168_run0_eq : (box27031_1_gram167_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194)) = box27031_1_gram168_run0 := by decide +kernel

private theorem box27031_1_gram168_run : box27031_1_gram167_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194) = box27031_1_gram168_run0 :=
  box27031_1_gram168_run0_eq

def box27031_1_gram168 : Tree 12 := .close 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194
private theorem box27031_1_gram168_checked : box27031_1_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram167_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram168_run (by decide +kernel)

private def box27031_1_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram167_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470))).map Grid.toRows)
private def box27031_1_gram169_run0 : Option (Grid 12) := box27031_1_gram169_run0Rows.map Grid.ofRows
private theorem box27031_1_gram169_run0_eq : (box27031_1_gram167_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470)) = box27031_1_gram169_run0 := by decide +kernel

private theorem box27031_1_gram169_run : box27031_1_gram167_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470) = box27031_1_gram169_run0 :=
  box27031_1_gram169_run0_eq

def box27031_1_gram169 : Tree 12 := .close 4 0xa974a94242a0a470
private theorem box27031_1_gram169_checked : box27031_1_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram167_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram169_run (by decide +kernel)

def box27031_1_gram167 : Tree 12 := .split 1 0xa270 4 7 (-180796002362037) box27031_1_gram168 box27031_1_gram169
private theorem box27031_1_gram167_checked : box27031_1_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram163_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram167_run box27031_1_gram167_left_eq box27031_1_gram167_right_eq box27031_1_gram168_checked box27031_1_gram169_checked

def box27031_1_gram163 : Tree 12 := .split 1 0xa430 0 7 (85872992000666) box27031_1_gram164 box27031_1_gram167
private theorem box27031_1_gram163_checked : box27031_1_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram155_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram163_run box27031_1_gram163_left_eq box27031_1_gram163_right_eq box27031_1_gram164_checked box27031_1_gram167_checked

def box27031_1_gram155 : Tree 12 := .split 2 0xa4977194 0 10 (-85053579284115) box27031_1_gram156 box27031_1_gram163
private theorem box27031_1_gram155_checked : box27031_1_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram154_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram155_run box27031_1_gram155_left_eq box27031_1_gram155_right_eq box27031_1_gram156_checked box27031_1_gram163_checked

private theorem box27031_1_gram170_run : box27031_1_gram154_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram154_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram154_right

private def box27031_1_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram154_right 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram170_left : Option (Grid 12) := box27031_1_gram170_leftRows.map Grid.ofRows
private theorem box27031_1_gram170_left_eq : splitChild? row27031Orientation.signs box27031_1_gram154_right 0 0 0 10 (-85053579284115) false = box27031_1_gram170_left := by decide +kernel

private def box27031_1_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram154_right 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram170_right : Option (Grid 12) := box27031_1_gram170_rightRows.map Grid.ofRows
private theorem box27031_1_gram170_right_eq : splitChild? row27031Orientation.signs box27031_1_gram154_right 0 0 0 10 (-85053579284115) true = box27031_1_gram170_right := by decide +kernel

private def box27031_1_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram170_left.bind (run row27031Orientation.signs 5 0x213032a0a270a340a130))).map Grid.toRows)
private def box27031_1_gram171_run0 : Option (Grid 12) := box27031_1_gram171_run0Rows.map Grid.ofRows
private theorem box27031_1_gram171_run0_eq : (box27031_1_gram170_left.bind (run row27031Orientation.signs 5 0x213032a0a270a340a130)) = box27031_1_gram171_run0 := by decide +kernel

private theorem box27031_1_gram171_run : box27031_1_gram170_left.bind (run row27031Orientation.signs 5 0x213032a0a270a340a130) = box27031_1_gram171_run0 :=
  box27031_1_gram171_run0_eq

private def box27031_1_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram171_run0 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27031_1_gram171_left : Option (Grid 12) := box27031_1_gram171_leftRows.map Grid.ofRows
private theorem box27031_1_gram171_left_eq : splitChild? row27031Orientation.signs box27031_1_gram171_run0 0 0 0 7 (85872992000666) false = box27031_1_gram171_left := by decide +kernel

private def box27031_1_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram171_run0 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27031_1_gram171_right : Option (Grid 12) := box27031_1_gram171_rightRows.map Grid.ofRows
private theorem box27031_1_gram171_right_eq : splitChild? row27031Orientation.signs box27031_1_gram171_run0 0 0 0 7 (85872992000666) true = box27031_1_gram171_right := by decide +kernel

private def box27031_1_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram171_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270))).map Grid.toRows)
private def box27031_1_gram172_run0 : Option (Grid 12) := box27031_1_gram172_run0Rows.map Grid.ofRows
private theorem box27031_1_gram172_run0_eq : (box27031_1_gram171_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270)) = box27031_1_gram172_run0 := by decide +kernel

private theorem box27031_1_gram172_run : box27031_1_gram171_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270) = box27031_1_gram172_run0 :=
  box27031_1_gram172_run0_eq

private def box27031_1_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram172_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram172_left : Option (Grid 12) := box27031_1_gram172_leftRows.map Grid.ofRows
private theorem box27031_1_gram172_left_eq : splitChild? row27031Orientation.signs box27031_1_gram172_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram172_left := by decide +kernel

private def box27031_1_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram172_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram172_right : Option (Grid 12) := box27031_1_gram172_rightRows.map Grid.ofRows
private theorem box27031_1_gram172_right_eq : splitChild? row27031Orientation.signs box27031_1_gram172_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram172_right := by decide +kernel

private def box27031_1_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram172_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270))).map Grid.toRows)
private def box27031_1_gram173_run0 : Option (Grid 12) := box27031_1_gram173_run0Rows.map Grid.ofRows
private theorem box27031_1_gram173_run0_eq : (box27031_1_gram172_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270)) = box27031_1_gram173_run0 := by decide +kernel

private theorem box27031_1_gram173_run : box27031_1_gram172_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270) = box27031_1_gram173_run0 :=
  box27031_1_gram173_run0_eq

def box27031_1_gram173 : Tree 12 := .close 4 0x742042a7a4974270
private theorem box27031_1_gram173_checked : box27031_1_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram172_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram173_run (by decide +kernel)

private def box27031_1_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram172_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_1_gram174_run0 : Option (Grid 12) := box27031_1_gram174_run0Rows.map Grid.ofRows
private theorem box27031_1_gram174_run0_eq : (box27031_1_gram172_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_1_gram174_run0 := by decide +kernel

private theorem box27031_1_gram174_run : box27031_1_gram172_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_1_gram174_run0 :=
  box27031_1_gram174_run0_eq

def box27031_1_gram174 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_1_gram174_checked : box27031_1_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram172_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram174_run (by decide +kernel)

def box27031_1_gram172 : Tree 12 := .split 5 0x42a0423132a0a2704270 4 7 (-133334497181353) box27031_1_gram173 box27031_1_gram174
private theorem box27031_1_gram172_checked : box27031_1_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram171_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram172_run box27031_1_gram172_left_eq box27031_1_gram172_right_eq box27031_1_gram173_checked box27031_1_gram174_checked

private def box27031_1_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram171_right.bind (run row27031Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box27031_1_gram175_run0 : Option (Grid 12) := box27031_1_gram175_run0Rows.map Grid.ofRows
private theorem box27031_1_gram175_run0_eq : (box27031_1_gram171_right.bind (run row27031Orientation.signs 3 0x713073407320)) = box27031_1_gram175_run0 := by decide +kernel

private theorem box27031_1_gram175_run : box27031_1_gram171_right.bind (run row27031Orientation.signs 3 0x713073407320) = box27031_1_gram175_run0 :=
  box27031_1_gram175_run0_eq

private def box27031_1_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram175_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram175_left : Option (Grid 12) := box27031_1_gram175_leftRows.map Grid.ofRows
private theorem box27031_1_gram175_left_eq : splitChild? row27031Orientation.signs box27031_1_gram175_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram175_left := by decide +kernel

private def box27031_1_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram175_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram175_right : Option (Grid 12) := box27031_1_gram175_rightRows.map Grid.ofRows
private theorem box27031_1_gram175_right_eq : splitChild? row27031Orientation.signs box27031_1_gram175_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram175_right := by decide +kernel

private def box27031_1_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram175_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_1_gram176_run0 : Option (Grid 12) := box27031_1_gram176_run0Rows.map Grid.ofRows
private theorem box27031_1_gram176_run0_eq : (box27031_1_gram175_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_1_gram176_run0 := by decide +kernel

private theorem box27031_1_gram176_run : box27031_1_gram175_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_1_gram176_run0 :=
  box27031_1_gram176_run0_eq

def box27031_1_gram176 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_1_gram176_checked : box27031_1_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram175_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram176_run (by decide +kernel)

private def box27031_1_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram175_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_1_gram177_run0 : Option (Grid 12) := box27031_1_gram177_run0Rows.map Grid.ofRows
private theorem box27031_1_gram177_run0_eq : (box27031_1_gram175_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_1_gram177_run0 := by decide +kernel

private theorem box27031_1_gram177_run : box27031_1_gram175_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_1_gram177_run0 :=
  box27031_1_gram177_run0_eq

def box27031_1_gram177 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_1_gram177_checked : box27031_1_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram175_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram177_run (by decide +kernel)

def box27031_1_gram175 : Tree 12 := .split 3 0x713073407320 4 7 (-133334497181353) box27031_1_gram176 box27031_1_gram177
private theorem box27031_1_gram175_checked : box27031_1_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram171_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram175_run box27031_1_gram175_left_eq box27031_1_gram175_right_eq box27031_1_gram176_checked box27031_1_gram177_checked

def box27031_1_gram171 : Tree 12 := .split 5 0x213032a0a270a340a130 0 7 (85872992000666) box27031_1_gram172 box27031_1_gram175
private theorem box27031_1_gram171_checked : box27031_1_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram170_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram171_run box27031_1_gram171_left_eq box27031_1_gram171_right_eq box27031_1_gram172_checked box27031_1_gram175_checked

private def box27031_1_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram170_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_1_gram178_run0 : Option (Grid 12) := box27031_1_gram178_run0Rows.map Grid.ofRows
private theorem box27031_1_gram178_run0_eq : (box27031_1_gram170_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_1_gram178_run0 := by decide +kernel

private theorem box27031_1_gram178_run : box27031_1_gram170_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_1_gram178_run0 :=
  box27031_1_gram178_run0_eq

private def box27031_1_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram178_run0 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27031_1_gram178_left : Option (Grid 12) := box27031_1_gram178_leftRows.map Grid.ofRows
private theorem box27031_1_gram178_left_eq : splitChild? row27031Orientation.signs box27031_1_gram178_run0 0 0 0 7 (85872992000666) false = box27031_1_gram178_left := by decide +kernel

private def box27031_1_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram178_run0 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27031_1_gram178_right : Option (Grid 12) := box27031_1_gram178_rightRows.map Grid.ofRows
private theorem box27031_1_gram178_right_eq : splitChild? row27031Orientation.signs box27031_1_gram178_run0 0 0 0 7 (85872992000666) true = box27031_1_gram178_right := by decide +kernel

private def box27031_1_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram178_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270))).map Grid.toRows)
private def box27031_1_gram179_run0 : Option (Grid 12) := box27031_1_gram179_run0Rows.map Grid.ofRows
private theorem box27031_1_gram179_run0_eq : (box27031_1_gram178_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270)) = box27031_1_gram179_run0 := by decide +kernel

private theorem box27031_1_gram179_run : box27031_1_gram178_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270) = box27031_1_gram179_run0 :=
  box27031_1_gram179_run0_eq

def box27031_1_gram179 : Tree 12 := .close 6 0x4297927474a042a0a470a270
private theorem box27031_1_gram179_checked : box27031_1_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram178_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram179_run (by decide +kernel)

private def box27031_1_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram178_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320))).map Grid.toRows)
private def box27031_1_gram180_run0 : Option (Grid 12) := box27031_1_gram180_run0Rows.map Grid.ofRows
private theorem box27031_1_gram180_run0_eq : (box27031_1_gram178_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320)) = box27031_1_gram180_run0 := by decide +kernel

private theorem box27031_1_gram180_run : box27031_1_gram178_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320) = box27031_1_gram180_run0 :=
  box27031_1_gram180_run0_eq

private def box27031_1_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram180_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram180_left : Option (Grid 12) := box27031_1_gram180_leftRows.map Grid.ofRows
private theorem box27031_1_gram180_left_eq : splitChild? row27031Orientation.signs box27031_1_gram180_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram180_left := by decide +kernel

private def box27031_1_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram180_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram180_right : Option (Grid 12) := box27031_1_gram180_rightRows.map Grid.ofRows
private theorem box27031_1_gram180_right_eq : splitChild? row27031Orientation.signs box27031_1_gram180_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram180_right := by decide +kernel

private def box27031_1_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram180_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_1_gram181_run0 : Option (Grid 12) := box27031_1_gram181_run0Rows.map Grid.ofRows
private theorem box27031_1_gram181_run0_eq : (box27031_1_gram180_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_1_gram181_run0 := by decide +kernel

private theorem box27031_1_gram181_run : box27031_1_gram180_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_1_gram181_run0 :=
  box27031_1_gram181_run0_eq

def box27031_1_gram181 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_1_gram181_checked : box27031_1_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram180_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram181_run (by decide +kernel)

private def box27031_1_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram180_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140))).map Grid.toRows)
private def box27031_1_gram182_run0 : Option (Grid 12) := box27031_1_gram182_run0Rows.map Grid.ofRows
private theorem box27031_1_gram182_run0_eq : (box27031_1_gram180_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140)) = box27031_1_gram182_run0 := by decide +kernel

private theorem box27031_1_gram182_run : box27031_1_gram180_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140) = box27031_1_gram182_run0 :=
  box27031_1_gram182_run0_eq

def box27031_1_gram182 : Tree 12 := .close 6 0x10949174907474a0a4707140
private theorem box27031_1_gram182_checked : box27031_1_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram180_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram182_run (by decide +kernel)

def box27031_1_gram180 : Tree 12 := .split 5 0x713090a7a27073407320 4 7 (-133334497181353) box27031_1_gram181 box27031_1_gram182
private theorem box27031_1_gram180_checked : box27031_1_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram178_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram180_run box27031_1_gram180_left_eq box27031_1_gram180_right_eq box27031_1_gram181_checked box27031_1_gram182_checked

def box27031_1_gram178 : Tree 12 := .split 1 0xa430 0 7 (85872992000666) box27031_1_gram179 box27031_1_gram180
private theorem box27031_1_gram178_checked : box27031_1_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram170_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram178_run box27031_1_gram178_left_eq box27031_1_gram178_right_eq box27031_1_gram179_checked box27031_1_gram180_checked

def box27031_1_gram170 : Tree 12 := .split 0 0x0 0 10 (-85053579284115) box27031_1_gram171 box27031_1_gram178
private theorem box27031_1_gram170_checked : box27031_1_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram154_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram170_run box27031_1_gram170_left_eq box27031_1_gram170_right_eq box27031_1_gram171_checked box27031_1_gram178_checked

def box27031_1_gram154 : Tree 12 := .split 0 0x0 4 7 (-157065249771695) box27031_1_gram155 box27031_1_gram170
private theorem box27031_1_gram154_checked : box27031_1_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram134_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram154_run box27031_1_gram154_left_eq box27031_1_gram154_right_eq box27031_1_gram155_checked box27031_1_gram170_checked

def box27031_1_gram134 : Tree 12 := .split 0 0x0 0 7 (62142239410324) box27031_1_gram135 box27031_1_gram154
private theorem box27031_1_gram134_checked : box27031_1_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram133_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram134_run box27031_1_gram134_left_eq box27031_1_gram134_right_eq box27031_1_gram135_checked box27031_1_gram154_checked

private def box27031_1_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram133_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_1_gram183_run0 : Option (Grid 12) := box27031_1_gram183_run0Rows.map Grid.ofRows
private theorem box27031_1_gram183_run0_eq : (box27031_1_gram133_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_1_gram183_run0 := by decide +kernel

private theorem box27031_1_gram183_run : box27031_1_gram133_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_1_gram183_run0 :=
  box27031_1_gram183_run0_eq

private def box27031_1_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram183_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27031_1_gram183_left : Option (Grid 12) := box27031_1_gram183_leftRows.map Grid.ofRows
private theorem box27031_1_gram183_left_eq : splitChild? row27031Orientation.signs box27031_1_gram183_run0 0 0 0 7 (62142239410324) false = box27031_1_gram183_left := by decide +kernel

private def box27031_1_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram183_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27031_1_gram183_right : Option (Grid 12) := box27031_1_gram183_rightRows.map Grid.ofRows
private theorem box27031_1_gram183_right_eq : splitChild? row27031Orientation.signs box27031_1_gram183_run0 0 0 0 7 (62142239410324) true = box27031_1_gram183_right := by decide +kernel

private def box27031_1_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram183_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_1_gram184_run0 : Option (Grid 12) := box27031_1_gram184_run0Rows.map Grid.ofRows
private theorem box27031_1_gram184_run0_eq : (box27031_1_gram183_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_1_gram184_run0 := by decide +kernel

private theorem box27031_1_gram184_run : box27031_1_gram183_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_1_gram184_run0 :=
  box27031_1_gram184_run0_eq

private def box27031_1_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram184_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram184_left : Option (Grid 12) := box27031_1_gram184_leftRows.map Grid.ofRows
private theorem box27031_1_gram184_left_eq : splitChild? row27031Orientation.signs box27031_1_gram184_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram184_left := by decide +kernel

private def box27031_1_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram184_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram184_right : Option (Grid 12) := box27031_1_gram184_rightRows.map Grid.ofRows
private theorem box27031_1_gram184_right_eq : splitChild? row27031Orientation.signs box27031_1_gram184_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram184_right := by decide +kernel

private def box27031_1_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram184_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_1_gram185_run0 : Option (Grid 12) := box27031_1_gram185_run0Rows.map Grid.ofRows
private theorem box27031_1_gram185_run0_eq : (box27031_1_gram184_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_1_gram185_run0 := by decide +kernel

private theorem box27031_1_gram185_run : box27031_1_gram184_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_1_gram185_run0 :=
  box27031_1_gram185_run0_eq

def box27031_1_gram185 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_1_gram185_checked : box27031_1_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram184_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram185_run (by decide +kernel)

private def box27031_1_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram184_right.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_1_gram186_run0 : Option (Grid 12) := box27031_1_gram186_run0Rows.map Grid.ofRows
private theorem box27031_1_gram186_run0_eq : (box27031_1_gram184_right.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470)) = box27031_1_gram186_run0 := by decide +kernel

private theorem box27031_1_gram186_run : box27031_1_gram184_right.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470) = box27031_1_gram186_run0 :=
  box27031_1_gram186_run0_eq

def box27031_1_gram186 : Tree 12 := .close 6 0xa74074a9a497a97474a0a470
private theorem box27031_1_gram186_checked : box27031_1_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram184_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram186_run (by decide +kernel)

def box27031_1_gram184 : Tree 12 := .split 1 0x90a7 4 7 (-157065249771695) box27031_1_gram185 box27031_1_gram186
private theorem box27031_1_gram184_checked : box27031_1_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram183_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram184_run box27031_1_gram184_left_eq box27031_1_gram184_right_eq box27031_1_gram185_checked box27031_1_gram186_checked

private theorem box27031_1_gram187_run : box27031_1_gram183_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram183_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram183_right

private def box27031_1_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram183_right 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram187_left : Option (Grid 12) := box27031_1_gram187_leftRows.map Grid.ofRows
private theorem box27031_1_gram187_left_eq : splitChild? row27031Orientation.signs box27031_1_gram183_right 0 0 4 7 (-157065249771695) false = box27031_1_gram187_left := by decide +kernel

private def box27031_1_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram183_right 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram187_right : Option (Grid 12) := box27031_1_gram187_rightRows.map Grid.ofRows
private theorem box27031_1_gram187_right_eq : splitChild? row27031Orientation.signs box27031_1_gram183_right 0 0 4 7 (-157065249771695) true = box27031_1_gram187_right := by decide +kernel

private def box27031_1_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram187_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_1_gram188_run0 : Option (Grid 12) := box27031_1_gram188_run0Rows.map Grid.ofRows
private theorem box27031_1_gram188_run0_eq : (box27031_1_gram187_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_1_gram188_run0 := by decide +kernel

private theorem box27031_1_gram188_run : box27031_1_gram187_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_1_gram188_run0 :=
  box27031_1_gram188_run0_eq

private def box27031_1_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram188_run0 0 0 0 10 (-37264309016809) false).map Grid.toRows)
private def box27031_1_gram188_left : Option (Grid 12) := box27031_1_gram188_leftRows.map Grid.ofRows
private theorem box27031_1_gram188_left_eq : splitChild? row27031Orientation.signs box27031_1_gram188_run0 0 0 0 10 (-37264309016809) false = box27031_1_gram188_left := by decide +kernel

private def box27031_1_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram188_run0 0 0 0 10 (-37264309016809) true).map Grid.toRows)
private def box27031_1_gram188_right : Option (Grid 12) := box27031_1_gram188_rightRows.map Grid.ofRows
private theorem box27031_1_gram188_right_eq : splitChild? row27031Orientation.signs box27031_1_gram188_run0 0 0 0 10 (-37264309016809) true = box27031_1_gram188_right := by decide +kernel

private theorem box27031_1_gram189_run : box27031_1_gram188_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram188_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram188_left

private def box27031_1_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram188_left 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27031_1_gram189_left : Option (Grid 12) := box27031_1_gram189_leftRows.map Grid.ofRows
private theorem box27031_1_gram189_left_eq : splitChild? row27031Orientation.signs box27031_1_gram188_left 0 0 0 7 (85872992000666) false = box27031_1_gram189_left := by decide +kernel

private def box27031_1_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram188_left 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27031_1_gram189_right : Option (Grid 12) := box27031_1_gram189_rightRows.map Grid.ofRows
private theorem box27031_1_gram189_right_eq : splitChild? row27031Orientation.signs box27031_1_gram188_left 0 0 0 7 (85872992000666) true = box27031_1_gram189_right := by decide +kernel

private def box27031_1_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram189_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a49774a0a470))).map Grid.toRows)
private def box27031_1_gram190_run0 : Option (Grid 12) := box27031_1_gram190_run0Rows.map Grid.ofRows
private theorem box27031_1_gram190_run0_eq : (box27031_1_gram189_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a49774a0a470)) = box27031_1_gram190_run0 := by decide +kernel

private theorem box27031_1_gram190_run : box27031_1_gram189_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a49774a0a470) = box27031_1_gram190_run0 :=
  box27031_1_gram190_run0_eq

def box27031_1_gram190 : Tree 12 := .close 6 0xa974a94090a7a49774a0a470
private theorem box27031_1_gram190_checked : box27031_1_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram189_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram190_run (by decide +kernel)

private def box27031_1_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram189_right.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_1_gram191_run0 : Option (Grid 12) := box27031_1_gram191_run0Rows.map Grid.ofRows
private theorem box27031_1_gram191_run0_eq : (box27031_1_gram189_right.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_1_gram191_run0 := by decide +kernel

private theorem box27031_1_gram191_run : box27031_1_gram189_right.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_1_gram191_run0 :=
  box27031_1_gram191_run0_eq

private def box27031_1_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram191_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram191_left : Option (Grid 12) := box27031_1_gram191_leftRows.map Grid.ofRows
private theorem box27031_1_gram191_left_eq : splitChild? row27031Orientation.signs box27031_1_gram191_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram191_left := by decide +kernel

private def box27031_1_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram191_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram191_right : Option (Grid 12) := box27031_1_gram191_rightRows.map Grid.ofRows
private theorem box27031_1_gram191_right_eq : splitChild? row27031Orientation.signs box27031_1_gram191_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram191_right := by decide +kernel

private def box27031_1_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram191_left.bind (run row27031Orientation.signs 6 0xa094907292a790a7a497a974))).map Grid.toRows)
private def box27031_1_gram192_run0 : Option (Grid 12) := box27031_1_gram192_run0Rows.map Grid.ofRows
private theorem box27031_1_gram192_run0_eq : (box27031_1_gram191_left.bind (run row27031Orientation.signs 6 0xa094907292a790a7a497a974)) = box27031_1_gram192_run0 := by decide +kernel

private theorem box27031_1_gram192_run : box27031_1_gram191_left.bind (run row27031Orientation.signs 6 0xa094907292a790a7a497a974) = box27031_1_gram192_run0 :=
  box27031_1_gram192_run0_eq

def box27031_1_gram192 : Tree 12 := .close 6 0xa094907292a790a7a497a974
private theorem box27031_1_gram192_checked : box27031_1_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram191_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram192_run (by decide +kernel)

private def box27031_1_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram191_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470))).map Grid.toRows)
private def box27031_1_gram193_run0 : Option (Grid 12) := box27031_1_gram193_run0Rows.map Grid.ofRows
private theorem box27031_1_gram193_run0_eq : (box27031_1_gram191_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470)) = box27031_1_gram193_run0 := by decide +kernel

private theorem box27031_1_gram193_run : box27031_1_gram191_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470) = box27031_1_gram193_run0 :=
  box27031_1_gram193_run0_eq

def box27031_1_gram193 : Tree 12 := .close 4 0xa974a94242a0a470
private theorem box27031_1_gram193_checked : box27031_1_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram191_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram193_run (by decide +kernel)

def box27031_1_gram191 : Tree 12 := .split 2 0xa470a270 4 7 (-180796002362037) box27031_1_gram192 box27031_1_gram193
private theorem box27031_1_gram191_checked : box27031_1_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram189_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram191_run box27031_1_gram191_left_eq box27031_1_gram191_right_eq box27031_1_gram192_checked box27031_1_gram193_checked

def box27031_1_gram189 : Tree 12 := .split 0 0x0 0 7 (85872992000666) box27031_1_gram190 box27031_1_gram191
private theorem box27031_1_gram189_checked : box27031_1_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram188_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram189_run box27031_1_gram189_left_eq box27031_1_gram189_right_eq box27031_1_gram190_checked box27031_1_gram191_checked

private theorem box27031_1_gram194_run : box27031_1_gram188_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram188_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram188_right

private def box27031_1_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram188_right 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27031_1_gram194_left : Option (Grid 12) := box27031_1_gram194_leftRows.map Grid.ofRows
private theorem box27031_1_gram194_left_eq : splitChild? row27031Orientation.signs box27031_1_gram188_right 0 0 0 7 (85872992000666) false = box27031_1_gram194_left := by decide +kernel

private def box27031_1_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram188_right 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27031_1_gram194_right : Option (Grid 12) := box27031_1_gram194_rightRows.map Grid.ofRows
private theorem box27031_1_gram194_right_eq : splitChild? row27031Orientation.signs box27031_1_gram188_right 0 0 0 7 (85872992000666) true = box27031_1_gram194_right := by decide +kernel

private def box27031_1_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram194_left.bind (run row27031Orientation.signs 17 0xa094a974907292a174a0a940a140214090a7a497a974917474a042a0a470a2707140))).map Grid.toRows)
private def box27031_1_gram195_run0 : Option (Grid 12) := box27031_1_gram195_run0Rows.map Grid.ofRows
private theorem box27031_1_gram195_run0_eq : (box27031_1_gram194_left.bind (run row27031Orientation.signs 17 0xa094a974907292a174a0a940a140214090a7a497a974917474a042a0a470a2707140)) = box27031_1_gram195_run0 := by decide +kernel

private theorem box27031_1_gram195_run : box27031_1_gram194_left.bind (run row27031Orientation.signs 17 0xa094a974907292a174a0a940a140214090a7a497a974917474a042a0a470a2707140) = box27031_1_gram195_run0 :=
  box27031_1_gram195_run0_eq

def box27031_1_gram195 : Tree 12 := .close 17 0xa094a974907292a174a0a940a140214090a7a497a974917474a042a0a470a2707140
private theorem box27031_1_gram195_checked : box27031_1_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram194_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram195_run (by decide +kernel)

private def box27031_1_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram194_right.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_1_gram196_run0 : Option (Grid 12) := box27031_1_gram196_run0Rows.map Grid.ofRows
private theorem box27031_1_gram196_run0_eq : (box27031_1_gram194_right.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_1_gram196_run0 := by decide +kernel

private theorem box27031_1_gram196_run : box27031_1_gram194_right.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_1_gram196_run0 :=
  box27031_1_gram196_run0_eq

private def box27031_1_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram196_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram196_left : Option (Grid 12) := box27031_1_gram196_leftRows.map Grid.ofRows
private theorem box27031_1_gram196_left_eq : splitChild? row27031Orientation.signs box27031_1_gram196_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram196_left := by decide +kernel

private def box27031_1_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram196_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram196_right : Option (Grid 12) := box27031_1_gram196_rightRows.map Grid.ofRows
private theorem box27031_1_gram196_right_eq : splitChild? row27031Orientation.signs box27031_1_gram196_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram196_right := by decide +kernel

private def box27031_1_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram196_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974))).map Grid.toRows)
private def box27031_1_gram197_run0 : Option (Grid 12) := box27031_1_gram197_run0Rows.map Grid.ofRows
private theorem box27031_1_gram197_run0_eq : (box27031_1_gram196_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974)) = box27031_1_gram197_run0 := by decide +kernel

private theorem box27031_1_gram197_run : box27031_1_gram196_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974) = box27031_1_gram197_run0 :=
  box27031_1_gram197_run0_eq

def box27031_1_gram197 : Tree 12 := .close 6 0xa094a974907292a7a497a974
private theorem box27031_1_gram197_checked : box27031_1_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram196_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram197_run (by decide +kernel)

private def box27031_1_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram196_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470))).map Grid.toRows)
private def box27031_1_gram198_run0 : Option (Grid 12) := box27031_1_gram198_run0Rows.map Grid.ofRows
private theorem box27031_1_gram198_run0_eq : (box27031_1_gram196_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470)) = box27031_1_gram198_run0 := by decide +kernel

private theorem box27031_1_gram198_run : box27031_1_gram196_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470) = box27031_1_gram198_run0 :=
  box27031_1_gram198_run0_eq

def box27031_1_gram198 : Tree 12 := .close 4 0xa294a97442a0a470
private theorem box27031_1_gram198_checked : box27031_1_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram196_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram198_run (by decide +kernel)

def box27031_1_gram196 : Tree 12 := .split 2 0xa470a270 4 7 (-180796002362037) box27031_1_gram197 box27031_1_gram198
private theorem box27031_1_gram196_checked : box27031_1_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram194_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram196_run box27031_1_gram196_left_eq box27031_1_gram196_right_eq box27031_1_gram197_checked box27031_1_gram198_checked

def box27031_1_gram194 : Tree 12 := .split 0 0x0 0 7 (85872992000666) box27031_1_gram195 box27031_1_gram196
private theorem box27031_1_gram194_checked : box27031_1_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram188_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram194_run box27031_1_gram194_left_eq box27031_1_gram194_right_eq box27031_1_gram195_checked box27031_1_gram196_checked

def box27031_1_gram188 : Tree 12 := .split 1 0xa497 0 10 (-37264309016809) box27031_1_gram189 box27031_1_gram194
private theorem box27031_1_gram188_checked : box27031_1_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram187_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram188_run box27031_1_gram188_left_eq box27031_1_gram188_right_eq box27031_1_gram189_checked box27031_1_gram194_checked

private theorem box27031_1_gram199_run : box27031_1_gram187_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram187_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram187_right

private def box27031_1_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram187_right 0 0 0 10 (-37264309016809) false).map Grid.toRows)
private def box27031_1_gram199_left : Option (Grid 12) := box27031_1_gram199_leftRows.map Grid.ofRows
private theorem box27031_1_gram199_left_eq : splitChild? row27031Orientation.signs box27031_1_gram187_right 0 0 0 10 (-37264309016809) false = box27031_1_gram199_left := by decide +kernel

private def box27031_1_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram187_right 0 0 0 10 (-37264309016809) true).map Grid.toRows)
private def box27031_1_gram199_right : Option (Grid 12) := box27031_1_gram199_rightRows.map Grid.ofRows
private theorem box27031_1_gram199_right_eq : splitChild? row27031Orientation.signs box27031_1_gram187_right 0 0 0 10 (-37264309016809) true = box27031_1_gram199_right := by decide +kernel

private def box27031_1_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram199_left.bind (run row27031Orientation.signs 22 0x927492a174a042a021a0a940a14074a990a7a497a9749174a470a940714074a990a7a49771a474a0a470a270))).map Grid.toRows)
private def box27031_1_gram200_run0 : Option (Grid 12) := box27031_1_gram200_run0Rows.map Grid.ofRows
private theorem box27031_1_gram200_run0_eq : (box27031_1_gram199_left.bind (run row27031Orientation.signs 22 0x927492a174a042a021a0a940a14074a990a7a497a9749174a470a940714074a990a7a49771a474a0a470a270)) = box27031_1_gram200_run0 := by decide +kernel

private theorem box27031_1_gram200_run : box27031_1_gram199_left.bind (run row27031Orientation.signs 22 0x927492a174a042a021a0a940a14074a990a7a497a9749174a470a940714074a990a7a49771a474a0a470a270) = box27031_1_gram200_run0 :=
  box27031_1_gram200_run0_eq

def box27031_1_gram200 : Tree 12 := .close 22 0x927492a174a042a021a0a940a14074a990a7a497a9749174a470a940714074a990a7a49771a474a0a470a270
private theorem box27031_1_gram200_checked : box27031_1_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram199_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram200_run (by decide +kernel)

private def box27031_1_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram199_right.bind (run row27031Orientation.signs 13 0x429792a191747140713073a021a0a340a140a97442a0a470a270))).map Grid.toRows)
private def box27031_1_gram201_run0 : Option (Grid 12) := box27031_1_gram201_run0Rows.map Grid.ofRows
private theorem box27031_1_gram201_run0_eq : (box27031_1_gram199_right.bind (run row27031Orientation.signs 13 0x429792a191747140713073a021a0a340a140a97442a0a470a270)) = box27031_1_gram201_run0 := by decide +kernel

private theorem box27031_1_gram201_run : box27031_1_gram199_right.bind (run row27031Orientation.signs 13 0x429792a191747140713073a021a0a340a140a97442a0a470a270) = box27031_1_gram201_run0 :=
  box27031_1_gram201_run0_eq

def box27031_1_gram201 : Tree 12 := .close 13 0x429792a191747140713073a021a0a340a140a97442a0a470a270
private theorem box27031_1_gram201_checked : box27031_1_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram199_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram201_run (by decide +kernel)

def box27031_1_gram199 : Tree 12 := .split 0 0x0 0 10 (-37264309016809) box27031_1_gram200 box27031_1_gram201
private theorem box27031_1_gram199_checked : box27031_1_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram187_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram199_run box27031_1_gram199_left_eq box27031_1_gram199_right_eq box27031_1_gram200_checked box27031_1_gram201_checked

def box27031_1_gram187 : Tree 12 := .split 0 0x0 4 7 (-157065249771695) box27031_1_gram188 box27031_1_gram199
private theorem box27031_1_gram187_checked : box27031_1_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram183_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram187_run box27031_1_gram187_left_eq box27031_1_gram187_right_eq box27031_1_gram188_checked box27031_1_gram199_checked

def box27031_1_gram183 : Tree 12 := .split 1 0xa430 0 7 (62142239410324) box27031_1_gram184 box27031_1_gram187
private theorem box27031_1_gram183_checked : box27031_1_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram133_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram183_run box27031_1_gram183_left_eq box27031_1_gram183_right_eq box27031_1_gram184_checked box27031_1_gram187_checked

def box27031_1_gram133 : Tree 12 := .split 1 0xa497 0 10 (-61158944150462) box27031_1_gram134 box27031_1_gram183
private theorem box27031_1_gram133_checked : box27031_1_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram132_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram133_run box27031_1_gram133_left_eq box27031_1_gram133_right_eq box27031_1_gram134_checked box27031_1_gram183_checked

private theorem box27031_1_gram202_run : box27031_1_gram132_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram132_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram132_right

private def box27031_1_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram132_right 0 0 0 10 (-61158944150462) false).map Grid.toRows)
private def box27031_1_gram202_left : Option (Grid 12) := box27031_1_gram202_leftRows.map Grid.ofRows
private theorem box27031_1_gram202_left_eq : splitChild? row27031Orientation.signs box27031_1_gram132_right 0 0 0 10 (-61158944150462) false = box27031_1_gram202_left := by decide +kernel

private def box27031_1_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram132_right 0 0 0 10 (-61158944150462) true).map Grid.toRows)
private def box27031_1_gram202_right : Option (Grid 12) := box27031_1_gram202_rightRows.map Grid.ofRows
private theorem box27031_1_gram202_right_eq : splitChild? row27031Orientation.signs box27031_1_gram132_right 0 0 0 10 (-61158944150462) true = box27031_1_gram202_right := by decide +kernel

private def box27031_1_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram202_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_1_gram203_run0 : Option (Grid 12) := box27031_1_gram203_run0Rows.map Grid.ofRows
private theorem box27031_1_gram203_run0_eq : (box27031_1_gram202_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_1_gram203_run0 := by decide +kernel

private theorem box27031_1_gram203_run : box27031_1_gram202_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_1_gram203_run0 :=
  box27031_1_gram203_run0_eq

private def box27031_1_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram203_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram203_left : Option (Grid 12) := box27031_1_gram203_leftRows.map Grid.ofRows
private theorem box27031_1_gram203_left_eq : splitChild? row27031Orientation.signs box27031_1_gram203_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram203_left := by decide +kernel

private def box27031_1_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram203_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram203_right : Option (Grid 12) := box27031_1_gram203_rightRows.map Grid.ofRows
private theorem box27031_1_gram203_right_eq : splitChild? row27031Orientation.signs box27031_1_gram203_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram203_right := by decide +kernel

private theorem box27031_1_gram204_run : box27031_1_gram203_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram203_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram203_left

private def box27031_1_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram203_left 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27031_1_gram204_left : Option (Grid 12) := box27031_1_gram204_leftRows.map Grid.ofRows
private theorem box27031_1_gram204_left_eq : splitChild? row27031Orientation.signs box27031_1_gram203_left 0 0 0 7 (62142239410324) false = box27031_1_gram204_left := by decide +kernel

private def box27031_1_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram203_left 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27031_1_gram204_right : Option (Grid 12) := box27031_1_gram204_rightRows.map Grid.ofRows
private theorem box27031_1_gram204_right_eq : splitChild? row27031Orientation.signs box27031_1_gram203_left 0 0 0 7 (62142239410324) true = box27031_1_gram204_right := by decide +kernel

private def box27031_1_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram204_left.bind (run row27031Orientation.signs 10 0x8074804387a0847080737340734187a071407120))).map Grid.toRows)
private def box27031_1_gram205_run0 : Option (Grid 12) := box27031_1_gram205_run0Rows.map Grid.ofRows
private theorem box27031_1_gram205_run0_eq : (box27031_1_gram204_left.bind (run row27031Orientation.signs 10 0x8074804387a0847080737340734187a071407120)) = box27031_1_gram205_run0 := by decide +kernel

private theorem box27031_1_gram205_run : box27031_1_gram204_left.bind (run row27031Orientation.signs 10 0x8074804387a0847080737340734187a071407120) = box27031_1_gram205_run0 :=
  box27031_1_gram205_run0_eq

def box27031_1_gram205 : Tree 12 := .close 10 0x8074804387a0847080737340734187a071407120
private theorem box27031_1_gram205_checked : box27031_1_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram204_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram205_run (by decide +kernel)

private def box27031_1_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram204_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_1_gram206_run0 : Option (Grid 12) := box27031_1_gram206_run0Rows.map Grid.ofRows
private theorem box27031_1_gram206_run0_eq : (box27031_1_gram204_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_1_gram206_run0 := by decide +kernel

private theorem box27031_1_gram206_run : box27031_1_gram204_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_1_gram206_run0 :=
  box27031_1_gram206_run0_eq

private def box27031_1_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram206_run0 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram206_left : Option (Grid 12) := box27031_1_gram206_leftRows.map Grid.ofRows
private theorem box27031_1_gram206_left_eq : splitChild? row27031Orientation.signs box27031_1_gram206_run0 0 0 0 10 (-85053579284115) false = box27031_1_gram206_left := by decide +kernel

private def box27031_1_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram206_run0 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram206_right : Option (Grid 12) := box27031_1_gram206_rightRows.map Grid.ofRows
private theorem box27031_1_gram206_right_eq : splitChild? row27031Orientation.signs box27031_1_gram206_run0 0 0 0 10 (-85053579284115) true = box27031_1_gram206_right := by decide +kernel

private def box27031_1_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram206_left.bind (run row27031Orientation.signs 13 0xa074a4717140713073417120213073a032a0a270a130a410a310))).map Grid.toRows)
private def box27031_1_gram207_run0 : Option (Grid 12) := box27031_1_gram207_run0Rows.map Grid.ofRows
private theorem box27031_1_gram207_run0_eq : (box27031_1_gram206_left.bind (run row27031Orientation.signs 13 0xa074a4717140713073417120213073a032a0a270a130a410a310)) = box27031_1_gram207_run0 := by decide +kernel

private theorem box27031_1_gram207_run : box27031_1_gram206_left.bind (run row27031Orientation.signs 13 0xa074a4717140713073417120213073a032a0a270a130a410a310) = box27031_1_gram207_run0 :=
  box27031_1_gram207_run0_eq

def box27031_1_gram207 : Tree 12 := .close 13 0xa074a4717140713073417120213073a032a0a270a130a410a310
private theorem box27031_1_gram207_checked : box27031_1_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram206_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram207_run (by decide +kernel)

private def box27031_1_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram206_right.bind (run row27031Orientation.signs 20 0x80a48043804184a0a470a4717130734171307341713073417120213073a032a0a270a130a410a310))).map Grid.toRows)
private def box27031_1_gram208_run0 : Option (Grid 12) := box27031_1_gram208_run0Rows.map Grid.ofRows
private theorem box27031_1_gram208_run0_eq : (box27031_1_gram206_right.bind (run row27031Orientation.signs 20 0x80a48043804184a0a470a4717130734171307341713073417120213073a032a0a270a130a410a310)) = box27031_1_gram208_run0 := by decide +kernel

private theorem box27031_1_gram208_run : box27031_1_gram206_right.bind (run row27031Orientation.signs 20 0x80a48043804184a0a470a4717130734171307341713073417120213073a032a0a270a130a410a310) = box27031_1_gram208_run0 :=
  box27031_1_gram208_run0_eq

def box27031_1_gram208 : Tree 12 := .close 20 0x80a48043804184a0a470a4717130734171307341713073417120213073a032a0a270a130a410a310
private theorem box27031_1_gram208_checked : box27031_1_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram206_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram208_run (by decide +kernel)

def box27031_1_gram206 : Tree 12 := .split 1 0x7140 0 10 (-85053579284115) box27031_1_gram207 box27031_1_gram208
private theorem box27031_1_gram206_checked : box27031_1_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram204_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram206_run box27031_1_gram206_left_eq box27031_1_gram206_right_eq box27031_1_gram207_checked box27031_1_gram208_checked

def box27031_1_gram204 : Tree 12 := .split 0 0x0 0 7 (62142239410324) box27031_1_gram205 box27031_1_gram206
private theorem box27031_1_gram204_checked : box27031_1_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram203_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram204_run box27031_1_gram204_left_eq box27031_1_gram204_right_eq box27031_1_gram205_checked box27031_1_gram206_checked

private def box27031_1_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram203_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_1_gram209_run0 : Option (Grid 12) := box27031_1_gram209_run0Rows.map Grid.ofRows
private theorem box27031_1_gram209_run0_eq : (box27031_1_gram203_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_1_gram209_run0 := by decide +kernel

private theorem box27031_1_gram209_run : box27031_1_gram203_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_1_gram209_run0 :=
  box27031_1_gram209_run0_eq

private def box27031_1_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram209_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27031_1_gram209_left : Option (Grid 12) := box27031_1_gram209_leftRows.map Grid.ofRows
private theorem box27031_1_gram209_left_eq : splitChild? row27031Orientation.signs box27031_1_gram209_run0 0 0 0 7 (62142239410324) false = box27031_1_gram209_left := by decide +kernel

private def box27031_1_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram209_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27031_1_gram209_right : Option (Grid 12) := box27031_1_gram209_rightRows.map Grid.ofRows
private theorem box27031_1_gram209_right_eq : splitChild? row27031Orientation.signs box27031_1_gram209_run0 0 0 0 7 (62142239410324) true = box27031_1_gram209_right := by decide +kernel

private def box27031_1_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram209_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_1_gram210_run0 : Option (Grid 12) := box27031_1_gram210_run0Rows.map Grid.ofRows
private theorem box27031_1_gram210_run0_eq : (box27031_1_gram209_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_1_gram210_run0 := by decide +kernel

private theorem box27031_1_gram210_run : box27031_1_gram209_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_1_gram210_run0 :=
  box27031_1_gram210_run0_eq

def box27031_1_gram210 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_1_gram210_checked : box27031_1_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram209_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram210_run (by decide +kernel)

private def box27031_1_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram209_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_1_gram211_run0 : Option (Grid 12) := box27031_1_gram211_run0Rows.map Grid.ofRows
private theorem box27031_1_gram211_run0_eq : (box27031_1_gram209_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_1_gram211_run0 := by decide +kernel

private theorem box27031_1_gram211_run : box27031_1_gram209_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_1_gram211_run0 :=
  box27031_1_gram211_run0_eq

def box27031_1_gram211 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_1_gram211_checked : box27031_1_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram209_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram211_run (by decide +kernel)

def box27031_1_gram209 : Tree 12 := .split 2 0x73417140 0 7 (62142239410324) box27031_1_gram210 box27031_1_gram211
private theorem box27031_1_gram209_checked : box27031_1_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram203_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram209_run box27031_1_gram209_left_eq box27031_1_gram209_right_eq box27031_1_gram210_checked box27031_1_gram211_checked

def box27031_1_gram203 : Tree 12 := .split 2 0xa130a410 4 7 (-62142239410325) box27031_1_gram204 box27031_1_gram209
private theorem box27031_1_gram203_checked : box27031_1_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram202_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram203_run box27031_1_gram203_left_eq box27031_1_gram203_right_eq box27031_1_gram204_checked box27031_1_gram209_checked

private def box27031_1_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram202_right.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_1_gram212_run0 : Option (Grid 12) := box27031_1_gram212_run0Rows.map Grid.ofRows
private theorem box27031_1_gram212_run0_eq : (box27031_1_gram202_right.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_1_gram212_run0 := by decide +kernel

private theorem box27031_1_gram212_run : box27031_1_gram202_right.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_1_gram212_run0 :=
  box27031_1_gram212_run0_eq

private def box27031_1_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram212_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram212_left : Option (Grid 12) := box27031_1_gram212_leftRows.map Grid.ofRows
private theorem box27031_1_gram212_left_eq : splitChild? row27031Orientation.signs box27031_1_gram212_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram212_left := by decide +kernel

private def box27031_1_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram212_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram212_right : Option (Grid 12) := box27031_1_gram212_rightRows.map Grid.ofRows
private theorem box27031_1_gram212_right_eq : splitChild? row27031Orientation.signs box27031_1_gram212_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram212_right := by decide +kernel

private def box27031_1_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram212_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_1_gram213_run0 : Option (Grid 12) := box27031_1_gram213_run0Rows.map Grid.ofRows
private theorem box27031_1_gram213_run0_eq : (box27031_1_gram212_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_1_gram213_run0 := by decide +kernel

private theorem box27031_1_gram213_run : box27031_1_gram212_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_1_gram213_run0 :=
  box27031_1_gram213_run0_eq

private def box27031_1_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram213_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27031_1_gram213_left : Option (Grid 12) := box27031_1_gram213_leftRows.map Grid.ofRows
private theorem box27031_1_gram213_left_eq : splitChild? row27031Orientation.signs box27031_1_gram213_run0 0 0 0 7 (62142239410324) false = box27031_1_gram213_left := by decide +kernel

private def box27031_1_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram213_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27031_1_gram213_right : Option (Grid 12) := box27031_1_gram213_rightRows.map Grid.ofRows
private theorem box27031_1_gram213_right_eq : splitChild? row27031Orientation.signs box27031_1_gram213_run0 0 0 0 7 (62142239410324) true = box27031_1_gram213_right := by decide +kernel

private def box27031_1_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram213_left.bind (run row27031Orientation.signs 8 0xa083a370734080a47341a47071407120))).map Grid.toRows)
private def box27031_1_gram214_run0 : Option (Grid 12) := box27031_1_gram214_run0Rows.map Grid.ofRows
private theorem box27031_1_gram214_run0_eq : (box27031_1_gram213_left.bind (run row27031Orientation.signs 8 0xa083a370734080a47341a47071407120)) = box27031_1_gram214_run0 := by decide +kernel

private theorem box27031_1_gram214_run : box27031_1_gram213_left.bind (run row27031Orientation.signs 8 0xa083a370734080a47341a47071407120) = box27031_1_gram214_run0 :=
  box27031_1_gram214_run0_eq

def box27031_1_gram214 : Tree 12 := .close 8 0xa083a370734080a47341a47071407120
private theorem box27031_1_gram214_checked : box27031_1_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram213_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram214_run (by decide +kernel)

private def box27031_1_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram213_right.bind (run row27031Orientation.signs 4 0x9174734173407140))).map Grid.toRows)
private def box27031_1_gram215_run0 : Option (Grid 12) := box27031_1_gram215_run0Rows.map Grid.ofRows
private theorem box27031_1_gram215_run0_eq : (box27031_1_gram213_right.bind (run row27031Orientation.signs 4 0x9174734173407140)) = box27031_1_gram215_run0 := by decide +kernel

private theorem box27031_1_gram215_run : box27031_1_gram213_right.bind (run row27031Orientation.signs 4 0x9174734173407140) = box27031_1_gram215_run0 :=
  box27031_1_gram215_run0_eq

private def box27031_1_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram215_run0 0 0 0 10 (-37264309016809) false).map Grid.toRows)
private def box27031_1_gram215_left : Option (Grid 12) := box27031_1_gram215_leftRows.map Grid.ofRows
private theorem box27031_1_gram215_left_eq : splitChild? row27031Orientation.signs box27031_1_gram215_run0 0 0 0 10 (-37264309016809) false = box27031_1_gram215_left := by decide +kernel

private def box27031_1_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram215_run0 0 0 0 10 (-37264309016809) true).map Grid.toRows)
private def box27031_1_gram215_right : Option (Grid 12) := box27031_1_gram215_rightRows.map Grid.ofRows
private theorem box27031_1_gram215_right_eq : splitChild? row27031Orientation.signs box27031_1_gram215_run0 0 0 0 10 (-37264309016809) true = box27031_1_gram215_right := by decide +kernel

private def box27031_1_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram215_left.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_1_gram216_run0 : Option (Grid 12) := box27031_1_gram216_run0Rows.map Grid.ofRows
private theorem box27031_1_gram216_run0_eq : (box27031_1_gram215_left.bind (run row27031Orientation.signs 1 0xa410)) = box27031_1_gram216_run0 := by decide +kernel

private theorem box27031_1_gram216_run : box27031_1_gram215_left.bind (run row27031Orientation.signs 1 0xa410) = box27031_1_gram216_run0 :=
  box27031_1_gram216_run0_eq

private def box27031_1_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram216_run0 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27031_1_gram216_left : Option (Grid 12) := box27031_1_gram216_leftRows.map Grid.ofRows
private theorem box27031_1_gram216_left_eq : splitChild? row27031Orientation.signs box27031_1_gram216_run0 0 0 0 7 (85872992000666) false = box27031_1_gram216_left := by decide +kernel

private def box27031_1_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram216_run0 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27031_1_gram216_right : Option (Grid 12) := box27031_1_gram216_rightRows.map Grid.ofRows
private theorem box27031_1_gram216_right_eq : splitChild? row27031Orientation.signs box27031_1_gram216_run0 0 0 0 7 (85872992000666) true = box27031_1_gram216_right := by decide +kernel

private def box27031_1_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram216_left.bind (run row27031Orientation.signs 7 0x40a88073734187a0a47071407130))).map Grid.toRows)
private def box27031_1_gram217_run0 : Option (Grid 12) := box27031_1_gram217_run0Rows.map Grid.ofRows
private theorem box27031_1_gram217_run0_eq : (box27031_1_gram216_left.bind (run row27031Orientation.signs 7 0x40a88073734187a0a47071407130)) = box27031_1_gram217_run0 := by decide +kernel

private theorem box27031_1_gram217_run : box27031_1_gram216_left.bind (run row27031Orientation.signs 7 0x40a88073734187a0a47071407130) = box27031_1_gram217_run0 :=
  box27031_1_gram217_run0_eq

def box27031_1_gram217 : Tree 12 := .close 7 0x40a88073734187a0a47071407130
private theorem box27031_1_gram217_checked : box27031_1_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram216_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram217_run (by decide +kernel)

private def box27031_1_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram216_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_1_gram218_run0 : Option (Grid 12) := box27031_1_gram218_run0Rows.map Grid.ofRows
private theorem box27031_1_gram218_run0_eq : (box27031_1_gram216_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_1_gram218_run0 := by decide +kernel

private theorem box27031_1_gram218_run : box27031_1_gram216_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_1_gram218_run0 :=
  box27031_1_gram218_run0_eq

def box27031_1_gram218 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_1_gram218_checked : box27031_1_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram216_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram218_run (by decide +kernel)

def box27031_1_gram216 : Tree 12 := .split 1 0xa410 0 7 (85872992000666) box27031_1_gram217 box27031_1_gram218
private theorem box27031_1_gram216_checked : box27031_1_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram215_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram216_run box27031_1_gram216_left_eq box27031_1_gram216_right_eq box27031_1_gram217_checked box27031_1_gram218_checked

private def box27031_1_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram215_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430))).map Grid.toRows)
private def box27031_1_gram219_run0 : Option (Grid 12) := box27031_1_gram219_run0Rows.map Grid.ofRows
private theorem box27031_1_gram219_run0_eq : (box27031_1_gram215_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430)) = box27031_1_gram219_run0 := by decide +kernel

private theorem box27031_1_gram219_run : box27031_1_gram215_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430) = box27031_1_gram219_run0 :=
  box27031_1_gram219_run0_eq

def box27031_1_gram219 : Tree 12 := .close 10 0x7420429792a121a0a140a97442a0a470a270a430
private theorem box27031_1_gram219_checked : box27031_1_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram215_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram219_run (by decide +kernel)

def box27031_1_gram215 : Tree 12 := .split 4 0x9174734173407140 0 10 (-37264309016809) box27031_1_gram216 box27031_1_gram219
private theorem box27031_1_gram215_checked : box27031_1_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram213_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram215_run box27031_1_gram215_left_eq box27031_1_gram215_right_eq box27031_1_gram216_checked box27031_1_gram219_checked

def box27031_1_gram213 : Tree 12 := .split 1 0x4297 0 7 (62142239410324) box27031_1_gram214 box27031_1_gram215
private theorem box27031_1_gram213_checked : box27031_1_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram212_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram213_run box27031_1_gram213_left_eq box27031_1_gram213_right_eq box27031_1_gram214_checked box27031_1_gram215_checked

private def box27031_1_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram212_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_1_gram220_run0 : Option (Grid 12) := box27031_1_gram220_run0Rows.map Grid.ofRows
private theorem box27031_1_gram220_run0_eq : (box27031_1_gram212_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_1_gram220_run0 := by decide +kernel

private theorem box27031_1_gram220_run : box27031_1_gram212_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_1_gram220_run0 :=
  box27031_1_gram220_run0_eq

private def box27031_1_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram220_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27031_1_gram220_left : Option (Grid 12) := box27031_1_gram220_leftRows.map Grid.ofRows
private theorem box27031_1_gram220_left_eq : splitChild? row27031Orientation.signs box27031_1_gram220_run0 0 0 0 7 (62142239410324) false = box27031_1_gram220_left := by decide +kernel

private def box27031_1_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram220_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27031_1_gram220_right : Option (Grid 12) := box27031_1_gram220_rightRows.map Grid.ofRows
private theorem box27031_1_gram220_right_eq : splitChild? row27031Orientation.signs box27031_1_gram220_run0 0 0 0 7 (62142239410324) true = box27031_1_gram220_right := by decide +kernel

private def box27031_1_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram220_left.bind (run row27031Orientation.signs 8 0xa48384a0a4708470a4308073a3707340))).map Grid.toRows)
private def box27031_1_gram221_run0 : Option (Grid 12) := box27031_1_gram221_run0Rows.map Grid.ofRows
private theorem box27031_1_gram221_run0_eq : (box27031_1_gram220_left.bind (run row27031Orientation.signs 8 0xa48384a0a4708470a4308073a3707340)) = box27031_1_gram221_run0 := by decide +kernel

private theorem box27031_1_gram221_run : box27031_1_gram220_left.bind (run row27031Orientation.signs 8 0xa48384a0a4708470a4308073a3707340) = box27031_1_gram221_run0 :=
  box27031_1_gram221_run0_eq

def box27031_1_gram221 : Tree 12 := .close 8 0xa48384a0a4708470a4308073a3707340
private theorem box27031_1_gram221_checked : box27031_1_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram220_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram221_run (by decide +kernel)

private def box27031_1_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram220_right.bind (run row27031Orientation.signs 10 0xa380a34080a48073a470a3707340a47173417140))).map Grid.toRows)
private def box27031_1_gram222_run0 : Option (Grid 12) := box27031_1_gram222_run0Rows.map Grid.ofRows
private theorem box27031_1_gram222_run0_eq : (box27031_1_gram220_right.bind (run row27031Orientation.signs 10 0xa380a34080a48073a470a3707340a47173417140)) = box27031_1_gram222_run0 := by decide +kernel

private theorem box27031_1_gram222_run : box27031_1_gram220_right.bind (run row27031Orientation.signs 10 0xa380a34080a48073a470a3707340a47173417140) = box27031_1_gram222_run0 :=
  box27031_1_gram222_run0_eq

def box27031_1_gram222 : Tree 12 := .close 10 0xa380a34080a48073a470a3707340a47173417140
private theorem box27031_1_gram222_checked : box27031_1_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram220_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram222_run (by decide +kernel)

def box27031_1_gram220 : Tree 12 := .split 2 0x73417140 0 7 (62142239410324) box27031_1_gram221 box27031_1_gram222
private theorem box27031_1_gram220_checked : box27031_1_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram212_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram220_run box27031_1_gram220_left_eq box27031_1_gram220_right_eq box27031_1_gram221_checked box27031_1_gram222_checked

def box27031_1_gram212 : Tree 12 := .split 3 0xa430a130a410 4 7 (-62142239410325) box27031_1_gram213 box27031_1_gram220
private theorem box27031_1_gram212_checked : box27031_1_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram202_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram212_run box27031_1_gram212_left_eq box27031_1_gram212_right_eq box27031_1_gram213_checked box27031_1_gram220_checked

def box27031_1_gram202 : Tree 12 := .split 0 0x0 0 10 (-61158944150462) box27031_1_gram203 box27031_1_gram212
private theorem box27031_1_gram202_checked : box27031_1_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram132_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram202_run box27031_1_gram202_left_eq box27031_1_gram202_right_eq box27031_1_gram203_checked box27031_1_gram212_checked

def box27031_1_gram132 : Tree 12 := .split 1 0x7120 4 7 (-109603744591010) box27031_1_gram133 box27031_1_gram202
theorem box27031_1_gram132_checked : box27031_1_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram131_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram132_run box27031_1_gram132_left_eq box27031_1_gram132_right_eq box27031_1_gram133_checked box27031_1_gram202_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
