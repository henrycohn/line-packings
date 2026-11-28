module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

/-! # Gram checks for row 19941 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_9_gram131_run0 : Option (Grid 12) := box19941_9_gram131_run0Rows.map Grid.ofRows
private theorem box19941_9_gram131_run0_eq : (box19941_9_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_9_gram131_run0 := by decide +kernel

private theorem box19941_9_gram131_run : box19941_9_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_9_gram131_run0 :=
  box19941_9_gram131_run0_eq

private def box19941_9_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram131_run0 0 0 4 11 (112039533656830) false).map Grid.toRows)
private def box19941_9_gram131_left : Option (Grid 12) := box19941_9_gram131_leftRows.map Grid.ofRows
private theorem box19941_9_gram131_left_eq : splitChild? row19941Orientation.signs box19941_9_gram131_run0 0 0 4 11 (112039533656830) false = box19941_9_gram131_left := by decide +kernel

private def box19941_9_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram131_run0 0 0 4 11 (112039533656830) true).map Grid.toRows)
private def box19941_9_gram131_right : Option (Grid 12) := box19941_9_gram131_rightRows.map Grid.ofRows
private theorem box19941_9_gram131_right_eq : splitChild? row19941Orientation.signs box19941_9_gram131_run0 0 0 4 11 (112039533656830) true = box19941_9_gram131_right := by decide +kernel

private theorem box19941_9_gram132_run : box19941_9_gram131_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram131_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram131_left

private def box19941_9_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram131_left 0 0 3 11 (-65241769148658) false).map Grid.toRows)
private def box19941_9_gram132_left : Option (Grid 12) := box19941_9_gram132_leftRows.map Grid.ofRows
private theorem box19941_9_gram132_left_eq : splitChild? row19941Orientation.signs box19941_9_gram131_left 0 0 3 11 (-65241769148658) false = box19941_9_gram132_left := by decide +kernel

private def box19941_9_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram131_left 0 0 3 11 (-65241769148658) true).map Grid.toRows)
private def box19941_9_gram132_right : Option (Grid 12) := box19941_9_gram132_rightRows.map Grid.ofRows
private theorem box19941_9_gram132_right_eq : splitChild? row19941Orientation.signs box19941_9_gram131_left 0 0 3 11 (-65241769148658) true = box19941_9_gram132_right := by decide +kernel

private theorem box19941_9_gram133_run : box19941_9_gram132_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram132_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram132_left

private def box19941_9_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram132_left 0 0 1 11 (65241769148657) false).map Grid.toRows)
private def box19941_9_gram133_left : Option (Grid 12) := box19941_9_gram133_leftRows.map Grid.ofRows
private theorem box19941_9_gram133_left_eq : splitChild? row19941Orientation.signs box19941_9_gram132_left 0 0 1 11 (65241769148657) false = box19941_9_gram133_left := by decide +kernel

private def box19941_9_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram132_left 0 0 1 11 (65241769148657) true).map Grid.toRows)
private def box19941_9_gram133_right : Option (Grid 12) := box19941_9_gram133_rightRows.map Grid.ofRows
private theorem box19941_9_gram133_right_eq : splitChild? row19941Orientation.signs box19941_9_gram132_left 0 0 1 11 (65241769148657) true = box19941_9_gram133_right := by decide +kernel

private theorem box19941_9_gram134_run : box19941_9_gram133_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram133_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram133_left

private def box19941_9_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram133_left 0 0 4 11 (65241769148657) false).map Grid.toRows)
private def box19941_9_gram134_left : Option (Grid 12) := box19941_9_gram134_leftRows.map Grid.ofRows
private theorem box19941_9_gram134_left_eq : splitChild? row19941Orientation.signs box19941_9_gram133_left 0 0 4 11 (65241769148657) false = box19941_9_gram134_left := by decide +kernel

private def box19941_9_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram133_left 0 0 4 11 (65241769148657) true).map Grid.toRows)
private def box19941_9_gram134_right : Option (Grid 12) := box19941_9_gram134_rightRows.map Grid.ofRows
private theorem box19941_9_gram134_right_eq : splitChild? row19941Orientation.signs box19941_9_gram133_left 0 0 4 11 (65241769148657) true = box19941_9_gram134_right := by decide +kernel

private theorem box19941_9_gram135_run : box19941_9_gram134_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram134_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram134_left

private def box19941_9_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram134_left 0 0 1 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram135_left : Option (Grid 12) := box19941_9_gram135_leftRows.map Grid.ofRows
private theorem box19941_9_gram135_left_eq : splitChild? row19941Orientation.signs box19941_9_gram134_left 0 0 1 11 (41842886894570) false = box19941_9_gram135_left := by decide +kernel

private def box19941_9_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram134_left 0 0 1 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram135_right : Option (Grid 12) := box19941_9_gram135_rightRows.map Grid.ofRows
private theorem box19941_9_gram135_right_eq : splitChild? row19941Orientation.signs box19941_9_gram134_left 0 0 1 11 (41842886894570) true = box19941_9_gram135_right := by decide +kernel

private def box19941_9_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram135_left.bind (run row19941Orientation.signs 4 0x5021213032b5b231))).map Grid.toRows)
private def box19941_9_gram136_run0 : Option (Grid 12) := box19941_9_gram136_run0Rows.map Grid.ofRows
private theorem box19941_9_gram136_run0_eq : (box19941_9_gram135_left.bind (run row19941Orientation.signs 4 0x5021213032b5b231)) = box19941_9_gram136_run0 := by decide +kernel

private theorem box19941_9_gram136_run : box19941_9_gram135_left.bind (run row19941Orientation.signs 4 0x5021213032b5b231) = box19941_9_gram136_run0 :=
  box19941_9_gram136_run0_eq

def box19941_9_gram136 : Tree 12 := .close 4 0x5021213032b5b231
private theorem box19941_9_gram136_checked : box19941_9_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram135_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram136_run (by decide +kernel)

private def box19941_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram135_right.bind (run row19941Orientation.signs 8 0x321032b5215353b1b34143b554b1b231))).map Grid.toRows)
private def box19941_9_gram137_run0 : Option (Grid 12) := box19941_9_gram137_run0Rows.map Grid.ofRows
private theorem box19941_9_gram137_run0_eq : (box19941_9_gram135_right.bind (run row19941Orientation.signs 8 0x321032b5215353b1b34143b554b1b231)) = box19941_9_gram137_run0 := by decide +kernel

private theorem box19941_9_gram137_run : box19941_9_gram135_right.bind (run row19941Orientation.signs 8 0x321032b5215353b1b34143b554b1b231) = box19941_9_gram137_run0 :=
  box19941_9_gram137_run0_eq

def box19941_9_gram137 : Tree 12 := .close 8 0x321032b5215353b1b34143b554b1b231
private theorem box19941_9_gram137_checked : box19941_9_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram135_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram137_run (by decide +kernel)

def box19941_9_gram135 : Tree 12 := .split 0 0x0 1 11 (41842886894570) box19941_9_gram136 box19941_9_gram137
private theorem box19941_9_gram135_checked : box19941_9_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram134_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram135_run box19941_9_gram135_left_eq box19941_9_gram135_right_eq box19941_9_gram136_checked box19941_9_gram137_checked

private theorem box19941_9_gram138_run : box19941_9_gram134_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram134_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram134_right

private def box19941_9_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram134_right 0 0 1 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram138_left : Option (Grid 12) := box19941_9_gram138_leftRows.map Grid.ofRows
private theorem box19941_9_gram138_left_eq : splitChild? row19941Orientation.signs box19941_9_gram134_right 0 0 1 11 (41842886894570) false = box19941_9_gram138_left := by decide +kernel

private def box19941_9_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram134_right 0 0 1 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram138_right : Option (Grid 12) := box19941_9_gram138_rightRows.map Grid.ofRows
private theorem box19941_9_gram138_right_eq : splitChild? row19941Orientation.signs box19941_9_gram134_right 0 0 1 11 (41842886894570) true = box19941_9_gram138_right := by decide +kernel

private def box19941_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram138_left.bind (run row19941Orientation.signs 4 0x5021213032b5b231))).map Grid.toRows)
private def box19941_9_gram139_run0 : Option (Grid 12) := box19941_9_gram139_run0Rows.map Grid.ofRows
private theorem box19941_9_gram139_run0_eq : (box19941_9_gram138_left.bind (run row19941Orientation.signs 4 0x5021213032b5b231)) = box19941_9_gram139_run0 := by decide +kernel

private theorem box19941_9_gram139_run : box19941_9_gram138_left.bind (run row19941Orientation.signs 4 0x5021213032b5b231) = box19941_9_gram139_run0 :=
  box19941_9_gram139_run0_eq

def box19941_9_gram139 : Tree 12 := .close 4 0x5021213032b5b231
private theorem box19941_9_gram139_checked : box19941_9_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram138_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram139_run (by decide +kernel)

private def box19941_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram138_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_9_gram140_run0 : Option (Grid 12) := box19941_9_gram140_run0Rows.map Grid.ofRows
private theorem box19941_9_gram140_run0_eq : (box19941_9_gram138_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_9_gram140_run0 := by decide +kernel

private theorem box19941_9_gram140_run : box19941_9_gram138_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_9_gram140_run0 :=
  box19941_9_gram140_run0_eq

private def box19941_9_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram140_run0 0 0 3 11 (-88640651402745) false).map Grid.toRows)
private def box19941_9_gram140_left : Option (Grid 12) := box19941_9_gram140_leftRows.map Grid.ofRows
private theorem box19941_9_gram140_left_eq : splitChild? row19941Orientation.signs box19941_9_gram140_run0 0 0 3 11 (-88640651402745) false = box19941_9_gram140_left := by decide +kernel

private def box19941_9_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram140_run0 0 0 3 11 (-88640651402745) true).map Grid.toRows)
private def box19941_9_gram140_right : Option (Grid 12) := box19941_9_gram140_rightRows.map Grid.ofRows
private theorem box19941_9_gram140_right_eq : splitChild? row19941Orientation.signs box19941_9_gram140_run0 0 0 3 11 (-88640651402745) true = box19941_9_gram140_right := by decide +kernel

private def box19941_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram140_left.bind (run row19941Orientation.signs 6 0x52b3b253b251b231215353b1))).map Grid.toRows)
private def box19941_9_gram141_run0 : Option (Grid 12) := box19941_9_gram141_run0Rows.map Grid.ofRows
private theorem box19941_9_gram141_run0_eq : (box19941_9_gram140_left.bind (run row19941Orientation.signs 6 0x52b3b253b251b231215353b1)) = box19941_9_gram141_run0 := by decide +kernel

private theorem box19941_9_gram141_run : box19941_9_gram140_left.bind (run row19941Orientation.signs 6 0x52b3b253b251b231215353b1) = box19941_9_gram141_run0 :=
  box19941_9_gram141_run0_eq

def box19941_9_gram141 : Tree 12 := .close 6 0x52b3b253b251b231215353b1
private theorem box19941_9_gram141_checked : box19941_9_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram140_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram141_run (by decide +kernel)

private def box19941_9_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram140_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram142_run0 : Option (Grid 12) := box19941_9_gram142_run0Rows.map Grid.ofRows
private theorem box19941_9_gram142_run0_eq : (box19941_9_gram140_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram142_run0 := by decide +kernel

private theorem box19941_9_gram142_run : box19941_9_gram140_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram142_run0 :=
  box19941_9_gram142_run0_eq

def box19941_9_gram142 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram142_checked : box19941_9_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram140_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram142_run (by decide +kernel)

def box19941_9_gram140 : Tree 12 := .split 1 0xb051 3 11 (-88640651402745) box19941_9_gram141 box19941_9_gram142
private theorem box19941_9_gram140_checked : box19941_9_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram138_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram140_run box19941_9_gram140_left_eq box19941_9_gram140_right_eq box19941_9_gram141_checked box19941_9_gram142_checked

def box19941_9_gram138 : Tree 12 := .split 0 0x0 1 11 (41842886894570) box19941_9_gram139 box19941_9_gram140
private theorem box19941_9_gram138_checked : box19941_9_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram134_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram138_run box19941_9_gram138_left_eq box19941_9_gram138_right_eq box19941_9_gram139_checked box19941_9_gram140_checked

def box19941_9_gram134 : Tree 12 := .split 0 0x0 4 11 (65241769148657) box19941_9_gram135 box19941_9_gram138
private theorem box19941_9_gram134_checked : box19941_9_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram133_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram134_run box19941_9_gram134_left_eq box19941_9_gram134_right_eq box19941_9_gram135_checked box19941_9_gram138_checked

private theorem box19941_9_gram143_run : box19941_9_gram133_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram133_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram133_right

private def box19941_9_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram133_right 0 0 4 11 (65241769148657) false).map Grid.toRows)
private def box19941_9_gram143_left : Option (Grid 12) := box19941_9_gram143_leftRows.map Grid.ofRows
private theorem box19941_9_gram143_left_eq : splitChild? row19941Orientation.signs box19941_9_gram133_right 0 0 4 11 (65241769148657) false = box19941_9_gram143_left := by decide +kernel

private def box19941_9_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram133_right 0 0 4 11 (65241769148657) true).map Grid.toRows)
private def box19941_9_gram143_right : Option (Grid 12) := box19941_9_gram143_rightRows.map Grid.ofRows
private theorem box19941_9_gram143_right_eq : splitChild? row19941Orientation.signs box19941_9_gram133_right 0 0 4 11 (65241769148657) true = box19941_9_gram143_right := by decide +kernel

private theorem box19941_9_gram144_run : box19941_9_gram143_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram143_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram143_left

private def box19941_9_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram143_left 0 0 1 11 (88640651402743) false).map Grid.toRows)
private def box19941_9_gram144_left : Option (Grid 12) := box19941_9_gram144_leftRows.map Grid.ofRows
private theorem box19941_9_gram144_left_eq : splitChild? row19941Orientation.signs box19941_9_gram143_left 0 0 1 11 (88640651402743) false = box19941_9_gram144_left := by decide +kernel

private def box19941_9_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram143_left 0 0 1 11 (88640651402743) true).map Grid.toRows)
private def box19941_9_gram144_right : Option (Grid 12) := box19941_9_gram144_rightRows.map Grid.ofRows
private theorem box19941_9_gram144_right_eq : splitChild? row19941Orientation.signs box19941_9_gram143_left 0 0 1 11 (88640651402743) true = box19941_9_gram144_right := by decide +kernel

private def box19941_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram144_left.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_9_gram145_run0 : Option (Grid 12) := box19941_9_gram145_run0Rows.map Grid.ofRows
private theorem box19941_9_gram145_run0_eq : (box19941_9_gram144_left.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_9_gram145_run0 := by decide +kernel

private theorem box19941_9_gram145_run : box19941_9_gram144_left.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_9_gram145_run0 :=
  box19941_9_gram145_run0_eq

private def box19941_9_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram145_run0 0 0 4 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram145_left : Option (Grid 12) := box19941_9_gram145_leftRows.map Grid.ofRows
private theorem box19941_9_gram145_left_eq : splitChild? row19941Orientation.signs box19941_9_gram145_run0 0 0 4 11 (41842886894570) false = box19941_9_gram145_left := by decide +kernel

private def box19941_9_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram145_run0 0 0 4 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram145_right : Option (Grid 12) := box19941_9_gram145_rightRows.map Grid.ofRows
private theorem box19941_9_gram145_right_eq : splitChild? row19941Orientation.signs box19941_9_gram145_run0 0 0 4 11 (41842886894570) true = box19941_9_gram145_right := by decide +kernel

private def box19941_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram145_left.bind (run row19941Orientation.signs 11 0xb07370b4b75474307541b341403143ba43b554b1b041))).map Grid.toRows)
private def box19941_9_gram146_run0 : Option (Grid 12) := box19941_9_gram146_run0Rows.map Grid.ofRows
private theorem box19941_9_gram146_run0_eq : (box19941_9_gram145_left.bind (run row19941Orientation.signs 11 0xb07370b4b75474307541b341403143ba43b554b1b041)) = box19941_9_gram146_run0 := by decide +kernel

private theorem box19941_9_gram146_run : box19941_9_gram145_left.bind (run row19941Orientation.signs 11 0xb07370b4b75474307541b341403143ba43b554b1b041) = box19941_9_gram146_run0 :=
  box19941_9_gram146_run0_eq

private def box19941_9_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram146_run0 0 0 3 11 (-99431515537024) false).map Grid.toRows)
private def box19941_9_gram146_left : Option (Grid 12) := box19941_9_gram146_leftRows.map Grid.ofRows
private theorem box19941_9_gram146_left_eq : splitChild? row19941Orientation.signs box19941_9_gram146_run0 0 0 3 11 (-99431515537024) false = box19941_9_gram146_left := by decide +kernel

private def box19941_9_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram146_run0 0 0 3 11 (-99431515537024) true).map Grid.toRows)
private def box19941_9_gram146_right : Option (Grid 12) := box19941_9_gram146_rightRows.map Grid.ofRows
private theorem box19941_9_gram146_right_eq : splitChild? row19941Orientation.signs box19941_9_gram146_run0 0 0 3 11 (-99431515537024) true = box19941_9_gram146_right := by decide +kernel

private def box19941_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram146_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_9_gram147_run0 : Option (Grid 12) := box19941_9_gram147_run0Rows.map Grid.ofRows
private theorem box19941_9_gram147_run0_eq : (box19941_9_gram146_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_9_gram147_run0 := by decide +kernel

private theorem box19941_9_gram147_run : box19941_9_gram146_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_9_gram147_run0 :=
  box19941_9_gram147_run0_eq

private def box19941_9_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram147_run0 0 0 1 11 (76941210275700) false).map Grid.toRows)
private def box19941_9_gram147_left : Option (Grid 12) := box19941_9_gram147_leftRows.map Grid.ofRows
private theorem box19941_9_gram147_left_eq : splitChild? row19941Orientation.signs box19941_9_gram147_run0 0 0 1 11 (76941210275700) false = box19941_9_gram147_left := by decide +kernel

private def box19941_9_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram147_run0 0 0 1 11 (76941210275700) true).map Grid.toRows)
private def box19941_9_gram147_right : Option (Grid 12) := box19941_9_gram147_rightRows.map Grid.ofRows
private theorem box19941_9_gram147_right_eq : splitChild? row19941Orientation.signs box19941_9_gram147_run0 0 0 1 11 (76941210275700) true = box19941_9_gram147_right := by decide +kernel

private def box19941_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram147_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram148_run0 : Option (Grid 12) := box19941_9_gram148_run0Rows.map Grid.ofRows
private theorem box19941_9_gram148_run0_eq : (box19941_9_gram147_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram148_run0 := by decide +kernel

private theorem box19941_9_gram148_run : box19941_9_gram147_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram148_run0 :=
  box19941_9_gram148_run0_eq

def box19941_9_gram148 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram148_checked : box19941_9_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram147_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram148_run (by decide +kernel)

private def box19941_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram147_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051))).map Grid.toRows)
private def box19941_9_gram149_run0 : Option (Grid 12) := box19941_9_gram149_run0Rows.map Grid.ofRows
private theorem box19941_9_gram149_run0_eq : (box19941_9_gram147_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051)) = box19941_9_gram149_run0 := by decide +kernel

private theorem box19941_9_gram149_run : box19941_9_gram147_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051) = box19941_9_gram149_run0 :=
  box19941_9_gram149_run0_eq

def box19941_9_gram149 : Tree 12 := .close 4 0x10b3b04343b1b051
private theorem box19941_9_gram149_checked : box19941_9_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram147_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram149_run (by decide +kernel)

def box19941_9_gram147 : Tree 12 := .split 1 0x43ba 1 11 (76941210275700) box19941_9_gram148 box19941_9_gram149
private theorem box19941_9_gram147_checked : box19941_9_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram146_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram147_run box19941_9_gram147_left_eq box19941_9_gram147_right_eq box19941_9_gram148_checked box19941_9_gram149_checked

private def box19941_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram146_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram150_run0 : Option (Grid 12) := box19941_9_gram150_run0Rows.map Grid.ofRows
private theorem box19941_9_gram150_run0_eq : (box19941_9_gram146_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram150_run0 := by decide +kernel

private theorem box19941_9_gram150_run : box19941_9_gram146_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram150_run0 :=
  box19941_9_gram150_run0_eq

def box19941_9_gram150 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram150_checked : box19941_9_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram146_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram150_run (by decide +kernel)

def box19941_9_gram146 : Tree 12 := .split 11 0xb07370b4b75474307541b341403143ba43b554b1b041 3 11 (-99431515537024) box19941_9_gram147 box19941_9_gram150
private theorem box19941_9_gram146_checked : box19941_9_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram145_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram146_run box19941_9_gram146_left_eq box19941_9_gram146_right_eq box19941_9_gram147_checked box19941_9_gram150_checked

private def box19941_9_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram145_right.bind (run row19941Orientation.signs 13 0x75bab75475bab75475bab731b341a341743043b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_9_gram151_run0 : Option (Grid 12) := box19941_9_gram151_run0Rows.map Grid.ofRows
private theorem box19941_9_gram151_run0_eq : (box19941_9_gram145_right.bind (run row19941Orientation.signs 13 0x75bab75475bab75475bab731b341a341743043b5a5b4a1b454b1)) = box19941_9_gram151_run0 := by decide +kernel

private theorem box19941_9_gram151_run : box19941_9_gram145_right.bind (run row19941Orientation.signs 13 0x75bab75475bab75475bab731b341a341743043b5a5b4a1b454b1) = box19941_9_gram151_run0 :=
  box19941_9_gram151_run0_eq

private def box19941_9_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram151_run0 0 0 3 11 (-99873303164306) false).map Grid.toRows)
private def box19941_9_gram151_left : Option (Grid 12) := box19941_9_gram151_leftRows.map Grid.ofRows
private theorem box19941_9_gram151_left_eq : splitChild? row19941Orientation.signs box19941_9_gram151_run0 0 0 3 11 (-99873303164306) false = box19941_9_gram151_left := by decide +kernel

private def box19941_9_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram151_run0 0 0 3 11 (-99873303164306) true).map Grid.toRows)
private def box19941_9_gram151_right : Option (Grid 12) := box19941_9_gram151_rightRows.map Grid.ofRows
private theorem box19941_9_gram151_right_eq : splitChild? row19941Orientation.signs box19941_9_gram151_run0 0 0 3 11 (-99873303164306) true = box19941_9_gram151_right := by decide +kernel

private def box19941_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram151_left.bind (run row19941Orientation.signs 32 0x40b5b064b65454b36052653243b1b67164b061b0b73063204310b6a7a6536052653250b140b1b671b031b7306320612071baa37570b3b073605250b17051b73075bab754b073705175ba74a5a5b3b731))).map Grid.toRows)
private def box19941_9_gram152_run0 : Option (Grid 12) := box19941_9_gram152_run0Rows.map Grid.ofRows
private theorem box19941_9_gram152_run0_eq : (box19941_9_gram151_left.bind (run row19941Orientation.signs 32 0x40b5b064b65454b36052653243b1b67164b061b0b73063204310b6a7a6536052653250b140b1b671b031b7306320612071baa37570b3b073605250b17051b73075bab754b073705175ba74a5a5b3b731)) = box19941_9_gram152_run0 := by decide +kernel

private def box19941_9_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram152_run0.bind (run row19941Orientation.signs 8 0x40b5b064b65454b36052653243b1b671))).map Grid.toRows)
private def box19941_9_gram152_run32 : Option (Grid 12) := box19941_9_gram152_run32Rows.map Grid.ofRows
private theorem box19941_9_gram152_run32_eq : (box19941_9_gram152_run0.bind (run row19941Orientation.signs 8 0x40b5b064b65454b36052653243b1b671)) = box19941_9_gram152_run32 := by decide +kernel

private theorem box19941_9_gram152_run : box19941_9_gram151_left.bind (run row19941Orientation.signs 40 0x40b5b064b65454b36052653243b1b67164b061b0b73063204310b6a7a6536052653250b140b1b671b031b7306320612071baa37570b3b073605250b17051b73075bab754b073705175ba74a5a5b3b731) = box19941_9_gram152_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x40b5b064b65454b36052653243b1b67164b061b0b73063204310b6a7a6536052653250b140b1b671b031b7306320612071baa37570b3b073605250b17051b73075bab754b073705175ba74a5a5b3b731 box19941_9_gram152_run0_eq (box19941_9_gram152_run32_eq)

def box19941_9_gram152 : Tree 12 := .close 40 0x40b5b064b65454b36052653243b1b67164b061b0b73063204310b6a7a6536052653250b140b1b671b031b7306320612071baa37570b3b073605250b17051b73075bab754b073705175ba74a5a5b3b731
private theorem box19941_9_gram152_checked : box19941_9_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram151_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram152_run (by decide +kernel)

private def box19941_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram151_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_9_gram153_run0 : Option (Grid 12) := box19941_9_gram153_run0Rows.map Grid.ofRows
private theorem box19941_9_gram153_run0_eq : (box19941_9_gram151_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_9_gram153_run0 := by decide +kernel

private theorem box19941_9_gram153_run : box19941_9_gram151_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_9_gram153_run0 :=
  box19941_9_gram153_run0_eq

def box19941_9_gram153 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_9_gram153_checked : box19941_9_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram151_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram153_run (by decide +kernel)

def box19941_9_gram151 : Tree 12 := .split 13 0x75bab75475bab75475bab731b341a341743043b5a5b4a1b454b1 3 11 (-99873303164306) box19941_9_gram152 box19941_9_gram153
private theorem box19941_9_gram151_checked : box19941_9_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram145_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram151_run box19941_9_gram151_left_eq box19941_9_gram151_right_eq box19941_9_gram152_checked box19941_9_gram153_checked

def box19941_9_gram145 : Tree 12 := .split 2 0xb251b051 4 11 (41842886894570) box19941_9_gram146 box19941_9_gram151
private theorem box19941_9_gram145_checked : box19941_9_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram145_run box19941_9_gram145_left_eq box19941_9_gram145_right_eq box19941_9_gram146_checked box19941_9_gram151_checked

private def box19941_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram144_right.bind (run row19941Orientation.signs 8 0x4351a2b5a5b4a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_9_gram154_run0 : Option (Grid 12) := box19941_9_gram154_run0Rows.map Grid.ofRows
private theorem box19941_9_gram154_run0_eq : (box19941_9_gram144_right.bind (run row19941Orientation.signs 8 0x4351a2b5a5b4a1b4b25354b1b251b051)) = box19941_9_gram154_run0 := by decide +kernel

private theorem box19941_9_gram154_run : box19941_9_gram144_right.bind (run row19941Orientation.signs 8 0x4351a2b5a5b4a1b4b25354b1b251b051) = box19941_9_gram154_run0 :=
  box19941_9_gram154_run0_eq

private def box19941_9_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram154_run0 0 0 3 11 (-88640651402745) false).map Grid.toRows)
private def box19941_9_gram154_left : Option (Grid 12) := box19941_9_gram154_leftRows.map Grid.ofRows
private theorem box19941_9_gram154_left_eq : splitChild? row19941Orientation.signs box19941_9_gram154_run0 0 0 3 11 (-88640651402745) false = box19941_9_gram154_left := by decide +kernel

private def box19941_9_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram154_run0 0 0 3 11 (-88640651402745) true).map Grid.toRows)
private def box19941_9_gram154_right : Option (Grid 12) := box19941_9_gram154_rightRows.map Grid.ofRows
private theorem box19941_9_gram154_right_eq : splitChild? row19941Orientation.signs box19941_9_gram154_run0 0 0 3 11 (-88640651402745) true = box19941_9_gram154_right := by decide +kernel

private def box19941_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram154_left.bind (run row19941Orientation.signs 3 0x72b3b253b731))).map Grid.toRows)
private def box19941_9_gram155_run0 : Option (Grid 12) := box19941_9_gram155_run0Rows.map Grid.ofRows
private theorem box19941_9_gram155_run0_eq : (box19941_9_gram154_left.bind (run row19941Orientation.signs 3 0x72b3b253b731)) = box19941_9_gram155_run0 := by decide +kernel

private theorem box19941_9_gram155_run : box19941_9_gram154_left.bind (run row19941Orientation.signs 3 0x72b3b253b731) = box19941_9_gram155_run0 :=
  box19941_9_gram155_run0_eq

private def box19941_9_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram155_run0 0 0 4 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram155_left : Option (Grid 12) := box19941_9_gram155_leftRows.map Grid.ofRows
private theorem box19941_9_gram155_left_eq : splitChild? row19941Orientation.signs box19941_9_gram155_run0 0 0 4 11 (41842886894570) false = box19941_9_gram155_left := by decide +kernel

private def box19941_9_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram155_run0 0 0 4 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram155_right : Option (Grid 12) := box19941_9_gram155_rightRows.map Grid.ofRows
private theorem box19941_9_gram155_right_eq : splitChild? row19941Orientation.signs box19941_9_gram155_run0 0 0 4 11 (41842886894570) true = box19941_9_gram155_right := by decide +kernel

private def box19941_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram155_left.bind (run row19941Orientation.signs 32 0xa36263b0b6a7a675637560b4b754b6a3a2636052a6326532b6a7a27674a5637550b4a653a25372536532a341b041632075bab754a5b3745360524351a3415041403175ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_9_gram156_run0 : Option (Grid 12) := box19941_9_gram156_run0Rows.map Grid.ofRows
private theorem box19941_9_gram156_run0_eq : (box19941_9_gram155_left.bind (run row19941Orientation.signs 32 0xa36263b0b6a7a675637560b4b754b6a3a2636052a6326532b6a7a27674a5637550b4a653a25372536532a341b041632075bab754a5b3745360524351a3415041403175ba43baa5b4a1b454b1)) = box19941_9_gram156_run0 := by decide +kernel

private def box19941_9_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram156_run0.bind (run row19941Orientation.signs 6 0xa36263b0b6a7a675637560b4))).map Grid.toRows)
private def box19941_9_gram156_run32 : Option (Grid 12) := box19941_9_gram156_run32Rows.map Grid.ofRows
private theorem box19941_9_gram156_run32_eq : (box19941_9_gram156_run0.bind (run row19941Orientation.signs 6 0xa36263b0b6a7a675637560b4)) = box19941_9_gram156_run32 := by decide +kernel

private theorem box19941_9_gram156_run : box19941_9_gram155_left.bind (run row19941Orientation.signs 38 0xa36263b0b6a7a675637560b4b754b6a3a2636052a6326532b6a7a27674a5637550b4a653a25372536532a341b041632075bab754a5b3745360524351a3415041403175ba43baa5b4a1b454b1) = box19941_9_gram156_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xa36263b0b6a7a675637560b4b754b6a3a2636052a6326532b6a7a27674a5637550b4a653a25372536532a341b041632075bab754a5b3745360524351a3415041403175ba43baa5b4a1b454b1 box19941_9_gram156_run0_eq (box19941_9_gram156_run32_eq)

def box19941_9_gram156 : Tree 12 := .close 38 0xa36263b0b6a7a675637560b4b754b6a3a2636052a6326532b6a7a27674a5637550b4a653a25372536532a341b041632075bab754a5b3745360524351a3415041403175ba43baa5b4a1b454b1
private theorem box19941_9_gram156_checked : box19941_9_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram155_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram156_run (by decide +kernel)

private def box19941_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram155_right.bind (run row19941Orientation.signs 30 0x74bab073a6536532b730632070b4605274ba50b4b073b73070b474bab754b073705175ba74a575b4a5b3a2b3a051a34175ba74baa2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_9_gram157_run0 : Option (Grid 12) := box19941_9_gram157_run0Rows.map Grid.ofRows
private theorem box19941_9_gram157_run0_eq : (box19941_9_gram155_right.bind (run row19941Orientation.signs 30 0x74bab073a6536532b730632070b4605274ba50b4b073b73070b474bab754b073705175ba74a575b4a5b3a2b3a051a34175ba74baa2b5a5b4a1b454b1)) = box19941_9_gram157_run0 := by decide +kernel

private theorem box19941_9_gram157_run : box19941_9_gram155_right.bind (run row19941Orientation.signs 30 0x74bab073a6536532b730632070b4605274ba50b4b073b73070b474bab754b073705175ba74a575b4a5b3a2b3a051a34175ba74baa2b5a5b4a1b454b1) = box19941_9_gram157_run0 :=
  box19941_9_gram157_run0_eq

private def box19941_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram157_run0 0 0 1 11 (100340092529786) false).map Grid.toRows)
private def box19941_9_gram157_left : Option (Grid 12) := box19941_9_gram157_leftRows.map Grid.ofRows
private theorem box19941_9_gram157_left_eq : splitChild? row19941Orientation.signs box19941_9_gram157_run0 0 0 1 11 (100340092529786) false = box19941_9_gram157_left := by decide +kernel

private def box19941_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram157_run0 0 0 1 11 (100340092529786) true).map Grid.toRows)
private def box19941_9_gram157_right : Option (Grid 12) := box19941_9_gram157_rightRows.map Grid.ofRows
private theorem box19941_9_gram157_right_eq : splitChild? row19941Orientation.signs box19941_9_gram157_run0 0 0 1 11 (100340092529786) true = box19941_9_gram157_right := by decide +kernel

private def box19941_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram157_left.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b0b630b6a7a6756375a2b360b3b2536052a6326532603275b1b671b73063206120321071bab6a7a27621b575b4a1b4b754a0b370b3605254b150b1b051))).map Grid.toRows)
private def box19941_9_gram158_run0 : Option (Grid 12) := box19941_9_gram158_run0Rows.map Grid.ofRows
private theorem box19941_9_gram158_run0_eq : (box19941_9_gram157_left.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b0b630b6a7a6756375a2b360b3b2536052a6326532603275b1b671b73063206120321071bab6a7a27621b575b4a1b4b754a0b370b3605254b150b1b051)) = box19941_9_gram158_run0 := by decide +kernel

private def box19941_9_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram158_run0.bind (run row19941Orientation.signs 2 0xb0a3a073))).map Grid.toRows)
private def box19941_9_gram158_run32 : Option (Grid 12) := box19941_9_gram158_run32Rows.map Grid.ofRows
private theorem box19941_9_gram158_run32_eq : (box19941_9_gram158_run0.bind (run row19941Orientation.signs 2 0xb0a3a073)) = box19941_9_gram158_run32 := by decide +kernel

private theorem box19941_9_gram158_run : box19941_9_gram157_left.bind (run row19941Orientation.signs 34 0xb0a3a073a36263b0b630b6a7a6756375a2b360b3b2536052a6326532603275b1b671b73063206120321071bab6a7a27621b575b4a1b4b754a0b370b3605254b150b1b051) = box19941_9_gram158_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xb0a3a073a36263b0b630b6a7a6756375a2b360b3b2536052a6326532603275b1b671b73063206120321071bab6a7a27621b575b4a1b4b754a0b370b3605254b150b1b051 box19941_9_gram158_run0_eq (box19941_9_gram158_run32_eq)

def box19941_9_gram158 : Tree 12 := .close 34 0xb0a3a073a36263b0b630b6a7a6756375a2b360b3b2536052a6326532603275b1b671b73063206120321071bab6a7a27621b575b4a1b4b754a0b370b3605254b150b1b051
private theorem box19941_9_gram158_checked : box19941_9_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram157_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram158_run (by decide +kernel)

private def box19941_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram157_right.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b0b630b6a7a675637575b4b75460b3a253a6326532a34174bab6a7637575b460b4a6326532b6714351a341b7306320612074bab6a7a276a1b4b754a0b370b3605254b150b1b051))).map Grid.toRows)
private def box19941_9_gram159_run0 : Option (Grid 12) := box19941_9_gram159_run0Rows.map Grid.ofRows
private theorem box19941_9_gram159_run0_eq : (box19941_9_gram157_right.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b0b630b6a7a675637575b4b75460b3a253a6326532a34174bab6a7637575b460b4a6326532b6714351a341b7306320612074bab6a7a276a1b4b754a0b370b3605254b150b1b051)) = box19941_9_gram159_run0 := by decide +kernel

private def box19941_9_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram159_run0.bind (run row19941Orientation.signs 7 0xb0a3a073a36263b0b630b6a7a675))).map Grid.toRows)
private def box19941_9_gram159_run32 : Option (Grid 12) := box19941_9_gram159_run32Rows.map Grid.ofRows
private theorem box19941_9_gram159_run32_eq : (box19941_9_gram159_run0.bind (run row19941Orientation.signs 7 0xb0a3a073a36263b0b630b6a7a675)) = box19941_9_gram159_run32 := by decide +kernel

private theorem box19941_9_gram159_run : box19941_9_gram157_right.bind (run row19941Orientation.signs 39 0xb0a3a073a36263b0b630b6a7a675637575b4b75460b3a253a6326532a34174bab6a7637575b460b4a6326532b6714351a341b7306320612074bab6a7a276a1b4b754a0b370b3605254b150b1b051) = box19941_9_gram159_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0xb0a3a073a36263b0b630b6a7a675637575b4b75460b3a253a6326532a34174bab6a7637575b460b4a6326532b6714351a341b7306320612074bab6a7a276a1b4b754a0b370b3605254b150b1b051 box19941_9_gram159_run0_eq (box19941_9_gram159_run32_eq)

def box19941_9_gram159 : Tree 12 := .close 39 0xb0a3a073a36263b0b630b6a7a675637575b4b75460b3a253a6326532a34174bab6a7637575b460b4a6326532b6714351a341b7306320612074bab6a7a276a1b4b754a0b370b3605254b150b1b051
private theorem box19941_9_gram159_checked : box19941_9_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram157_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram159_run (by decide +kernel)

def box19941_9_gram157 : Tree 12 := .split 30 0x74bab073a6536532b730632070b4605274ba50b4b073b73070b474bab754b073705175ba74a575b4a5b3a2b3a051a34175ba74baa2b5a5b4a1b454b1 1 11 (100340092529786) box19941_9_gram158 box19941_9_gram159
private theorem box19941_9_gram157_checked : box19941_9_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram155_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram157_run box19941_9_gram157_left_eq box19941_9_gram157_right_eq box19941_9_gram158_checked box19941_9_gram159_checked

def box19941_9_gram155 : Tree 12 := .split 3 0x72b3b253b731 4 11 (41842886894570) box19941_9_gram156 box19941_9_gram157
private theorem box19941_9_gram155_checked : box19941_9_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram154_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram155_run box19941_9_gram155_left_eq box19941_9_gram155_right_eq box19941_9_gram156_checked box19941_9_gram157_checked

private def box19941_9_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram154_right.bind (run row19941Orientation.signs 17 0x327663a5a5b372b3a653b2535362a5326532a3416320321043b521b5a2b3b253a341))).map Grid.toRows)
private def box19941_9_gram160_run0 : Option (Grid 12) := box19941_9_gram160_run0Rows.map Grid.ofRows
private theorem box19941_9_gram160_run0_eq : (box19941_9_gram154_right.bind (run row19941Orientation.signs 17 0x327663a5a5b372b3a653b2535362a5326532a3416320321043b521b5a2b3b253a341)) = box19941_9_gram160_run0 := by decide +kernel

private theorem box19941_9_gram160_run : box19941_9_gram154_right.bind (run row19941Orientation.signs 17 0x327663a5a5b372b3a653b2535362a5326532a3416320321043b521b5a2b3b253a341) = box19941_9_gram160_run0 :=
  box19941_9_gram160_run0_eq

def box19941_9_gram160 : Tree 12 := .close 17 0x327663a5a5b372b3a653b2535362a5326532a3416320321043b521b5a2b3b253a341
private theorem box19941_9_gram160_checked : box19941_9_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram154_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram160_run (by decide +kernel)

def box19941_9_gram154 : Tree 12 := .split 8 0x4351a2b5a5b4a1b4b25354b1b251b051 3 11 (-88640651402745) box19941_9_gram155 box19941_9_gram160
private theorem box19941_9_gram154_checked : box19941_9_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram144_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram154_run box19941_9_gram154_left_eq box19941_9_gram154_right_eq box19941_9_gram155_checked box19941_9_gram160_checked

def box19941_9_gram144 : Tree 12 := .split 0 0x0 1 11 (88640651402743) box19941_9_gram145 box19941_9_gram154
private theorem box19941_9_gram144_checked : box19941_9_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram143_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram144_run box19941_9_gram144_left_eq box19941_9_gram144_right_eq box19941_9_gram145_checked box19941_9_gram154_checked

private theorem box19941_9_gram161_run : box19941_9_gram143_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram143_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram143_right

private def box19941_9_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram143_right 0 0 1 11 (88640651402743) false).map Grid.toRows)
private def box19941_9_gram161_left : Option (Grid 12) := box19941_9_gram161_leftRows.map Grid.ofRows
private theorem box19941_9_gram161_left_eq : splitChild? row19941Orientation.signs box19941_9_gram143_right 0 0 1 11 (88640651402743) false = box19941_9_gram161_left := by decide +kernel

private def box19941_9_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram143_right 0 0 1 11 (88640651402743) true).map Grid.toRows)
private def box19941_9_gram161_right : Option (Grid 12) := box19941_9_gram161_rightRows.map Grid.ofRows
private theorem box19941_9_gram161_right_eq : splitChild? row19941Orientation.signs box19941_9_gram143_right 0 0 1 11 (88640651402743) true = box19941_9_gram161_right := by decide +kernel

private def box19941_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram161_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_9_gram162_run0 : Option (Grid 12) := box19941_9_gram162_run0Rows.map Grid.ofRows
private theorem box19941_9_gram162_run0_eq : (box19941_9_gram161_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_9_gram162_run0 := by decide +kernel

private theorem box19941_9_gram162_run : box19941_9_gram161_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_9_gram162_run0 :=
  box19941_9_gram162_run0_eq

private def box19941_9_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram162_run0 0 0 3 11 (-88640651402745) false).map Grid.toRows)
private def box19941_9_gram162_left : Option (Grid 12) := box19941_9_gram162_leftRows.map Grid.ofRows
private theorem box19941_9_gram162_left_eq : splitChild? row19941Orientation.signs box19941_9_gram162_run0 0 0 3 11 (-88640651402745) false = box19941_9_gram162_left := by decide +kernel

private def box19941_9_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram162_run0 0 0 3 11 (-88640651402745) true).map Grid.toRows)
private def box19941_9_gram162_right : Option (Grid 12) := box19941_9_gram162_rightRows.map Grid.ofRows
private theorem box19941_9_gram162_right_eq : splitChild? row19941Orientation.signs box19941_9_gram162_run0 0 0 3 11 (-88640651402745) true = box19941_9_gram162_right := by decide +kernel

private def box19941_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram162_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_9_gram163_run0 : Option (Grid 12) := box19941_9_gram163_run0Rows.map Grid.ofRows
private theorem box19941_9_gram163_run0_eq : (box19941_9_gram162_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_9_gram163_run0 := by decide +kernel

private theorem box19941_9_gram163_run : box19941_9_gram162_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_9_gram163_run0 :=
  box19941_9_gram163_run0_eq

private def box19941_9_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram163_run0 0 0 4 11 (88640651402743) false).map Grid.toRows)
private def box19941_9_gram163_left : Option (Grid 12) := box19941_9_gram163_leftRows.map Grid.ofRows
private theorem box19941_9_gram163_left_eq : splitChild? row19941Orientation.signs box19941_9_gram163_run0 0 0 4 11 (88640651402743) false = box19941_9_gram163_left := by decide +kernel

private def box19941_9_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram163_run0 0 0 4 11 (88640651402743) true).map Grid.toRows)
private def box19941_9_gram163_right : Option (Grid 12) := box19941_9_gram163_rightRows.map Grid.ofRows
private theorem box19941_9_gram163_right_eq : splitChild? row19941Orientation.signs box19941_9_gram163_run0 0 0 4 11 (88640651402743) true = box19941_9_gram163_right := by decide +kernel

private def box19941_9_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram163_left.bind (run row19941Orientation.signs 20 0x71baa1b7b1a7b7a474b1b7a1b74174ba71bab75475ba74bab75474bab75475baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_9_gram164_run0 : Option (Grid 12) := box19941_9_gram164_run0Rows.map Grid.ofRows
private theorem box19941_9_gram164_run0_eq : (box19941_9_gram163_left.bind (run row19941Orientation.signs 20 0x71baa1b7b1a7b7a474b1b7a1b74174ba71bab75475ba74bab75474bab75475baa5b4a1b474b154b1)) = box19941_9_gram164_run0 := by decide +kernel

private theorem box19941_9_gram164_run : box19941_9_gram163_left.bind (run row19941Orientation.signs 20 0x71baa1b7b1a7b7a474b1b7a1b74174ba71bab75475ba74bab75474bab75475baa5b4a1b474b154b1) = box19941_9_gram164_run0 :=
  box19941_9_gram164_run0_eq

def box19941_9_gram164 : Tree 12 := .close 20 0x71baa1b7b1a7b7a474b1b7a1b74174ba71bab75475ba74bab75474bab75475baa5b4a1b474b154b1
private theorem box19941_9_gram164_checked : box19941_9_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram163_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram164_run (by decide +kernel)

private def box19941_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram163_right.bind (run row19941Orientation.signs 11 0xb1a7b7a4b75474b175ba74baa5b4a1b4b7a474b154b1))).map Grid.toRows)
private def box19941_9_gram165_run0 : Option (Grid 12) := box19941_9_gram165_run0Rows.map Grid.ofRows
private theorem box19941_9_gram165_run0_eq : (box19941_9_gram163_right.bind (run row19941Orientation.signs 11 0xb1a7b7a4b75474b175ba74baa5b4a1b4b7a474b154b1)) = box19941_9_gram165_run0 := by decide +kernel

private theorem box19941_9_gram165_run : box19941_9_gram163_right.bind (run row19941Orientation.signs 11 0xb1a7b7a4b75474b175ba74baa5b4a1b4b7a474b154b1) = box19941_9_gram165_run0 :=
  box19941_9_gram165_run0_eq

def box19941_9_gram165 : Tree 12 := .close 11 0xb1a7b7a4b75474b175ba74baa5b4a1b4b7a474b154b1
private theorem box19941_9_gram165_checked : box19941_9_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram163_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram165_run (by decide +kernel)

def box19941_9_gram163 : Tree 12 := .split 2 0x74bab731 4 11 (88640651402743) box19941_9_gram164 box19941_9_gram165
private theorem box19941_9_gram163_checked : box19941_9_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram163_run box19941_9_gram163_left_eq box19941_9_gram163_right_eq box19941_9_gram164_checked box19941_9_gram165_checked

private def box19941_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram162_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_9_gram166_run0 : Option (Grid 12) := box19941_9_gram166_run0Rows.map Grid.ofRows
private theorem box19941_9_gram166_run0_eq : (box19941_9_gram162_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_9_gram166_run0 := by decide +kernel

private theorem box19941_9_gram166_run : box19941_9_gram162_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_9_gram166_run0 :=
  box19941_9_gram166_run0_eq

def box19941_9_gram166 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_9_gram166_checked : box19941_9_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram166_run (by decide +kernel)

def box19941_9_gram162 : Tree 12 := .split 1 0xb051 3 11 (-88640651402745) box19941_9_gram163 box19941_9_gram166
private theorem box19941_9_gram162_checked : box19941_9_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram161_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram162_run box19941_9_gram162_left_eq box19941_9_gram162_right_eq box19941_9_gram163_checked box19941_9_gram166_checked

private def box19941_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram161_right.bind (run row19941Orientation.signs 9 0xa354a5b14351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_9_gram167_run0 : Option (Grid 12) := box19941_9_gram167_run0Rows.map Grid.ofRows
private theorem box19941_9_gram167_run0_eq : (box19941_9_gram161_right.bind (run row19941Orientation.signs 9 0xa354a5b14351a2b5a1b4b25354b1b251b051)) = box19941_9_gram167_run0 := by decide +kernel

private theorem box19941_9_gram167_run : box19941_9_gram161_right.bind (run row19941Orientation.signs 9 0xa354a5b14351a2b5a1b4b25354b1b251b051) = box19941_9_gram167_run0 :=
  box19941_9_gram167_run0_eq

private def box19941_9_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram167_run0 0 0 3 11 (-88640651402745) false).map Grid.toRows)
private def box19941_9_gram167_left : Option (Grid 12) := box19941_9_gram167_leftRows.map Grid.ofRows
private theorem box19941_9_gram167_left_eq : splitChild? row19941Orientation.signs box19941_9_gram167_run0 0 0 3 11 (-88640651402745) false = box19941_9_gram167_left := by decide +kernel

private def box19941_9_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram167_run0 0 0 3 11 (-88640651402745) true).map Grid.toRows)
private def box19941_9_gram167_right : Option (Grid 12) := box19941_9_gram167_rightRows.map Grid.ofRows
private theorem box19941_9_gram167_right_eq : splitChild? row19941Orientation.signs box19941_9_gram167_run0 0 0 3 11 (-88640651402745) true = box19941_9_gram167_right := by decide +kernel

private def box19941_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram167_left.bind (run row19941Orientation.signs 32 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab74174bab6a76532b671b741632074baa6536052653250b1b741632074bab073a3b770b4605250b1b74174bab073b73070b4b0737081b74174ba87b381b3b731))).map Grid.toRows)
private def box19941_9_gram168_run0 : Option (Grid 12) := box19941_9_gram168_run0Rows.map Grid.ofRows
private theorem box19941_9_gram168_run0_eq : (box19941_9_gram167_left.bind (run row19941Orientation.signs 32 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab74174bab6a76532b671b741632074baa6536052653250b1b741632074bab073a3b770b4605250b1b74174bab073b73070b4b0737081b74174ba87b381b3b731)) = box19941_9_gram168_run0 := by decide +kernel

private def box19941_9_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram168_run0.bind (run row19941Orientation.signs 11 0x74bab6a7a674b74164b074bab6a7a674b74164b074ba))).map Grid.toRows)
private def box19941_9_gram168_run32 : Option (Grid 12) := box19941_9_gram168_run32Rows.map Grid.ofRows
private theorem box19941_9_gram168_run32_eq : (box19941_9_gram168_run0.bind (run row19941Orientation.signs 11 0x74bab6a7a674b74164b074bab6a7a674b74164b074ba)) = box19941_9_gram168_run32 := by decide +kernel

private theorem box19941_9_gram168_run : box19941_9_gram167_left.bind (run row19941Orientation.signs 43 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab74174bab6a76532b671b741632074baa6536052653250b1b741632074bab073a3b770b4605250b1b74174bab073b73070b4b0737081b74174ba87b381b3b731) = box19941_9_gram168_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab74174bab6a76532b671b741632074baa6536052653250b1b741632074bab073a3b770b4605250b1b74174bab073b73070b4b0737081b74174ba87b381b3b731 box19941_9_gram168_run0_eq (box19941_9_gram168_run32_eq)

private def box19941_9_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram168_run32 0 0 4 11 (88640651402743) false).map Grid.toRows)
private def box19941_9_gram168_left : Option (Grid 12) := box19941_9_gram168_leftRows.map Grid.ofRows
private theorem box19941_9_gram168_left_eq : splitChild? row19941Orientation.signs box19941_9_gram168_run32 0 0 4 11 (88640651402743) false = box19941_9_gram168_left := by decide +kernel

private def box19941_9_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram168_run32 0 0 4 11 (88640651402743) true).map Grid.toRows)
private def box19941_9_gram168_right : Option (Grid 12) := box19941_9_gram168_rightRows.map Grid.ofRows
private theorem box19941_9_gram168_right_eq : splitChild? row19941Orientation.signs box19941_9_gram168_run32 0 0 4 11 (88640651402743) true = box19941_9_gram168_right := by decide +kernel

private def box19941_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram168_left.bind (run row19941Orientation.signs 21 0xb26565a3b263b653a65363b2b632653263b0a3b7b6a7a6756375a5b475b460b4b674a67454b1b74164b0))).map Grid.toRows)
private def box19941_9_gram169_run0 : Option (Grid 12) := box19941_9_gram169_run0Rows.map Grid.ofRows
private theorem box19941_9_gram169_run0_eq : (box19941_9_gram168_left.bind (run row19941Orientation.signs 21 0xb26565a3b263b653a65363b2b632653263b0a3b7b6a7a6756375a5b475b460b4b674a67454b1b74164b0)) = box19941_9_gram169_run0 := by decide +kernel

private theorem box19941_9_gram169_run : box19941_9_gram168_left.bind (run row19941Orientation.signs 21 0xb26565a3b263b653a65363b2b632653263b0a3b7b6a7a6756375a5b475b460b4b674a67454b1b74164b0) = box19941_9_gram169_run0 :=
  box19941_9_gram169_run0_eq

def box19941_9_gram169 : Tree 12 := .close 21 0xb26565a3b263b653a65363b2b632653263b0a3b7b6a7a6756375a5b475b460b4b674a67454b1b74164b0
private theorem box19941_9_gram169_checked : box19941_9_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram168_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram169_run (by decide +kernel)

private def box19941_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram168_right.bind (run row19941Orientation.signs 5 0xba71b74174ba71baa1b4))).map Grid.toRows)
private def box19941_9_gram170_run0 : Option (Grid 12) := box19941_9_gram170_run0Rows.map Grid.ofRows
private theorem box19941_9_gram170_run0_eq : (box19941_9_gram168_right.bind (run row19941Orientation.signs 5 0xba71b74174ba71baa1b4)) = box19941_9_gram170_run0 := by decide +kernel

private theorem box19941_9_gram170_run : box19941_9_gram168_right.bind (run row19941Orientation.signs 5 0xba71b74174ba71baa1b4) = box19941_9_gram170_run0 :=
  box19941_9_gram170_run0_eq

def box19941_9_gram170 : Tree 12 := .close 5 0xba71b74174ba71baa1b4
private theorem box19941_9_gram170_checked : box19941_9_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram168_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram170_run (by decide +kernel)

def box19941_9_gram168 : Tree 12 := .split 43 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab74174bab6a76532b671b741632074baa6536052653250b1b741632074bab073a3b770b4605250b1b74174bab073b73070b4b0737081b74174ba87b381b3b731 4 11 (88640651402743) box19941_9_gram169 box19941_9_gram170
private theorem box19941_9_gram168_checked : box19941_9_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram167_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram168_run box19941_9_gram168_left_eq box19941_9_gram168_right_eq box19941_9_gram169_checked box19941_9_gram170_checked

private def box19941_9_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram167_right.bind (run row19941Orientation.signs 31 0xb2a3a263a653a37253626532a2b172b1b2317231a321213063203210a27621b5a2b372b3a653b253536260526532a2b17231502121306320321021b5b253))).map Grid.toRows)
private def box19941_9_gram171_run0 : Option (Grid 12) := box19941_9_gram171_run0Rows.map Grid.ofRows
private theorem box19941_9_gram171_run0_eq : (box19941_9_gram167_right.bind (run row19941Orientation.signs 31 0xb2a3a263a653a37253626532a2b172b1b2317231a321213063203210a27621b5a2b372b3a653b253536260526532a2b17231502121306320321021b5b253)) = box19941_9_gram171_run0 := by decide +kernel

private theorem box19941_9_gram171_run : box19941_9_gram167_right.bind (run row19941Orientation.signs 31 0xb2a3a263a653a37253626532a2b172b1b2317231a321213063203210a27621b5a2b372b3a653b253536260526532a2b17231502121306320321021b5b253) = box19941_9_gram171_run0 :=
  box19941_9_gram171_run0_eq

def box19941_9_gram171 : Tree 12 := .close 31 0xb2a3a263a653a37253626532a2b172b1b2317231a321213063203210a27621b5a2b372b3a653b253536260526532a2b17231502121306320321021b5b253
private theorem box19941_9_gram171_checked : box19941_9_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram167_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram171_run (by decide +kernel)

def box19941_9_gram167 : Tree 12 := .split 9 0xa354a5b14351a2b5a1b4b25354b1b251b051 3 11 (-88640651402745) box19941_9_gram168 box19941_9_gram171
private theorem box19941_9_gram167_checked : box19941_9_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram161_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram167_run box19941_9_gram167_left_eq box19941_9_gram167_right_eq box19941_9_gram168_checked box19941_9_gram171_checked

def box19941_9_gram161 : Tree 12 := .split 0 0x0 1 11 (88640651402743) box19941_9_gram162 box19941_9_gram167
private theorem box19941_9_gram161_checked : box19941_9_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram143_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram161_run box19941_9_gram161_left_eq box19941_9_gram161_right_eq box19941_9_gram162_checked box19941_9_gram167_checked

def box19941_9_gram143 : Tree 12 := .split 0 0x0 4 11 (65241769148657) box19941_9_gram144 box19941_9_gram161
private theorem box19941_9_gram143_checked : box19941_9_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram133_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram143_run box19941_9_gram143_left_eq box19941_9_gram143_right_eq box19941_9_gram144_checked box19941_9_gram161_checked

def box19941_9_gram133 : Tree 12 := .split 0 0x0 1 11 (65241769148657) box19941_9_gram134 box19941_9_gram143
private theorem box19941_9_gram133_checked : box19941_9_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram132_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram133_run box19941_9_gram133_left_eq box19941_9_gram133_right_eq box19941_9_gram134_checked box19941_9_gram143_checked

private def box19941_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram132_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_9_gram172_run0 : Option (Grid 12) := box19941_9_gram172_run0Rows.map Grid.ofRows
private theorem box19941_9_gram172_run0_eq : (box19941_9_gram132_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_9_gram172_run0 := by decide +kernel

private theorem box19941_9_gram172_run : box19941_9_gram132_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_9_gram172_run0 :=
  box19941_9_gram172_run0_eq

def box19941_9_gram172 : Tree 12 := .close 2 0xb253b231
private theorem box19941_9_gram172_checked : box19941_9_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram132_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram172_run (by decide +kernel)

def box19941_9_gram132 : Tree 12 := .split 0 0x0 3 11 (-65241769148658) box19941_9_gram133 box19941_9_gram172
private theorem box19941_9_gram132_checked : box19941_9_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram131_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram132_run box19941_9_gram132_left_eq box19941_9_gram132_right_eq box19941_9_gram133_checked box19941_9_gram172_checked

private theorem box19941_9_gram173_run : box19941_9_gram131_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram131_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram131_right

private def box19941_9_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram131_right 0 0 3 11 (-65241769148658) false).map Grid.toRows)
private def box19941_9_gram173_left : Option (Grid 12) := box19941_9_gram173_leftRows.map Grid.ofRows
private theorem box19941_9_gram173_left_eq : splitChild? row19941Orientation.signs box19941_9_gram131_right 0 0 3 11 (-65241769148658) false = box19941_9_gram173_left := by decide +kernel

private def box19941_9_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram131_right 0 0 3 11 (-65241769148658) true).map Grid.toRows)
private def box19941_9_gram173_right : Option (Grid 12) := box19941_9_gram173_rightRows.map Grid.ofRows
private theorem box19941_9_gram173_right_eq : splitChild? row19941Orientation.signs box19941_9_gram131_right 0 0 3 11 (-65241769148658) true = box19941_9_gram173_right := by decide +kernel

private theorem box19941_9_gram174_run : box19941_9_gram173_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram173_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram173_left

private def box19941_9_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram173_left 0 0 4 11 (158837298165003) false).map Grid.toRows)
private def box19941_9_gram174_left : Option (Grid 12) := box19941_9_gram174_leftRows.map Grid.ofRows
private theorem box19941_9_gram174_left_eq : splitChild? row19941Orientation.signs box19941_9_gram173_left 0 0 4 11 (158837298165003) false = box19941_9_gram174_left := by decide +kernel

private def box19941_9_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram173_left 0 0 4 11 (158837298165003) true).map Grid.toRows)
private def box19941_9_gram174_right : Option (Grid 12) := box19941_9_gram174_rightRows.map Grid.ofRows
private theorem box19941_9_gram174_right_eq : splitChild? row19941Orientation.signs box19941_9_gram173_left 0 0 4 11 (158837298165003) true = box19941_9_gram174_right := by decide +kernel

private theorem box19941_9_gram175_run : box19941_9_gram174_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram174_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram174_left

private def box19941_9_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram174_left 0 0 1 11 (65241769148657) false).map Grid.toRows)
private def box19941_9_gram175_left : Option (Grid 12) := box19941_9_gram175_leftRows.map Grid.ofRows
private theorem box19941_9_gram175_left_eq : splitChild? row19941Orientation.signs box19941_9_gram174_left 0 0 1 11 (65241769148657) false = box19941_9_gram175_left := by decide +kernel

private def box19941_9_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram174_left 0 0 1 11 (65241769148657) true).map Grid.toRows)
private def box19941_9_gram175_right : Option (Grid 12) := box19941_9_gram175_rightRows.map Grid.ofRows
private theorem box19941_9_gram175_right_eq : splitChild? row19941Orientation.signs box19941_9_gram174_left 0 0 1 11 (65241769148657) true = box19941_9_gram175_right := by decide +kernel

private theorem box19941_9_gram176_run : box19941_9_gram175_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram175_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram175_left

private def box19941_9_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram175_left 0 0 1 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram176_left : Option (Grid 12) := box19941_9_gram176_leftRows.map Grid.ofRows
private theorem box19941_9_gram176_left_eq : splitChild? row19941Orientation.signs box19941_9_gram175_left 0 0 1 11 (41842886894570) false = box19941_9_gram176_left := by decide +kernel

private def box19941_9_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram175_left 0 0 1 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram176_right : Option (Grid 12) := box19941_9_gram176_rightRows.map Grid.ofRows
private theorem box19941_9_gram176_right_eq : splitChild? row19941Orientation.signs box19941_9_gram175_left 0 0 1 11 (41842886894570) true = box19941_9_gram176_right := by decide +kernel

private def box19941_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram176_left.bind (run row19941Orientation.signs 4 0x5021213032b5b231))).map Grid.toRows)
private def box19941_9_gram177_run0 : Option (Grid 12) := box19941_9_gram177_run0Rows.map Grid.ofRows
private theorem box19941_9_gram177_run0_eq : (box19941_9_gram176_left.bind (run row19941Orientation.signs 4 0x5021213032b5b231)) = box19941_9_gram177_run0 := by decide +kernel

private theorem box19941_9_gram177_run : box19941_9_gram176_left.bind (run row19941Orientation.signs 4 0x5021213032b5b231) = box19941_9_gram177_run0 :=
  box19941_9_gram177_run0_eq

def box19941_9_gram177 : Tree 12 := .close 4 0x5021213032b5b231
private theorem box19941_9_gram177_checked : box19941_9_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram176_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram177_run (by decide +kernel)

private def box19941_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram176_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_9_gram178_run0 : Option (Grid 12) := box19941_9_gram178_run0Rows.map Grid.ofRows
private theorem box19941_9_gram178_run0_eq : (box19941_9_gram176_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_9_gram178_run0 := by decide +kernel

private theorem box19941_9_gram178_run : box19941_9_gram176_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_9_gram178_run0 :=
  box19941_9_gram178_run0_eq

private def box19941_9_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram178_run0 0 0 3 11 (-88640651402745) false).map Grid.toRows)
private def box19941_9_gram178_left : Option (Grid 12) := box19941_9_gram178_leftRows.map Grid.ofRows
private theorem box19941_9_gram178_left_eq : splitChild? row19941Orientation.signs box19941_9_gram178_run0 0 0 3 11 (-88640651402745) false = box19941_9_gram178_left := by decide +kernel

private def box19941_9_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram178_run0 0 0 3 11 (-88640651402745) true).map Grid.toRows)
private def box19941_9_gram178_right : Option (Grid 12) := box19941_9_gram178_rightRows.map Grid.ofRows
private theorem box19941_9_gram178_right_eq : splitChild? row19941Orientation.signs box19941_9_gram178_run0 0 0 3 11 (-88640651402745) true = box19941_9_gram178_right := by decide +kernel

private def box19941_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram178_left.bind (run row19941Orientation.signs 6 0x52b3b253b251b231215353b1))).map Grid.toRows)
private def box19941_9_gram179_run0 : Option (Grid 12) := box19941_9_gram179_run0Rows.map Grid.ofRows
private theorem box19941_9_gram179_run0_eq : (box19941_9_gram178_left.bind (run row19941Orientation.signs 6 0x52b3b253b251b231215353b1)) = box19941_9_gram179_run0 := by decide +kernel

private theorem box19941_9_gram179_run : box19941_9_gram178_left.bind (run row19941Orientation.signs 6 0x52b3b253b251b231215353b1) = box19941_9_gram179_run0 :=
  box19941_9_gram179_run0_eq

def box19941_9_gram179 : Tree 12 := .close 6 0x52b3b253b251b231215353b1
private theorem box19941_9_gram179_checked : box19941_9_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram178_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram179_run (by decide +kernel)

private def box19941_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram178_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram180_run0 : Option (Grid 12) := box19941_9_gram180_run0Rows.map Grid.ofRows
private theorem box19941_9_gram180_run0_eq : (box19941_9_gram178_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram180_run0 := by decide +kernel

private theorem box19941_9_gram180_run : box19941_9_gram178_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram180_run0 :=
  box19941_9_gram180_run0_eq

def box19941_9_gram180 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram180_checked : box19941_9_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram178_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram180_run (by decide +kernel)

def box19941_9_gram178 : Tree 12 := .split 1 0xb051 3 11 (-88640651402745) box19941_9_gram179 box19941_9_gram180
private theorem box19941_9_gram178_checked : box19941_9_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram176_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram178_run box19941_9_gram178_left_eq box19941_9_gram178_right_eq box19941_9_gram179_checked box19941_9_gram180_checked

def box19941_9_gram176 : Tree 12 := .split 0 0x0 1 11 (41842886894570) box19941_9_gram177 box19941_9_gram178
private theorem box19941_9_gram176_checked : box19941_9_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram175_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram176_run box19941_9_gram176_left_eq box19941_9_gram176_right_eq box19941_9_gram177_checked box19941_9_gram178_checked

private theorem box19941_9_gram181_run : box19941_9_gram175_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram175_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram175_right

private def box19941_9_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram175_right 0 0 1 11 (88640651402743) false).map Grid.toRows)
private def box19941_9_gram181_left : Option (Grid 12) := box19941_9_gram181_leftRows.map Grid.ofRows
private theorem box19941_9_gram181_left_eq : splitChild? row19941Orientation.signs box19941_9_gram175_right 0 0 1 11 (88640651402743) false = box19941_9_gram181_left := by decide +kernel

private def box19941_9_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram175_right 0 0 1 11 (88640651402743) true).map Grid.toRows)
private def box19941_9_gram181_right : Option (Grid 12) := box19941_9_gram181_rightRows.map Grid.ofRows
private theorem box19941_9_gram181_right_eq : splitChild? row19941Orientation.signs box19941_9_gram175_right 0 0 1 11 (88640651402743) true = box19941_9_gram181_right := by decide +kernel

private def box19941_9_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram181_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_9_gram182_run0 : Option (Grid 12) := box19941_9_gram182_run0Rows.map Grid.ofRows
private theorem box19941_9_gram182_run0_eq : (box19941_9_gram181_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_9_gram182_run0 := by decide +kernel

private theorem box19941_9_gram182_run : box19941_9_gram181_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_9_gram182_run0 :=
  box19941_9_gram182_run0_eq

private def box19941_9_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram182_run0 0 0 3 11 (-88640651402745) false).map Grid.toRows)
private def box19941_9_gram182_left : Option (Grid 12) := box19941_9_gram182_leftRows.map Grid.ofRows
private theorem box19941_9_gram182_left_eq : splitChild? row19941Orientation.signs box19941_9_gram182_run0 0 0 3 11 (-88640651402745) false = box19941_9_gram182_left := by decide +kernel

private def box19941_9_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram182_run0 0 0 3 11 (-88640651402745) true).map Grid.toRows)
private def box19941_9_gram182_right : Option (Grid 12) := box19941_9_gram182_rightRows.map Grid.ofRows
private theorem box19941_9_gram182_right_eq : splitChild? row19941Orientation.signs box19941_9_gram182_run0 0 0 3 11 (-88640651402745) true = box19941_9_gram182_right := by decide +kernel

private def box19941_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram182_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_9_gram183_run0 : Option (Grid 12) := box19941_9_gram183_run0Rows.map Grid.ofRows
private theorem box19941_9_gram183_run0_eq : (box19941_9_gram182_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_9_gram183_run0 := by decide +kernel

private theorem box19941_9_gram183_run : box19941_9_gram182_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_9_gram183_run0 :=
  box19941_9_gram183_run0_eq

def box19941_9_gram183 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_9_gram183_checked : box19941_9_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram182_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram183_run (by decide +kernel)

private def box19941_9_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram182_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_9_gram184_run0 : Option (Grid 12) := box19941_9_gram184_run0Rows.map Grid.ofRows
private theorem box19941_9_gram184_run0_eq : (box19941_9_gram182_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_9_gram184_run0 := by decide +kernel

private theorem box19941_9_gram184_run : box19941_9_gram182_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_9_gram184_run0 :=
  box19941_9_gram184_run0_eq

def box19941_9_gram184 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_9_gram184_checked : box19941_9_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram182_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram184_run (by decide +kernel)

def box19941_9_gram182 : Tree 12 := .split 2 0xa1b4b051 3 11 (-88640651402745) box19941_9_gram183 box19941_9_gram184
private theorem box19941_9_gram182_checked : box19941_9_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram181_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram182_run box19941_9_gram182_left_eq box19941_9_gram182_right_eq box19941_9_gram183_checked box19941_9_gram184_checked

private def box19941_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram181_right.bind (run row19941Orientation.signs 9 0x74b1b471b74174bab74174bab721b253b251))).map Grid.toRows)
private def box19941_9_gram185_run0 : Option (Grid 12) := box19941_9_gram185_run0Rows.map Grid.ofRows
private theorem box19941_9_gram185_run0_eq : (box19941_9_gram181_right.bind (run row19941Orientation.signs 9 0x74b1b471b74174bab74174bab721b253b251)) = box19941_9_gram185_run0 := by decide +kernel

private theorem box19941_9_gram185_run : box19941_9_gram181_right.bind (run row19941Orientation.signs 9 0x74b1b471b74174bab74174bab721b253b251) = box19941_9_gram185_run0 :=
  box19941_9_gram185_run0_eq

def box19941_9_gram185 : Tree 12 := .close 9 0x74b1b471b74174bab74174bab721b253b251
private theorem box19941_9_gram185_checked : box19941_9_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram181_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram185_run (by decide +kernel)

def box19941_9_gram181 : Tree 12 := .split 0 0x0 1 11 (88640651402743) box19941_9_gram182 box19941_9_gram185
private theorem box19941_9_gram181_checked : box19941_9_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram175_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram181_run box19941_9_gram181_left_eq box19941_9_gram181_right_eq box19941_9_gram182_checked box19941_9_gram185_checked

def box19941_9_gram175 : Tree 12 := .split 0 0x0 1 11 (65241769148657) box19941_9_gram176 box19941_9_gram181
private theorem box19941_9_gram175_checked : box19941_9_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram174_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram175_run box19941_9_gram175_left_eq box19941_9_gram175_right_eq box19941_9_gram176_checked box19941_9_gram181_checked

private def box19941_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram174_right.bind (run row19941Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box19941_9_gram186_run0 : Option (Grid 12) := box19941_9_gram186_run0Rows.map Grid.ofRows
private theorem box19941_9_gram186_run0_eq : (box19941_9_gram174_right.bind (run row19941Orientation.signs 1 0xb1a4)) = box19941_9_gram186_run0 := by decide +kernel

private theorem box19941_9_gram186_run : box19941_9_gram174_right.bind (run row19941Orientation.signs 1 0xb1a4) = box19941_9_gram186_run0 :=
  box19941_9_gram186_run0_eq

private def box19941_9_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram186_run0 0 0 1 11 (68954196944254) false).map Grid.toRows)
private def box19941_9_gram186_left : Option (Grid 12) := box19941_9_gram186_leftRows.map Grid.ofRows
private theorem box19941_9_gram186_left_eq : splitChild? row19941Orientation.signs box19941_9_gram186_run0 0 0 1 11 (68954196944254) false = box19941_9_gram186_left := by decide +kernel

private def box19941_9_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram186_run0 0 0 1 11 (68954196944254) true).map Grid.toRows)
private def box19941_9_gram186_right : Option (Grid 12) := box19941_9_gram186_rightRows.map Grid.ofRows
private theorem box19941_9_gram186_right_eq : splitChild? row19941Orientation.signs box19941_9_gram186_run0 0 0 1 11 (68954196944254) true = box19941_9_gram186_right := by decide +kernel

private def box19941_9_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram186_left.bind (run row19941Orientation.signs 2 0x54b1b051))).map Grid.toRows)
private def box19941_9_gram187_run0 : Option (Grid 12) := box19941_9_gram187_run0Rows.map Grid.ofRows
private theorem box19941_9_gram187_run0_eq : (box19941_9_gram186_left.bind (run row19941Orientation.signs 2 0x54b1b051)) = box19941_9_gram187_run0 := by decide +kernel

private theorem box19941_9_gram187_run : box19941_9_gram186_left.bind (run row19941Orientation.signs 2 0x54b1b051) = box19941_9_gram187_run0 :=
  box19941_9_gram187_run0_eq

private def box19941_9_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram187_run0 0 0 4 11 (182236180419090) false).map Grid.toRows)
private def box19941_9_gram187_left : Option (Grid 12) := box19941_9_gram187_leftRows.map Grid.ofRows
private theorem box19941_9_gram187_left_eq : splitChild? row19941Orientation.signs box19941_9_gram187_run0 0 0 4 11 (182236180419090) false = box19941_9_gram187_left := by decide +kernel

private def box19941_9_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram187_run0 0 0 4 11 (182236180419090) true).map Grid.toRows)
private def box19941_9_gram187_right : Option (Grid 12) := box19941_9_gram187_rightRows.map Grid.ofRows
private theorem box19941_9_gram187_right_eq : splitChild? row19941Orientation.signs box19941_9_gram187_run0 0 0 4 11 (182236180419090) true = box19941_9_gram187_right := by decide +kernel

private def box19941_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram187_left.bind (run row19941Orientation.signs 18 0xb41040b5b475b17575b4b7a4b073507370b17451b31075ba74bab07370b1b7a1a5b4a1b4))).map Grid.toRows)
private def box19941_9_gram188_run0 : Option (Grid 12) := box19941_9_gram188_run0Rows.map Grid.ofRows
private theorem box19941_9_gram188_run0_eq : (box19941_9_gram187_left.bind (run row19941Orientation.signs 18 0xb41040b5b475b17575b4b7a4b073507370b17451b31075ba74bab07370b1b7a1a5b4a1b4)) = box19941_9_gram188_run0 := by decide +kernel

private theorem box19941_9_gram188_run : box19941_9_gram187_left.bind (run row19941Orientation.signs 18 0xb41040b5b475b17575b4b7a4b073507370b17451b31075ba74bab07370b1b7a1a5b4a1b4) = box19941_9_gram188_run0 :=
  box19941_9_gram188_run0_eq

def box19941_9_gram188 : Tree 12 := .close 18 0xb41040b5b475b17575b4b7a4b073507370b17451b31075ba74bab07370b1b7a1a5b4a1b4
private theorem box19941_9_gram188_checked : box19941_9_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram187_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram188_run (by decide +kernel)

private def box19941_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram187_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_9_gram189_run0 : Option (Grid 12) := box19941_9_gram189_run0Rows.map Grid.ofRows
private theorem box19941_9_gram189_run0_eq : (box19941_9_gram187_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_9_gram189_run0 := by decide +kernel

private theorem box19941_9_gram189_run : box19941_9_gram187_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_9_gram189_run0 :=
  box19941_9_gram189_run0_eq

def box19941_9_gram189 : Tree 12 := .close 1 0xb084
private theorem box19941_9_gram189_checked : box19941_9_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram187_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram189_run (by decide +kernel)

def box19941_9_gram187 : Tree 12 := .split 2 0x54b1b051 4 11 (182236180419090) box19941_9_gram188 box19941_9_gram189
private theorem box19941_9_gram187_checked : box19941_9_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram186_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram187_run box19941_9_gram187_left_eq box19941_9_gram187_right_eq box19941_9_gram188_checked box19941_9_gram189_checked

private def box19941_9_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram186_right.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_9_gram190_run0 : Option (Grid 12) := box19941_9_gram190_run0Rows.map Grid.ofRows
private theorem box19941_9_gram190_run0_eq : (box19941_9_gram186_right.bind (run row19941Orientation.signs 1 0xb251)) = box19941_9_gram190_run0 := by decide +kernel

private theorem box19941_9_gram190_run : box19941_9_gram186_right.bind (run row19941Orientation.signs 1 0xb251) = box19941_9_gram190_run0 :=
  box19941_9_gram190_run0_eq

private def box19941_9_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram190_run0 0 0 4 11 (182236180419090) false).map Grid.toRows)
private def box19941_9_gram190_left : Option (Grid 12) := box19941_9_gram190_leftRows.map Grid.ofRows
private theorem box19941_9_gram190_left_eq : splitChild? row19941Orientation.signs box19941_9_gram190_run0 0 0 4 11 (182236180419090) false = box19941_9_gram190_left := by decide +kernel

private def box19941_9_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram190_run0 0 0 4 11 (182236180419090) true).map Grid.toRows)
private def box19941_9_gram190_right : Option (Grid 12) := box19941_9_gram190_rightRows.map Grid.ofRows
private theorem box19941_9_gram190_right_eq : splitChild? row19941Orientation.signs box19941_9_gram190_run0 0 0 4 11 (182236180419090) true = box19941_9_gram190_right := by decide +kernel

private def box19941_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram190_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_9_gram191_run0 : Option (Grid 12) := box19941_9_gram191_run0Rows.map Grid.ofRows
private theorem box19941_9_gram191_run0_eq : (box19941_9_gram190_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_9_gram191_run0 := by decide +kernel

private theorem box19941_9_gram191_run : box19941_9_gram190_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_9_gram191_run0 :=
  box19941_9_gram191_run0_eq

private def box19941_9_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram191_run0 0 0 3 11 (-88640651402745) false).map Grid.toRows)
private def box19941_9_gram191_left : Option (Grid 12) := box19941_9_gram191_leftRows.map Grid.ofRows
private theorem box19941_9_gram191_left_eq : splitChild? row19941Orientation.signs box19941_9_gram191_run0 0 0 3 11 (-88640651402745) false = box19941_9_gram191_left := by decide +kernel

private def box19941_9_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram191_run0 0 0 3 11 (-88640651402745) true).map Grid.toRows)
private def box19941_9_gram191_right : Option (Grid 12) := box19941_9_gram191_rightRows.map Grid.ofRows
private theorem box19941_9_gram191_right_eq : splitChild? row19941Orientation.signs box19941_9_gram191_run0 0 0 3 11 (-88640651402745) true = box19941_9_gram191_right := by decide +kernel

private def box19941_9_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram191_left.bind (run row19941Orientation.signs 6 0xb1a7b7a471a4b74174bab731))).map Grid.toRows)
private def box19941_9_gram192_run0 : Option (Grid 12) := box19941_9_gram192_run0Rows.map Grid.ofRows
private theorem box19941_9_gram192_run0_eq : (box19941_9_gram191_left.bind (run row19941Orientation.signs 6 0xb1a7b7a471a4b74174bab731)) = box19941_9_gram192_run0 := by decide +kernel

private theorem box19941_9_gram192_run : box19941_9_gram191_left.bind (run row19941Orientation.signs 6 0xb1a7b7a471a4b74174bab731) = box19941_9_gram192_run0 :=
  box19941_9_gram192_run0_eq

def box19941_9_gram192 : Tree 12 := .close 6 0xb1a7b7a471a4b74174bab731
private theorem box19941_9_gram192_checked : box19941_9_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram191_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram192_run (by decide +kernel)

private def box19941_9_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram191_right.bind (run row19941Orientation.signs 10 0x41baa1b7b1a7b7a1b72172302130321021b5b253))).map Grid.toRows)
private def box19941_9_gram193_run0 : Option (Grid 12) := box19941_9_gram193_run0Rows.map Grid.ofRows
private theorem box19941_9_gram193_run0_eq : (box19941_9_gram191_right.bind (run row19941Orientation.signs 10 0x41baa1b7b1a7b7a1b72172302130321021b5b253)) = box19941_9_gram193_run0 := by decide +kernel

private theorem box19941_9_gram193_run : box19941_9_gram191_right.bind (run row19941Orientation.signs 10 0x41baa1b7b1a7b7a1b72172302130321021b5b253) = box19941_9_gram193_run0 :=
  box19941_9_gram193_run0_eq

def box19941_9_gram193 : Tree 12 := .close 10 0x41baa1b7b1a7b7a1b72172302130321021b5b253
private theorem box19941_9_gram193_checked : box19941_9_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram191_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram193_run (by decide +kernel)

def box19941_9_gram191 : Tree 12 := .split 1 0xa1b4 3 11 (-88640651402745) box19941_9_gram192 box19941_9_gram193
private theorem box19941_9_gram191_checked : box19941_9_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram190_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram191_run box19941_9_gram191_left_eq box19941_9_gram191_right_eq box19941_9_gram192_checked box19941_9_gram193_checked

private def box19941_9_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram190_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_9_gram194_run0 : Option (Grid 12) := box19941_9_gram194_run0Rows.map Grid.ofRows
private theorem box19941_9_gram194_run0_eq : (box19941_9_gram190_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_9_gram194_run0 := by decide +kernel

private theorem box19941_9_gram194_run : box19941_9_gram190_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_9_gram194_run0 :=
  box19941_9_gram194_run0_eq

def box19941_9_gram194 : Tree 12 := .close 1 0xb084
private theorem box19941_9_gram194_checked : box19941_9_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram190_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram194_run (by decide +kernel)

def box19941_9_gram190 : Tree 12 := .split 1 0xb251 4 11 (182236180419090) box19941_9_gram191 box19941_9_gram194
private theorem box19941_9_gram190_checked : box19941_9_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram186_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram190_run box19941_9_gram190_left_eq box19941_9_gram190_right_eq box19941_9_gram191_checked box19941_9_gram194_checked

def box19941_9_gram186 : Tree 12 := .split 1 0xb1a4 1 11 (68954196944254) box19941_9_gram187 box19941_9_gram190
private theorem box19941_9_gram186_checked : box19941_9_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram174_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram186_run box19941_9_gram186_left_eq box19941_9_gram186_right_eq box19941_9_gram187_checked box19941_9_gram190_checked

def box19941_9_gram174 : Tree 12 := .split 0 0x0 4 11 (158837298165003) box19941_9_gram175 box19941_9_gram186
private theorem box19941_9_gram174_checked : box19941_9_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram173_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram174_run box19941_9_gram174_left_eq box19941_9_gram174_right_eq box19941_9_gram175_checked box19941_9_gram186_checked

private def box19941_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram173_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_9_gram195_run0 : Option (Grid 12) := box19941_9_gram195_run0Rows.map Grid.ofRows
private theorem box19941_9_gram195_run0_eq : (box19941_9_gram173_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_9_gram195_run0 := by decide +kernel

private theorem box19941_9_gram195_run : box19941_9_gram173_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_9_gram195_run0 :=
  box19941_9_gram195_run0_eq

def box19941_9_gram195 : Tree 12 := .close 2 0xb253b231
private theorem box19941_9_gram195_checked : box19941_9_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram173_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram195_run (by decide +kernel)

def box19941_9_gram173 : Tree 12 := .split 0 0x0 3 11 (-65241769148658) box19941_9_gram174 box19941_9_gram195
private theorem box19941_9_gram173_checked : box19941_9_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram131_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram173_run box19941_9_gram173_left_eq box19941_9_gram173_right_eq box19941_9_gram174_checked box19941_9_gram195_checked

def box19941_9_gram131 : Tree 12 := .split 1 0xb083 4 11 (112039533656830) box19941_9_gram132 box19941_9_gram173
theorem box19941_9_gram131_checked : box19941_9_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram131_run box19941_9_gram131_left_eq box19941_9_gram131_right_eq box19941_9_gram132_checked box19941_9_gram173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
