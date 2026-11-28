module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_15_gram138_run : box19941_15_gram137_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram137_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram137_left

private def box19941_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram137_left 0 0 1 11 (67952274218334) false).map Grid.toRows)
private def box19941_15_gram138_left : Option (Grid 12) := box19941_15_gram138_leftRows.map Grid.ofRows
private theorem box19941_15_gram138_left_eq : splitChild? row19941Orientation.signs box19941_15_gram137_left 0 0 1 11 (67952274218334) false = box19941_15_gram138_left := by decide +kernel

private def box19941_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram137_left 0 0 1 11 (67952274218334) true).map Grid.toRows)
private def box19941_15_gram138_right : Option (Grid 12) := box19941_15_gram138_rightRows.map Grid.ofRows
private theorem box19941_15_gram138_right_eq : splitChild? row19941Orientation.signs box19941_15_gram137_left 0 0 1 11 (67952274218334) true = box19941_15_gram138_right := by decide +kernel

private theorem box19941_15_gram139_run : box19941_15_gram138_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram138_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram138_left

private def box19941_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram138_left 0 0 4 11 (67952274218334) false).map Grid.toRows)
private def box19941_15_gram139_left : Option (Grid 12) := box19941_15_gram139_leftRows.map Grid.ofRows
private theorem box19941_15_gram139_left_eq : splitChild? row19941Orientation.signs box19941_15_gram138_left 0 0 4 11 (67952274218334) false = box19941_15_gram139_left := by decide +kernel

private def box19941_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram138_left 0 0 4 11 (67952274218334) true).map Grid.toRows)
private def box19941_15_gram139_right : Option (Grid 12) := box19941_15_gram139_rightRows.map Grid.ofRows
private theorem box19941_15_gram139_right_eq : splitChild? row19941Orientation.signs box19941_15_gram138_left 0 0 4 11 (67952274218334) true = box19941_15_gram139_right := by decide +kernel

private theorem box19941_15_gram140_run : box19941_15_gram139_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram139_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram139_left

private def box19941_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram139_left 0 0 3 11 (-68566874067010) false).map Grid.toRows)
private def box19941_15_gram140_left : Option (Grid 12) := box19941_15_gram140_leftRows.map Grid.ofRows
private theorem box19941_15_gram140_left_eq : splitChild? row19941Orientation.signs box19941_15_gram139_left 0 0 3 11 (-68566874067010) false = box19941_15_gram140_left := by decide +kernel

private def box19941_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram139_left 0 0 3 11 (-68566874067010) true).map Grid.toRows)
private def box19941_15_gram140_right : Option (Grid 12) := box19941_15_gram140_rightRows.map Grid.ofRows
private theorem box19941_15_gram140_right_eq : splitChild? row19941Orientation.signs box19941_15_gram139_left 0 0 3 11 (-68566874067010) true = box19941_15_gram140_right := by decide +kernel

private theorem box19941_15_gram141_run : box19941_15_gram140_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram140_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram140_left

private def box19941_15_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram140_left 0 0 1 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram141_left : Option (Grid 12) := box19941_15_gram141_leftRows.map Grid.ofRows
private theorem box19941_15_gram141_left_eq : splitChild? row19941Orientation.signs box19941_15_gram140_left 0 0 1 11 (44820424855727) false = box19941_15_gram141_left := by decide +kernel

private def box19941_15_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram140_left 0 0 1 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram141_right : Option (Grid 12) := box19941_15_gram141_rightRows.map Grid.ofRows
private theorem box19941_15_gram141_right_eq : splitChild? row19941Orientation.signs box19941_15_gram140_left 0 0 1 11 (44820424855727) true = box19941_15_gram141_right := by decide +kernel

private def box19941_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram141_left.bind (run row19941Orientation.signs 21 0x52b3b25353626532b31053103210215350b2b05221b0321032b5b253b05221b0b310b210b052b231b031))).map Grid.toRows)
private def box19941_15_gram142_run0 : Option (Grid 12) := box19941_15_gram142_run0Rows.map Grid.ofRows
private theorem box19941_15_gram142_run0_eq : (box19941_15_gram141_left.bind (run row19941Orientation.signs 21 0x52b3b25353626532b31053103210215350b2b05221b0321032b5b253b05221b0b310b210b052b231b031)) = box19941_15_gram142_run0 := by decide +kernel

private theorem box19941_15_gram142_run : box19941_15_gram141_left.bind (run row19941Orientation.signs 21 0x52b3b25353626532b31053103210215350b2b05221b0321032b5b253b05221b0b310b210b052b231b031) = box19941_15_gram142_run0 :=
  box19941_15_gram142_run0_eq

def box19941_15_gram142 : Tree 12 := .close 21 0x52b3b25353626532b31053103210215350b2b05221b0321032b5b253b05221b0b310b210b052b231b031
private theorem box19941_15_gram142_checked : box19941_15_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram142_run (by decide +kernel)

private def box19941_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram141_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_15_gram143_run0 : Option (Grid 12) := box19941_15_gram143_run0Rows.map Grid.ofRows
private theorem box19941_15_gram143_run0_eq : (box19941_15_gram141_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_15_gram143_run0 := by decide +kernel

private theorem box19941_15_gram143_run : box19941_15_gram141_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_15_gram143_run0 :=
  box19941_15_gram143_run0_eq

private def box19941_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram143_run0 0 0 4 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram143_left : Option (Grid 12) := box19941_15_gram143_leftRows.map Grid.ofRows
private theorem box19941_15_gram143_left_eq : splitChild? row19941Orientation.signs box19941_15_gram143_run0 0 0 4 11 (44820424855727) false = box19941_15_gram143_left := by decide +kernel

private def box19941_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram143_run0 0 0 4 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram143_right : Option (Grid 12) := box19941_15_gram143_rightRows.map Grid.ofRows
private theorem box19941_15_gram143_right_eq : splitChild? row19941Orientation.signs box19941_15_gram143_run0 0 0 4 11 (44820424855727) true = box19941_15_gram143_right := by decide +kernel

private def box19941_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram143_left.bind (run row19941Orientation.signs 5 0xb45343b143ba43b554b1))).map Grid.toRows)
private def box19941_15_gram144_run0 : Option (Grid 12) := box19941_15_gram144_run0Rows.map Grid.ofRows
private theorem box19941_15_gram144_run0_eq : (box19941_15_gram143_left.bind (run row19941Orientation.signs 5 0xb45343b143ba43b554b1)) = box19941_15_gram144_run0 := by decide +kernel

private theorem box19941_15_gram144_run : box19941_15_gram143_left.bind (run row19941Orientation.signs 5 0xb45343b143ba43b554b1) = box19941_15_gram144_run0 :=
  box19941_15_gram144_run0_eq

def box19941_15_gram144 : Tree 12 := .close 5 0xb45343b143ba43b554b1
private theorem box19941_15_gram144_checked : box19941_15_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram143_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram144_run (by decide +kernel)

private def box19941_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram143_right.bind (run row19941Orientation.signs 9 0x10b3b04343b143baa3b1b34143b5a1b454b1))).map Grid.toRows)
private def box19941_15_gram145_run0 : Option (Grid 12) := box19941_15_gram145_run0Rows.map Grid.ofRows
private theorem box19941_15_gram145_run0_eq : (box19941_15_gram143_right.bind (run row19941Orientation.signs 9 0x10b3b04343b143baa3b1b34143b5a1b454b1)) = box19941_15_gram145_run0 := by decide +kernel

private theorem box19941_15_gram145_run : box19941_15_gram143_right.bind (run row19941Orientation.signs 9 0x10b3b04343b143baa3b1b34143b5a1b454b1) = box19941_15_gram145_run0 :=
  box19941_15_gram145_run0_eq

def box19941_15_gram145 : Tree 12 := .close 9 0x10b3b04343b143baa3b1b34143b5a1b454b1
private theorem box19941_15_gram145_checked : box19941_15_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram143_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram145_run (by decide +kernel)

def box19941_15_gram143 : Tree 12 := .split 1 0xb051 4 11 (44820424855727) box19941_15_gram144 box19941_15_gram145
private theorem box19941_15_gram143_checked : box19941_15_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram141_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram143_run box19941_15_gram143_left_eq box19941_15_gram143_right_eq box19941_15_gram144_checked box19941_15_gram145_checked

def box19941_15_gram141 : Tree 12 := .split 0 0x0 1 11 (44820424855727) box19941_15_gram142 box19941_15_gram143
private theorem box19941_15_gram141_checked : box19941_15_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram140_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram141_run box19941_15_gram141_left_eq box19941_15_gram141_right_eq box19941_15_gram142_checked box19941_15_gram143_checked

private def box19941_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram140_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_15_gram146_run0 : Option (Grid 12) := box19941_15_gram146_run0Rows.map Grid.ofRows
private theorem box19941_15_gram146_run0_eq : (box19941_15_gram140_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_15_gram146_run0 := by decide +kernel

private theorem box19941_15_gram146_run : box19941_15_gram140_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_15_gram146_run0 :=
  box19941_15_gram146_run0_eq

def box19941_15_gram146 : Tree 12 := .close 2 0xb352b231
private theorem box19941_15_gram146_checked : box19941_15_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram146_run (by decide +kernel)

def box19941_15_gram140 : Tree 12 := .split 0 0x0 3 11 (-68566874067010) box19941_15_gram141 box19941_15_gram146
private theorem box19941_15_gram140_checked : box19941_15_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram139_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram140_run box19941_15_gram140_left_eq box19941_15_gram140_right_eq box19941_15_gram141_checked box19941_15_gram146_checked

private theorem box19941_15_gram147_run : box19941_15_gram139_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram139_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram139_right

private def box19941_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram139_right 0 0 3 11 (-68566874067010) false).map Grid.toRows)
private def box19941_15_gram147_left : Option (Grid 12) := box19941_15_gram147_leftRows.map Grid.ofRows
private theorem box19941_15_gram147_left_eq : splitChild? row19941Orientation.signs box19941_15_gram139_right 0 0 3 11 (-68566874067010) false = box19941_15_gram147_left := by decide +kernel

private def box19941_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram139_right 0 0 3 11 (-68566874067010) true).map Grid.toRows)
private def box19941_15_gram147_right : Option (Grid 12) := box19941_15_gram147_rightRows.map Grid.ofRows
private theorem box19941_15_gram147_right_eq : splitChild? row19941Orientation.signs box19941_15_gram139_right 0 0 3 11 (-68566874067010) true = box19941_15_gram147_right := by decide +kernel

private theorem box19941_15_gram148_run : box19941_15_gram147_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram147_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram147_left

private def box19941_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram147_left 0 0 1 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram148_left : Option (Grid 12) := box19941_15_gram148_leftRows.map Grid.ofRows
private theorem box19941_15_gram148_left_eq : splitChild? row19941Orientation.signs box19941_15_gram147_left 0 0 1 11 (44820424855727) false = box19941_15_gram148_left := by decide +kernel

private def box19941_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram147_left 0 0 1 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram148_right : Option (Grid 12) := box19941_15_gram148_rightRows.map Grid.ofRows
private theorem box19941_15_gram148_right_eq : splitChild? row19941Orientation.signs box19941_15_gram147_left 0 0 1 11 (44820424855727) true = box19941_15_gram148_right := by decide +kernel

private def box19941_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram148_left.bind (run row19941Orientation.signs 21 0x52b3b25353626532b31053103210215350b2b05221b0321032b5b253b05221b0b310b210b052b231b031))).map Grid.toRows)
private def box19941_15_gram149_run0 : Option (Grid 12) := box19941_15_gram149_run0Rows.map Grid.ofRows
private theorem box19941_15_gram149_run0_eq : (box19941_15_gram148_left.bind (run row19941Orientation.signs 21 0x52b3b25353626532b31053103210215350b2b05221b0321032b5b253b05221b0b310b210b052b231b031)) = box19941_15_gram149_run0 := by decide +kernel

private theorem box19941_15_gram149_run : box19941_15_gram148_left.bind (run row19941Orientation.signs 21 0x52b3b25353626532b31053103210215350b2b05221b0321032b5b253b05221b0b310b210b052b231b031) = box19941_15_gram149_run0 :=
  box19941_15_gram149_run0_eq

def box19941_15_gram149 : Tree 12 := .close 21 0x52b3b25353626532b31053103210215350b2b05221b0321032b5b253b05221b0b310b210b052b231b031
private theorem box19941_15_gram149_checked : box19941_15_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram148_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram149_run (by decide +kernel)

private def box19941_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram148_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_15_gram150_run0 : Option (Grid 12) := box19941_15_gram150_run0Rows.map Grid.ofRows
private theorem box19941_15_gram150_run0_eq : (box19941_15_gram148_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_15_gram150_run0 := by decide +kernel

private theorem box19941_15_gram150_run : box19941_15_gram148_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_15_gram150_run0 :=
  box19941_15_gram150_run0_eq

private def box19941_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram150_run0 0 0 4 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram150_left : Option (Grid 12) := box19941_15_gram150_leftRows.map Grid.ofRows
private theorem box19941_15_gram150_left_eq : splitChild? row19941Orientation.signs box19941_15_gram150_run0 0 0 4 11 (91084123580941) false = box19941_15_gram150_left := by decide +kernel

private def box19941_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram150_run0 0 0 4 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram150_right : Option (Grid 12) := box19941_15_gram150_rightRows.map Grid.ofRows
private theorem box19941_15_gram150_right_eq : splitChild? row19941Orientation.signs box19941_15_gram150_run0 0 0 4 11 (91084123580941) true = box19941_15_gram150_right := by decide +kernel

private theorem box19941_15_gram151_run : box19941_15_gram150_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram150_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram150_left

private def box19941_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram150_left 0 0 3 11 (-95386245767978) false).map Grid.toRows)
private def box19941_15_gram151_left : Option (Grid 12) := box19941_15_gram151_leftRows.map Grid.ofRows
private theorem box19941_15_gram151_left_eq : splitChild? row19941Orientation.signs box19941_15_gram150_left 0 0 3 11 (-95386245767978) false = box19941_15_gram151_left := by decide +kernel

private def box19941_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram150_left 0 0 3 11 (-95386245767978) true).map Grid.toRows)
private def box19941_15_gram151_right : Option (Grid 12) := box19941_15_gram151_rightRows.map Grid.ofRows
private theorem box19941_15_gram151_right_eq : splitChild? row19941Orientation.signs box19941_15_gram150_left 0 0 3 11 (-95386245767978) true = box19941_15_gram151_right := by decide +kernel

private theorem box19941_15_gram152_run : box19941_15_gram151_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram151_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram151_left

private def box19941_15_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram151_left 0 0 1 11 (56386349537030) false).map Grid.toRows)
private def box19941_15_gram152_left : Option (Grid 12) := box19941_15_gram152_leftRows.map Grid.ofRows
private theorem box19941_15_gram152_left_eq : splitChild? row19941Orientation.signs box19941_15_gram151_left 0 0 1 11 (56386349537030) false = box19941_15_gram152_left := by decide +kernel

private def box19941_15_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram151_left 0 0 1 11 (56386349537030) true).map Grid.toRows)
private def box19941_15_gram152_right : Option (Grid 12) := box19941_15_gram152_rightRows.map Grid.ofRows
private theorem box19941_15_gram152_right_eq : splitChild? row19941Orientation.signs box19941_15_gram151_left 0 0 1 11 (56386349537030) true = box19941_15_gram152_right := by decide +kernel

private def box19941_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram152_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram153_run0 : Option (Grid 12) := box19941_15_gram153_run0Rows.map Grid.ofRows
private theorem box19941_15_gram153_run0_eq : (box19941_15_gram152_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram153_run0 := by decide +kernel

private theorem box19941_15_gram153_run : box19941_15_gram152_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram153_run0 :=
  box19941_15_gram153_run0_eq

def box19941_15_gram153 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram153_checked : box19941_15_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram152_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram153_run (by decide +kernel)

private def box19941_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram152_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b251))).map Grid.toRows)
private def box19941_15_gram154_run0 : Option (Grid 12) := box19941_15_gram154_run0Rows.map Grid.ofRows
private theorem box19941_15_gram154_run0_eq : (box19941_15_gram152_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b251)) = box19941_15_gram154_run0 := by decide +kernel

private theorem box19941_15_gram154_run : box19941_15_gram152_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b251) = box19941_15_gram154_run0 :=
  box19941_15_gram154_run0_eq

def box19941_15_gram154 : Tree 12 := .close 4 0x21b3b25353b1b251
private theorem box19941_15_gram154_checked : box19941_15_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram152_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram154_run (by decide +kernel)

def box19941_15_gram152 : Tree 12 := .split 0 0x0 1 11 (56386349537030) box19941_15_gram153 box19941_15_gram154
private theorem box19941_15_gram152_checked : box19941_15_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram151_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram152_run box19941_15_gram152_left_eq box19941_15_gram152_right_eq box19941_15_gram153_checked box19941_15_gram154_checked

private def box19941_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram151_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_15_gram155_run0 : Option (Grid 12) := box19941_15_gram155_run0Rows.map Grid.ofRows
private theorem box19941_15_gram155_run0_eq : (box19941_15_gram151_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_15_gram155_run0 := by decide +kernel

private theorem box19941_15_gram155_run : box19941_15_gram151_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_15_gram155_run0 :=
  box19941_15_gram155_run0_eq

def box19941_15_gram155 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_15_gram155_checked : box19941_15_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram151_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram155_run (by decide +kernel)

def box19941_15_gram151 : Tree 12 := .split 0 0x0 3 11 (-95386245767978) box19941_15_gram152 box19941_15_gram155
private theorem box19941_15_gram151_checked : box19941_15_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram150_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram151_run box19941_15_gram151_left_eq box19941_15_gram151_right_eq box19941_15_gram152_checked box19941_15_gram155_checked

private def box19941_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram150_right.bind (run row19941Orientation.signs 15 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a47430405143b5a1b474b154b1))).map Grid.toRows)
private def box19941_15_gram156_run0 : Option (Grid 12) := box19941_15_gram156_run0Rows.map Grid.ofRows
private theorem box19941_15_gram156_run0_eq : (box19941_15_gram150_right.bind (run row19941Orientation.signs 15 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a47430405143b5a1b474b154b1)) = box19941_15_gram156_run0 := by decide +kernel

private theorem box19941_15_gram156_run : box19941_15_gram150_right.bind (run row19941Orientation.signs 15 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a47430405143b5a1b474b154b1) = box19941_15_gram156_run0 :=
  box19941_15_gram156_run0_eq

def box19941_15_gram156 : Tree 12 := .close 15 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a47430405143b5a1b474b154b1
private theorem box19941_15_gram156_checked : box19941_15_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram150_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram156_run (by decide +kernel)

def box19941_15_gram150 : Tree 12 := .split 1 0xb051 4 11 (91084123580941) box19941_15_gram151 box19941_15_gram156
private theorem box19941_15_gram150_checked : box19941_15_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram148_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram150_run box19941_15_gram150_left_eq box19941_15_gram150_right_eq box19941_15_gram151_checked box19941_15_gram156_checked

def box19941_15_gram148 : Tree 12 := .split 0 0x0 1 11 (44820424855727) box19941_15_gram149 box19941_15_gram150
private theorem box19941_15_gram148_checked : box19941_15_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram148_run box19941_15_gram148_left_eq box19941_15_gram148_right_eq box19941_15_gram149_checked box19941_15_gram150_checked

private def box19941_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram147_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_15_gram157_run0 : Option (Grid 12) := box19941_15_gram157_run0Rows.map Grid.ofRows
private theorem box19941_15_gram157_run0_eq : (box19941_15_gram147_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_15_gram157_run0 := by decide +kernel

private theorem box19941_15_gram157_run : box19941_15_gram147_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_15_gram157_run0 :=
  box19941_15_gram157_run0_eq

def box19941_15_gram157 : Tree 12 := .close 2 0xb352b231
private theorem box19941_15_gram157_checked : box19941_15_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram147_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram157_run (by decide +kernel)

def box19941_15_gram147 : Tree 12 := .split 0 0x0 3 11 (-68566874067010) box19941_15_gram148 box19941_15_gram157
private theorem box19941_15_gram147_checked : box19941_15_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram139_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram147_run box19941_15_gram147_left_eq box19941_15_gram147_right_eq box19941_15_gram148_checked box19941_15_gram157_checked

def box19941_15_gram139 : Tree 12 := .split 0 0x0 4 11 (67952274218334) box19941_15_gram140 box19941_15_gram147
private theorem box19941_15_gram139_checked : box19941_15_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram138_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram139_run box19941_15_gram139_left_eq box19941_15_gram139_right_eq box19941_15_gram140_checked box19941_15_gram147_checked

private theorem box19941_15_gram158_run : box19941_15_gram138_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram138_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram138_right

private def box19941_15_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram138_right 0 0 3 11 (-67952274218334) false).map Grid.toRows)
private def box19941_15_gram158_left : Option (Grid 12) := box19941_15_gram158_leftRows.map Grid.ofRows
private theorem box19941_15_gram158_left_eq : splitChild? row19941Orientation.signs box19941_15_gram138_right 0 0 3 11 (-67952274218334) false = box19941_15_gram158_left := by decide +kernel

private def box19941_15_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram138_right 0 0 3 11 (-67952274218334) true).map Grid.toRows)
private def box19941_15_gram158_right : Option (Grid 12) := box19941_15_gram158_rightRows.map Grid.ofRows
private theorem box19941_15_gram158_right_eq : splitChild? row19941Orientation.signs box19941_15_gram138_right 0 0 3 11 (-67952274218334) true = box19941_15_gram158_right := by decide +kernel

private theorem box19941_15_gram159_run : box19941_15_gram158_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram158_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram158_left

private def box19941_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram158_left 0 0 4 11 (67952274218334) false).map Grid.toRows)
private def box19941_15_gram159_left : Option (Grid 12) := box19941_15_gram159_leftRows.map Grid.ofRows
private theorem box19941_15_gram159_left_eq : splitChild? row19941Orientation.signs box19941_15_gram158_left 0 0 4 11 (67952274218334) false = box19941_15_gram159_left := by decide +kernel

private def box19941_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram158_left 0 0 4 11 (67952274218334) true).map Grid.toRows)
private def box19941_15_gram159_right : Option (Grid 12) := box19941_15_gram159_rightRows.map Grid.ofRows
private theorem box19941_15_gram159_right_eq : splitChild? row19941Orientation.signs box19941_15_gram158_left 0 0 4 11 (67952274218334) true = box19941_15_gram159_right := by decide +kernel

private theorem box19941_15_gram160_run : box19941_15_gram159_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram159_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram159_left

private def box19941_15_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram159_left 0 0 1 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram160_left : Option (Grid 12) := box19941_15_gram160_leftRows.map Grid.ofRows
private theorem box19941_15_gram160_left_eq : splitChild? row19941Orientation.signs box19941_15_gram159_left 0 0 1 11 (91084123580941) false = box19941_15_gram160_left := by decide +kernel

private def box19941_15_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram159_left 0 0 1 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram160_right : Option (Grid 12) := box19941_15_gram160_rightRows.map Grid.ofRows
private theorem box19941_15_gram160_right_eq : splitChild? row19941Orientation.signs box19941_15_gram159_left 0 0 1 11 (91084123580941) true = box19941_15_gram160_right := by decide +kernel

private def box19941_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram160_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_15_gram161_run0 : Option (Grid 12) := box19941_15_gram161_run0Rows.map Grid.ofRows
private theorem box19941_15_gram161_run0_eq : (box19941_15_gram160_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_15_gram161_run0 := by decide +kernel

private theorem box19941_15_gram161_run : box19941_15_gram160_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_15_gram161_run0 :=
  box19941_15_gram161_run0_eq

private def box19941_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram161_run0 0 0 3 11 (-91084123580941) false).map Grid.toRows)
private def box19941_15_gram161_left : Option (Grid 12) := box19941_15_gram161_leftRows.map Grid.ofRows
private theorem box19941_15_gram161_left_eq : splitChild? row19941Orientation.signs box19941_15_gram161_run0 0 0 3 11 (-91084123580941) false = box19941_15_gram161_left := by decide +kernel

private def box19941_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram161_run0 0 0 3 11 (-91084123580941) true).map Grid.toRows)
private def box19941_15_gram161_right : Option (Grid 12) := box19941_15_gram161_rightRows.map Grid.ofRows
private theorem box19941_15_gram161_right_eq : splitChild? row19941Orientation.signs box19941_15_gram161_run0 0 0 3 11 (-91084123580941) true = box19941_15_gram161_right := by decide +kernel

private theorem box19941_15_gram162_run : box19941_15_gram161_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram161_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram161_left

private def box19941_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram161_left 0 0 4 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram162_left : Option (Grid 12) := box19941_15_gram162_leftRows.map Grid.ofRows
private theorem box19941_15_gram162_left_eq : splitChild? row19941Orientation.signs box19941_15_gram161_left 0 0 4 11 (44820424855727) false = box19941_15_gram162_left := by decide +kernel

private def box19941_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram161_left 0 0 4 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram162_right : Option (Grid 12) := box19941_15_gram162_rightRows.map Grid.ofRows
private theorem box19941_15_gram162_right_eq : splitChild? row19941Orientation.signs box19941_15_gram161_left 0 0 4 11 (44820424855727) true = box19941_15_gram162_right := by decide +kernel

private def box19941_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram162_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_15_gram163_run0 : Option (Grid 12) := box19941_15_gram163_run0Rows.map Grid.ofRows
private theorem box19941_15_gram163_run0_eq : (box19941_15_gram162_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_15_gram163_run0 := by decide +kernel

private theorem box19941_15_gram163_run : box19941_15_gram162_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_15_gram163_run0 :=
  box19941_15_gram163_run0_eq

private def box19941_15_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram163_run0 0 0 1 11 (79518198899637) false).map Grid.toRows)
private def box19941_15_gram163_left : Option (Grid 12) := box19941_15_gram163_leftRows.map Grid.ofRows
private theorem box19941_15_gram163_left_eq : splitChild? row19941Orientation.signs box19941_15_gram163_run0 0 0 1 11 (79518198899637) false = box19941_15_gram163_left := by decide +kernel

private def box19941_15_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram163_run0 0 0 1 11 (79518198899637) true).map Grid.toRows)
private def box19941_15_gram163_right : Option (Grid 12) := box19941_15_gram163_rightRows.map Grid.ofRows
private theorem box19941_15_gram163_right_eq : splitChild? row19941Orientation.signs box19941_15_gram163_run0 0 0 1 11 (79518198899637) true = box19941_15_gram163_right := by decide +kernel

private def box19941_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram163_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1))).map Grid.toRows)
private def box19941_15_gram164_run0 : Option (Grid 12) := box19941_15_gram164_run0Rows.map Grid.ofRows
private theorem box19941_15_gram164_run0_eq : (box19941_15_gram163_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1)) = box19941_15_gram164_run0 := by decide +kernel

private theorem box19941_15_gram164_run : box19941_15_gram163_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1) = box19941_15_gram164_run0 :=
  box19941_15_gram164_run0_eq

def box19941_15_gram164 : Tree 12 := .close 4 0xb45354b153b143b1
private theorem box19941_15_gram164_checked : box19941_15_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram163_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram164_run (by decide +kernel)

private def box19941_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram163_right.bind (run row19941Orientation.signs 32 0xa632a351534163b0b6206320321054bab6a7a27621b5b754a5b3a2b372b37453b25353626052a6326032b051a341b0415041753172315031403121306320321021b5a2b3b253a25353626532a67165714351a34143b021306120321075baa2b521b5a5b4a1b4b25354b1b251b051b731))).map Grid.toRows)
private def box19941_15_gram165_run0 : Option (Grid 12) := box19941_15_gram165_run0Rows.map Grid.ofRows
private theorem box19941_15_gram165_run0_eq : (box19941_15_gram163_right.bind (run row19941Orientation.signs 32 0xa632a351534163b0b6206320321054bab6a7a27621b5b754a5b3a2b372b37453b25353626052a6326032b051a341b0415041753172315031403121306320321021b5a2b3b253a25353626532a67165714351a34143b021306120321075baa2b521b5a5b4a1b4b25354b1b251b051b731)) = box19941_15_gram165_run0 := by decide +kernel

private def box19941_15_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram165_run0.bind (run row19941Orientation.signs 24 0xa632a351534163b0b6206320321054bab6a7a27621b5b754a5b3a2b372b37453b25353626052a6326032b051a341b041))).map Grid.toRows)
private def box19941_15_gram165_run32 : Option (Grid 12) := box19941_15_gram165_run32Rows.map Grid.ofRows
private theorem box19941_15_gram165_run32_eq : (box19941_15_gram165_run0.bind (run row19941Orientation.signs 24 0xa632a351534163b0b6206320321054bab6a7a27621b5b754a5b3a2b372b37453b25353626052a6326032b051a341b041)) = box19941_15_gram165_run32 := by decide +kernel

private theorem box19941_15_gram165_run : box19941_15_gram163_right.bind (run row19941Orientation.signs 56 0xa632a351534163b0b6206320321054bab6a7a27621b5b754a5b3a2b372b37453b25353626052a6326032b051a341b0415041753172315031403121306320321021b5a2b3b253a25353626532a67165714351a34143b021306120321075baa2b521b5a5b4a1b4b25354b1b251b051b731) = box19941_15_gram165_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0xa632a351534163b0b6206320321054bab6a7a27621b5b754a5b3a2b372b37453b25353626052a6326032b051a341b0415041753172315031403121306320321021b5a2b3b253a25353626532a67165714351a34143b021306120321075baa2b521b5a5b4a1b4b25354b1b251b051b731 box19941_15_gram165_run0_eq (box19941_15_gram165_run32_eq)

def box19941_15_gram165 : Tree 12 := .close 56 0xa632a351534163b0b6206320321054bab6a7a27621b5b754a5b3a2b372b37453b25353626052a6326032b051a341b0415041753172315031403121306320321021b5a2b3b253a25353626532a67165714351a34143b021306120321075baa2b521b5a5b4a1b4b25354b1b251b051b731
private theorem box19941_15_gram165_checked : box19941_15_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram163_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram165_run (by decide +kernel)

def box19941_15_gram163 : Tree 12 := .split 1 0x43ba 1 11 (79518198899637) box19941_15_gram164 box19941_15_gram165
private theorem box19941_15_gram163_checked : box19941_15_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram163_run box19941_15_gram163_left_eq box19941_15_gram163_right_eq box19941_15_gram164_checked box19941_15_gram165_checked

private def box19941_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram162_right.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1))).map Grid.toRows)
private def box19941_15_gram166_run0 : Option (Grid 12) := box19941_15_gram166_run0Rows.map Grid.ofRows
private theorem box19941_15_gram166_run0_eq : (box19941_15_gram162_right.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1)) = box19941_15_gram166_run0 := by decide +kernel

private theorem box19941_15_gram166_run : box19941_15_gram162_right.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1) = box19941_15_gram166_run0 :=
  box19941_15_gram166_run0_eq

private def box19941_15_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram166_run0 0 0 1 11 (79518198899637) false).map Grid.toRows)
private def box19941_15_gram166_left : Option (Grid 12) := box19941_15_gram166_leftRows.map Grid.ofRows
private theorem box19941_15_gram166_left_eq : splitChild? row19941Orientation.signs box19941_15_gram166_run0 0 0 1 11 (79518198899637) false = box19941_15_gram166_left := by decide +kernel

private def box19941_15_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram166_run0 0 0 1 11 (79518198899637) true).map Grid.toRows)
private def box19941_15_gram166_right : Option (Grid 12) := box19941_15_gram166_rightRows.map Grid.ofRows
private theorem box19941_15_gram166_right_eq : splitChild? row19941Orientation.signs box19941_15_gram166_run0 0 0 1 11 (79518198899637) true = box19941_15_gram166_right := by decide +kernel

private def box19941_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram166_left.bind (run row19941Orientation.signs 7 0x312021b3b253215353b1b251b341))).map Grid.toRows)
private def box19941_15_gram167_run0 : Option (Grid 12) := box19941_15_gram167_run0Rows.map Grid.ofRows
private theorem box19941_15_gram167_run0_eq : (box19941_15_gram166_left.bind (run row19941Orientation.signs 7 0x312021b3b253215353b1b251b341)) = box19941_15_gram167_run0 := by decide +kernel

private theorem box19941_15_gram167_run : box19941_15_gram166_left.bind (run row19941Orientation.signs 7 0x312021b3b253215353b1b251b341) = box19941_15_gram167_run0 :=
  box19941_15_gram167_run0_eq

def box19941_15_gram167 : Tree 12 := .close 7 0x312021b3b253215353b1b251b341
private theorem box19941_15_gram167_checked : box19941_15_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram166_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram167_run (by decide +kernel)

private def box19941_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram166_right.bind (run row19941Orientation.signs 28 0xa362a63263203210a3b521b5a5b3a2b3a653b253a25353626052a34150212130321021b5b2535362653221306320321021b5a1b4b253b251))).map Grid.toRows)
private def box19941_15_gram168_run0 : Option (Grid 12) := box19941_15_gram168_run0Rows.map Grid.ofRows
private theorem box19941_15_gram168_run0_eq : (box19941_15_gram166_right.bind (run row19941Orientation.signs 28 0xa362a63263203210a3b521b5a5b3a2b3a653b253a25353626052a34150212130321021b5b2535362653221306320321021b5a1b4b253b251)) = box19941_15_gram168_run0 := by decide +kernel

private theorem box19941_15_gram168_run : box19941_15_gram166_right.bind (run row19941Orientation.signs 28 0xa362a63263203210a3b521b5a5b3a2b3a653b253a25353626052a34150212130321021b5b2535362653221306320321021b5a1b4b253b251) = box19941_15_gram168_run0 :=
  box19941_15_gram168_run0_eq

def box19941_15_gram168 : Tree 12 := .close 28 0xa362a63263203210a3b521b5a5b3a2b3a653b253a25353626052a34150212130321021b5b2535362653221306320321021b5a1b4b253b251
private theorem box19941_15_gram168_checked : box19941_15_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram166_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram168_run (by decide +kernel)

def box19941_15_gram166 : Tree 12 := .split 4 0x4351a2b5a5b454b1 1 11 (79518198899637) box19941_15_gram167 box19941_15_gram168
private theorem box19941_15_gram166_checked : box19941_15_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram162_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram166_run box19941_15_gram166_left_eq box19941_15_gram166_right_eq box19941_15_gram167_checked box19941_15_gram168_checked

def box19941_15_gram162 : Tree 12 := .split 0 0x0 4 11 (44820424855727) box19941_15_gram163 box19941_15_gram166
private theorem box19941_15_gram162_checked : box19941_15_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram161_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram162_run box19941_15_gram162_left_eq box19941_15_gram162_right_eq box19941_15_gram163_checked box19941_15_gram166_checked

private def box19941_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram161_right.bind (run row19941Orientation.signs 3 0x21b3b253b231))).map Grid.toRows)
private def box19941_15_gram169_run0 : Option (Grid 12) := box19941_15_gram169_run0Rows.map Grid.ofRows
private theorem box19941_15_gram169_run0_eq : (box19941_15_gram161_right.bind (run row19941Orientation.signs 3 0x21b3b253b231)) = box19941_15_gram169_run0 := by decide +kernel

private theorem box19941_15_gram169_run : box19941_15_gram161_right.bind (run row19941Orientation.signs 3 0x21b3b253b231) = box19941_15_gram169_run0 :=
  box19941_15_gram169_run0_eq

def box19941_15_gram169 : Tree 12 := .close 3 0x21b3b253b231
private theorem box19941_15_gram169_checked : box19941_15_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram161_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram169_run (by decide +kernel)

def box19941_15_gram161 : Tree 12 := .split 1 0xb251 3 11 (-91084123580941) box19941_15_gram162 box19941_15_gram169
private theorem box19941_15_gram161_checked : box19941_15_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram160_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram161_run box19941_15_gram161_left_eq box19941_15_gram161_right_eq box19941_15_gram162_checked box19941_15_gram169_checked

private def box19941_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram160_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_15_gram170_run0 : Option (Grid 12) := box19941_15_gram170_run0Rows.map Grid.ofRows
private theorem box19941_15_gram170_run0_eq : (box19941_15_gram160_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051)) = box19941_15_gram170_run0 := by decide +kernel

private theorem box19941_15_gram170_run : box19941_15_gram160_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051) = box19941_15_gram170_run0 :=
  box19941_15_gram170_run0_eq

private def box19941_15_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram170_run0 0 0 3 11 (-91084123580941) false).map Grid.toRows)
private def box19941_15_gram170_left : Option (Grid 12) := box19941_15_gram170_leftRows.map Grid.ofRows
private theorem box19941_15_gram170_left_eq : splitChild? row19941Orientation.signs box19941_15_gram170_run0 0 0 3 11 (-91084123580941) false = box19941_15_gram170_left := by decide +kernel

private def box19941_15_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram170_run0 0 0 3 11 (-91084123580941) true).map Grid.toRows)
private def box19941_15_gram170_right : Option (Grid 12) := box19941_15_gram170_rightRows.map Grid.ofRows
private theorem box19941_15_gram170_right_eq : splitChild? row19941Orientation.signs box19941_15_gram170_run0 0 0 3 11 (-91084123580941) true = box19941_15_gram170_right := by decide +kernel

private def box19941_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram170_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_15_gram171_run0 : Option (Grid 12) := box19941_15_gram171_run0Rows.map Grid.ofRows
private theorem box19941_15_gram171_run0_eq : (box19941_15_gram170_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_15_gram171_run0 := by decide +kernel

private theorem box19941_15_gram171_run : box19941_15_gram170_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_15_gram171_run0 :=
  box19941_15_gram171_run0_eq

private def box19941_15_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram171_run0 0 0 4 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram171_left : Option (Grid 12) := box19941_15_gram171_leftRows.map Grid.ofRows
private theorem box19941_15_gram171_left_eq : splitChild? row19941Orientation.signs box19941_15_gram171_run0 0 0 4 11 (44820424855727) false = box19941_15_gram171_left := by decide +kernel

private def box19941_15_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram171_run0 0 0 4 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram171_right : Option (Grid 12) := box19941_15_gram171_rightRows.map Grid.ofRows
private theorem box19941_15_gram171_right_eq : splitChild? row19941Orientation.signs box19941_15_gram171_run0 0 0 4 11 (44820424855727) true = box19941_15_gram171_right := by decide +kernel

private def box19941_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram171_left.bind (run row19941Orientation.signs 32 0xb2a3a263b253536263b0321021b5b05465a3b2a3a263a6535062653263b060b4b6546532b620637560b4653264b0b680b6a76375869480a36052a6326532a03184b064b0a130b6a7637550b4a0b3a253a6326532a630632075baa054a8b3a5b3b7a3a04360526532a341b041a041504140316520a2b3a25360524351a3415041a531403143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_15_gram172_run0 : Option (Grid 12) := box19941_15_gram172_run0Rows.map Grid.ofRows
private theorem box19941_15_gram172_run0_eq : (box19941_15_gram171_left.bind (run row19941Orientation.signs 32 0xb2a3a263b253536263b0321021b5b05465a3b2a3a263a6535062653263b060b4b6546532b620637560b4653264b0b680b6a76375869480a36052a6326532a03184b064b0a130b6a7637550b4a0b3a253a6326532a630632075baa054a8b3a5b3b7a3a04360526532a341b041a041504140316520a2b3a25360524351a3415041a531403143baa5b4a1b454b1)) = box19941_15_gram172_run0 := by decide +kernel

private def box19941_15_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram172_run0.bind (run row19941Orientation.signs 32 0xb2a3a263b253536263b0321021b5b05465a3b2a3a263a6535062653263b060b4b6546532b620637560b4653264b0b680b6a76375869480a36052a6326532a03184b064b0a130b6a7637550b4))).map Grid.toRows)
private def box19941_15_gram172_run32 : Option (Grid 12) := box19941_15_gram172_run32Rows.map Grid.ofRows
private theorem box19941_15_gram172_run32_eq : (box19941_15_gram172_run0.bind (run row19941Orientation.signs 32 0xb2a3a263b253536263b0321021b5b05465a3b2a3a263a6535062653263b060b4b6546532b620637560b4653264b0b680b6a76375869480a36052a6326532a03184b064b0a130b6a7637550b4)) = box19941_15_gram172_run32 := by decide +kernel

private def box19941_15_gram172_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram172_run32.bind (run row19941Orientation.signs 6 0xb2a3a263b253536263b03210))).map Grid.toRows)
private def box19941_15_gram172_run64 : Option (Grid 12) := box19941_15_gram172_run64Rows.map Grid.ofRows
private theorem box19941_15_gram172_run64_eq : (box19941_15_gram172_run32.bind (run row19941Orientation.signs 6 0xb2a3a263b253536263b03210)) = box19941_15_gram172_run64 := by decide +kernel

private theorem box19941_15_gram172_run : box19941_15_gram171_left.bind (run row19941Orientation.signs 70 0xb2a3a263b253536263b0321021b5b05465a3b2a3a263a6535062653263b060b4b6546532b620637560b4653264b0b680b6a76375869480a36052a6326532a03184b064b0a130b6a7637550b4a0b3a253a6326532a630632075baa054a8b3a5b3b7a3a04360526532a341b041a041504140316520a2b3a25360524351a3415041a531403143baa5b4a1b454b1) = box19941_15_gram172_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0xb2a3a263b253536263b0321021b5b05465a3b2a3a263a6535062653263b060b4b6546532b620637560b4653264b0b680b6a76375869480a36052a6326532a03184b064b0a130b6a7637550b4a0b3a253a6326532a630632075baa054a8b3a5b3b7a3a04360526532a341b041a041504140316520a2b3a25360524351a3415041a531403143baa5b4a1b454b1 box19941_15_gram172_run0_eq (run_from_eq row19941Orientation.signs 32 6 0xb2a3a263b253536263b0321021b5b05465a3b2a3a263a6535062653263b060b4b6546532b620637560b4653264b0b680b6a76375869480a36052a6326532a03184b064b0a130b6a7637550b4 box19941_15_gram172_run32_eq (box19941_15_gram172_run64_eq))

def box19941_15_gram172 : Tree 12 := .close 70 0xb2a3a263b253536263b0321021b5b05465a3b2a3a263a6535062653263b060b4b6546532b620637560b4653264b0b680b6a76375869480a36052a6326532a03184b064b0a130b6a7637550b4a0b3a253a6326532a630632075baa054a8b3a5b3b7a3a04360526532a341b041a041504140316520a2b3a25360524351a3415041a531403143baa5b4a1b454b1
private theorem box19941_15_gram172_checked : box19941_15_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram171_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram172_run (by decide +kernel)

private def box19941_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram171_right.bind (run row19941Orientation.signs 9 0xb07370b4b07370b4a5b3403174ba43baa5b4))).map Grid.toRows)
private def box19941_15_gram173_run0 : Option (Grid 12) := box19941_15_gram173_run0Rows.map Grid.ofRows
private theorem box19941_15_gram173_run0_eq : (box19941_15_gram171_right.bind (run row19941Orientation.signs 9 0xb07370b4b07370b4a5b3403174ba43baa5b4)) = box19941_15_gram173_run0 := by decide +kernel

private theorem box19941_15_gram173_run : box19941_15_gram171_right.bind (run row19941Orientation.signs 9 0xb07370b4b07370b4a5b3403174ba43baa5b4) = box19941_15_gram173_run0 :=
  box19941_15_gram173_run0_eq

private def box19941_15_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram173_run0 0 0 1 11 (102650048262244) false).map Grid.toRows)
private def box19941_15_gram173_left : Option (Grid 12) := box19941_15_gram173_leftRows.map Grid.ofRows
private theorem box19941_15_gram173_left_eq : splitChild? row19941Orientation.signs box19941_15_gram173_run0 0 0 1 11 (102650048262244) false = box19941_15_gram173_left := by decide +kernel

private def box19941_15_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram173_run0 0 0 1 11 (102650048262244) true).map Grid.toRows)
private def box19941_15_gram173_right : Option (Grid 12) := box19941_15_gram173_rightRows.map Grid.ofRows
private theorem box19941_15_gram173_right_eq : splitChild? row19941Orientation.signs box19941_15_gram173_run0 0 0 1 11 (102650048262244) true = box19941_15_gram173_right := by decide +kernel

private def box19941_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram173_left.bind (run row19941Orientation.signs 32 0xa65365322130632032106052653250b1b07370b3b073b73021306320321021b570b4b073b2536052a341b730321074ba70b44351b73074baa5b4a1b470b454b150b1b051b731))).map Grid.toRows)
private def box19941_15_gram174_run0 : Option (Grid 12) := box19941_15_gram174_run0Rows.map Grid.ofRows
private theorem box19941_15_gram174_run0_eq : (box19941_15_gram173_left.bind (run row19941Orientation.signs 32 0xa65365322130632032106052653250b1b07370b3b073b73021306320321021b570b4b073b2536052a341b730321074ba70b44351b73074baa5b4a1b470b454b150b1b051b731)) = box19941_15_gram174_run0 := by decide +kernel

private def box19941_15_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram174_run0.bind (run row19941Orientation.signs 3 0xa65365322130))).map Grid.toRows)
private def box19941_15_gram174_run32 : Option (Grid 12) := box19941_15_gram174_run32Rows.map Grid.ofRows
private theorem box19941_15_gram174_run32_eq : (box19941_15_gram174_run0.bind (run row19941Orientation.signs 3 0xa65365322130)) = box19941_15_gram174_run32 := by decide +kernel

private theorem box19941_15_gram174_run : box19941_15_gram173_left.bind (run row19941Orientation.signs 35 0xa65365322130632032106052653250b1b07370b3b073b73021306320321021b570b4b073b2536052a341b730321074ba70b44351b73074baa5b4a1b470b454b150b1b051b731) = box19941_15_gram174_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xa65365322130632032106052653250b1b07370b3b073b73021306320321021b570b4b073b2536052a341b730321074ba70b44351b73074baa5b4a1b470b454b150b1b051b731 box19941_15_gram174_run0_eq (box19941_15_gram174_run32_eq)

private def box19941_15_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram174_run32 0 0 3 11 (-102650048262245) false).map Grid.toRows)
private def box19941_15_gram174_left : Option (Grid 12) := box19941_15_gram174_leftRows.map Grid.ofRows
private theorem box19941_15_gram174_left_eq : splitChild? row19941Orientation.signs box19941_15_gram174_run32 0 0 3 11 (-102650048262245) false = box19941_15_gram174_left := by decide +kernel

private def box19941_15_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram174_run32 0 0 3 11 (-102650048262245) true).map Grid.toRows)
private def box19941_15_gram174_right : Option (Grid 12) := box19941_15_gram174_rightRows.map Grid.ofRows
private theorem box19941_15_gram174_right_eq : splitChild? row19941Orientation.signs box19941_15_gram174_run32 0 0 3 11 (-102650048262245) true = box19941_15_gram174_right := by decide +kernel

private def box19941_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram174_left.bind (run row19941Orientation.signs 32 0x631061bab654a6b360b3b6a361526052b632653264b063b060b3b632b6806320321021b58694b25360526532b25184b064b0213063203210b6a721b58073b253605250b1b671612087b3b073b731))).map Grid.toRows)
private def box19941_15_gram175_run0 : Option (Grid 12) := box19941_15_gram175_run0Rows.map Grid.ofRows
private theorem box19941_15_gram175_run0_eq : (box19941_15_gram174_left.bind (run row19941Orientation.signs 32 0x631061bab654a6b360b3b6a361526052b632653264b063b060b3b632b6806320321021b58694b25360526532b25184b064b0213063203210b6a721b58073b253605250b1b671612087b3b073b731)) = box19941_15_gram175_run0 := by decide +kernel

private def box19941_15_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram175_run0.bind (run row19941Orientation.signs 7 0x631061bab654a6b360b3b6a36152))).map Grid.toRows)
private def box19941_15_gram175_run32 : Option (Grid 12) := box19941_15_gram175_run32Rows.map Grid.ofRows
private theorem box19941_15_gram175_run32_eq : (box19941_15_gram175_run0.bind (run row19941Orientation.signs 7 0x631061bab654a6b360b3b6a36152)) = box19941_15_gram175_run32 := by decide +kernel

private theorem box19941_15_gram175_run : box19941_15_gram174_left.bind (run row19941Orientation.signs 39 0x631061bab654a6b360b3b6a361526052b632653264b063b060b3b632b6806320321021b58694b25360526532b25184b064b0213063203210b6a721b58073b253605250b1b671612087b3b073b731) = box19941_15_gram175_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x631061bab654a6b360b3b6a361526052b632653264b063b060b3b632b6806320321021b58694b25360526532b25184b064b0213063203210b6a721b58073b253605250b1b671612087b3b073b731 box19941_15_gram175_run0_eq (box19941_15_gram175_run32_eq)

def box19941_15_gram175 : Tree 12 := .close 39 0x631061bab654a6b360b3b6a361526052b632653264b063b060b3b632b6806320321021b58694b25360526532b25184b064b0213063203210b6a721b58073b253605250b1b671612087b3b073b731
private theorem box19941_15_gram175_checked : box19941_15_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram174_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram175_run (by decide +kernel)

private def box19941_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram174_right.bind (run row19941Orientation.signs 24 0x32a6a27663b5a6756375a5b3a2b3b653b2535362b632a6326532b67163206120321075bab6a721b5a5b3a2b3b253b730))).map Grid.toRows)
private def box19941_15_gram176_run0 : Option (Grid 12) := box19941_15_gram176_run0Rows.map Grid.ofRows
private theorem box19941_15_gram176_run0_eq : (box19941_15_gram174_right.bind (run row19941Orientation.signs 24 0x32a6a27663b5a6756375a5b3a2b3b653b2535362b632a6326532b67163206120321075bab6a721b5a5b3a2b3b253b730)) = box19941_15_gram176_run0 := by decide +kernel

private theorem box19941_15_gram176_run : box19941_15_gram174_right.bind (run row19941Orientation.signs 24 0x32a6a27663b5a6756375a5b3a2b3b653b2535362b632a6326532b67163206120321075bab6a721b5a5b3a2b3b253b730) = box19941_15_gram176_run0 :=
  box19941_15_gram176_run0_eq

def box19941_15_gram176 : Tree 12 := .close 24 0x32a6a27663b5a6756375a5b3a2b3b653b2535362b632a6326532b67163206120321075bab6a721b5a5b3a2b3b253b730
private theorem box19941_15_gram176_checked : box19941_15_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram174_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram176_run (by decide +kernel)

def box19941_15_gram174 : Tree 12 := .split 35 0xa65365322130632032106052653250b1b07370b3b073b73021306320321021b570b4b073b2536052a341b730321074ba70b44351b73074baa5b4a1b470b454b150b1b051b731 3 11 (-102650048262245) box19941_15_gram175 box19941_15_gram176
private theorem box19941_15_gram174_checked : box19941_15_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram173_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram174_run box19941_15_gram174_left_eq box19941_15_gram174_right_eq box19941_15_gram175_checked box19941_15_gram176_checked

private def box19941_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram173_right.bind (run row19941Orientation.signs 23 0x64b0b6a7a6536152653263206052653250b16320b0736052a34170814351a0515041a1b487b381b354b1b051b731))).map Grid.toRows)
private def box19941_15_gram177_run0 : Option (Grid 12) := box19941_15_gram177_run0Rows.map Grid.ofRows
private theorem box19941_15_gram177_run0_eq : (box19941_15_gram173_right.bind (run row19941Orientation.signs 23 0x64b0b6a7a6536152653263206052653250b16320b0736052a34170814351a0515041a1b487b381b354b1b051b731)) = box19941_15_gram177_run0 := by decide +kernel

private theorem box19941_15_gram177_run : box19941_15_gram173_right.bind (run row19941Orientation.signs 23 0x64b0b6a7a6536152653263206052653250b16320b0736052a34170814351a0515041a1b487b381b354b1b051b731) = box19941_15_gram177_run0 :=
  box19941_15_gram177_run0_eq

private def box19941_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram177_run0 0 0 3 11 (-102650048262245) false).map Grid.toRows)
private def box19941_15_gram177_left : Option (Grid 12) := box19941_15_gram177_leftRows.map Grid.ofRows
private theorem box19941_15_gram177_left_eq : splitChild? row19941Orientation.signs box19941_15_gram177_run0 0 0 3 11 (-102650048262245) false = box19941_15_gram177_left := by decide +kernel

private def box19941_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram177_run0 0 0 3 11 (-102650048262245) true).map Grid.toRows)
private def box19941_15_gram177_right : Option (Grid 12) := box19941_15_gram177_rightRows.map Grid.ofRows
private theorem box19941_15_gram177_right_eq : splitChild? row19941Orientation.signs box19941_15_gram177_run0 0 0 3 11 (-102650048262245) true = box19941_15_gram177_right := by decide +kernel

private def box19941_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram177_left.bind (run row19941Orientation.signs 22 0xba31a360a076a675637575b460b4a5b3a0b370b3a65374536052b632653263b153b143b150b1b731b631b031))).map Grid.toRows)
private def box19941_15_gram178_run0 : Option (Grid 12) := box19941_15_gram178_run0Rows.map Grid.ofRows
private theorem box19941_15_gram178_run0_eq : (box19941_15_gram177_left.bind (run row19941Orientation.signs 22 0xba31a360a076a675637575b460b4a5b3a0b370b3a65374536052b632653263b153b143b150b1b731b631b031)) = box19941_15_gram178_run0 := by decide +kernel

private theorem box19941_15_gram178_run : box19941_15_gram177_left.bind (run row19941Orientation.signs 22 0xba31a360a076a675637575b460b4a5b3a0b370b3a65374536052b632653263b153b143b150b1b731b631b031) = box19941_15_gram178_run0 :=
  box19941_15_gram178_run0_eq

def box19941_15_gram178 : Tree 12 := .close 22 0xba31a360a076a675637575b460b4a5b3a0b370b3a65374536052b632653263b153b143b150b1b731b631b031
private theorem box19941_15_gram178_checked : box19941_15_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram177_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram178_run (by decide +kernel)

private def box19941_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram177_right.bind (run row19941Orientation.signs 21 0xa36263b0b6326320b6a760b46052a63250b1b6714031b7306320321043baa27621b5a2b372b3b073b253))).map Grid.toRows)
private def box19941_15_gram179_run0 : Option (Grid 12) := box19941_15_gram179_run0Rows.map Grid.ofRows
private theorem box19941_15_gram179_run0_eq : (box19941_15_gram177_right.bind (run row19941Orientation.signs 21 0xa36263b0b6326320b6a760b46052a63250b1b6714031b7306320321043baa27621b5a2b372b3b073b253)) = box19941_15_gram179_run0 := by decide +kernel

private theorem box19941_15_gram179_run : box19941_15_gram177_right.bind (run row19941Orientation.signs 21 0xa36263b0b6326320b6a760b46052a63250b1b6714031b7306320321043baa27621b5a2b372b3b073b253) = box19941_15_gram179_run0 :=
  box19941_15_gram179_run0_eq

def box19941_15_gram179 : Tree 12 := .close 21 0xa36263b0b6326320b6a760b46052a63250b1b6714031b7306320321043baa27621b5a2b372b3b073b253
private theorem box19941_15_gram179_checked : box19941_15_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram177_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram179_run (by decide +kernel)

def box19941_15_gram177 : Tree 12 := .split 23 0x64b0b6a7a6536152653263206052653250b16320b0736052a34170814351a0515041a1b487b381b354b1b051b731 3 11 (-102650048262245) box19941_15_gram178 box19941_15_gram179
private theorem box19941_15_gram177_checked : box19941_15_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram173_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram177_run box19941_15_gram177_left_eq box19941_15_gram177_right_eq box19941_15_gram178_checked box19941_15_gram179_checked

def box19941_15_gram173 : Tree 12 := .split 9 0xb07370b4b07370b4a5b3403174ba43baa5b4 1 11 (102650048262244) box19941_15_gram174 box19941_15_gram177
private theorem box19941_15_gram173_checked : box19941_15_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram171_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram173_run box19941_15_gram173_left_eq box19941_15_gram173_right_eq box19941_15_gram174_checked box19941_15_gram177_checked

def box19941_15_gram171 : Tree 12 := .split 1 0xb731 4 11 (44820424855727) box19941_15_gram172 box19941_15_gram173
private theorem box19941_15_gram171_checked : box19941_15_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram170_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram171_run box19941_15_gram171_left_eq box19941_15_gram171_right_eq box19941_15_gram172_checked box19941_15_gram173_checked

private def box19941_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram170_right.bind (run row19941Orientation.signs 25 0xa263a25363a2a362a63263203210a27621b5a5b3a2b372b3a653b25353626052a5326532502121306320321021b5a2b3b253))).map Grid.toRows)
private def box19941_15_gram180_run0 : Option (Grid 12) := box19941_15_gram180_run0Rows.map Grid.ofRows
private theorem box19941_15_gram180_run0_eq : (box19941_15_gram170_right.bind (run row19941Orientation.signs 25 0xa263a25363a2a362a63263203210a27621b5a5b3a2b372b3a653b25353626052a5326532502121306320321021b5a2b3b253)) = box19941_15_gram180_run0 := by decide +kernel

private theorem box19941_15_gram180_run : box19941_15_gram170_right.bind (run row19941Orientation.signs 25 0xa263a25363a2a362a63263203210a27621b5a5b3a2b372b3a653b25353626052a5326532502121306320321021b5a2b3b253) = box19941_15_gram180_run0 :=
  box19941_15_gram180_run0_eq

def box19941_15_gram180 : Tree 12 := .close 25 0xa263a25363a2a362a63263203210a27621b5a5b3a2b372b3a653b25353626052a5326532502121306320321021b5a2b3b253
private theorem box19941_15_gram180_checked : box19941_15_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram170_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram180_run (by decide +kernel)

def box19941_15_gram170 : Tree 12 := .split 8 0xa3414351a2b5a1b4b25354b1b251b051 3 11 (-91084123580941) box19941_15_gram171 box19941_15_gram180
private theorem box19941_15_gram170_checked : box19941_15_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram160_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram170_run box19941_15_gram170_left_eq box19941_15_gram170_right_eq box19941_15_gram171_checked box19941_15_gram180_checked

def box19941_15_gram160 : Tree 12 := .split 0 0x0 1 11 (91084123580941) box19941_15_gram161 box19941_15_gram170
private theorem box19941_15_gram160_checked : box19941_15_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram159_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram160_run box19941_15_gram160_left_eq box19941_15_gram160_right_eq box19941_15_gram161_checked box19941_15_gram170_checked

private def box19941_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram159_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_15_gram181_run0 : Option (Grid 12) := box19941_15_gram181_run0Rows.map Grid.ofRows
private theorem box19941_15_gram181_run0_eq : (box19941_15_gram159_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_15_gram181_run0 := by decide +kernel

private theorem box19941_15_gram181_run : box19941_15_gram159_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_15_gram181_run0 :=
  box19941_15_gram181_run0_eq

private def box19941_15_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram181_run0 0 0 1 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram181_left : Option (Grid 12) := box19941_15_gram181_leftRows.map Grid.ofRows
private theorem box19941_15_gram181_left_eq : splitChild? row19941Orientation.signs box19941_15_gram181_run0 0 0 1 11 (91084123580941) false = box19941_15_gram181_left := by decide +kernel

private def box19941_15_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram181_run0 0 0 1 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram181_right : Option (Grid 12) := box19941_15_gram181_rightRows.map Grid.ofRows
private theorem box19941_15_gram181_right_eq : splitChild? row19941Orientation.signs box19941_15_gram181_run0 0 0 1 11 (91084123580941) true = box19941_15_gram181_right := by decide +kernel

private def box19941_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram181_left.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_15_gram182_run0 : Option (Grid 12) := box19941_15_gram182_run0Rows.map Grid.ofRows
private theorem box19941_15_gram182_run0_eq : (box19941_15_gram181_left.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_15_gram182_run0 := by decide +kernel

private theorem box19941_15_gram182_run : box19941_15_gram181_left.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_15_gram182_run0 :=
  box19941_15_gram182_run0_eq

private def box19941_15_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram182_run0 0 0 3 11 (-91084123580941) false).map Grid.toRows)
private def box19941_15_gram182_left : Option (Grid 12) := box19941_15_gram182_leftRows.map Grid.ofRows
private theorem box19941_15_gram182_left_eq : splitChild? row19941Orientation.signs box19941_15_gram182_run0 0 0 3 11 (-91084123580941) false = box19941_15_gram182_left := by decide +kernel

private def box19941_15_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram182_run0 0 0 3 11 (-91084123580941) true).map Grid.toRows)
private def box19941_15_gram182_right : Option (Grid 12) := box19941_15_gram182_rightRows.map Grid.ofRows
private theorem box19941_15_gram182_right_eq : splitChild? row19941Orientation.signs box19941_15_gram182_run0 0 0 3 11 (-91084123580941) true = box19941_15_gram182_right := by decide +kernel

private def box19941_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram182_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_15_gram183_run0 : Option (Grid 12) := box19941_15_gram183_run0Rows.map Grid.ofRows
private theorem box19941_15_gram183_run0_eq : (box19941_15_gram182_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_15_gram183_run0 := by decide +kernel

private theorem box19941_15_gram183_run : box19941_15_gram182_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_15_gram183_run0 :=
  box19941_15_gram183_run0_eq

private def box19941_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram183_run0 0 0 4 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram183_left : Option (Grid 12) := box19941_15_gram183_leftRows.map Grid.ofRows
private theorem box19941_15_gram183_left_eq : splitChild? row19941Orientation.signs box19941_15_gram183_run0 0 0 4 11 (91084123580941) false = box19941_15_gram183_left := by decide +kernel

private def box19941_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram183_run0 0 0 4 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram183_right : Option (Grid 12) := box19941_15_gram183_rightRows.map Grid.ofRows
private theorem box19941_15_gram183_right_eq : splitChild? row19941Orientation.signs box19941_15_gram183_run0 0 0 4 11 (91084123580941) true = box19941_15_gram183_right := by decide +kernel

private def box19941_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram183_left.bind (run row19941Orientation.signs 32 0x74bab74174ba71bab754b07374ba75b470b4b75475ba74bab75475ba74bab754b07375ba74ba70b4b75475ba74bab75475ba74bab75475ba74bab75475ba74bab75474bab75475baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_15_gram184_run0 : Option (Grid 12) := box19941_15_gram184_run0Rows.map Grid.ofRows
private theorem box19941_15_gram184_run0_eq : (box19941_15_gram183_left.bind (run row19941Orientation.signs 32 0x74bab74174ba71bab754b07374ba75b470b4b75475ba74bab75475ba74bab754b07375ba74ba70b4b75475ba74bab75475ba74bab75475ba74bab75475ba74bab75474bab75475baa5b4a1b474b154b1)) = box19941_15_gram184_run0 := by decide +kernel

private def box19941_15_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram184_run0.bind (run row19941Orientation.signs 8 0x74bab74174ba71bab754b07374ba75b4))).map Grid.toRows)
private def box19941_15_gram184_run32 : Option (Grid 12) := box19941_15_gram184_run32Rows.map Grid.ofRows
private theorem box19941_15_gram184_run32_eq : (box19941_15_gram184_run0.bind (run row19941Orientation.signs 8 0x74bab74174ba71bab754b07374ba75b4)) = box19941_15_gram184_run32 := by decide +kernel

private theorem box19941_15_gram184_run : box19941_15_gram183_left.bind (run row19941Orientation.signs 40 0x74bab74174ba71bab754b07374ba75b470b4b75475ba74bab75475ba74bab754b07375ba74ba70b4b75475ba74bab75475ba74bab75475ba74bab75475ba74bab75474bab75475baa5b4a1b474b154b1) = box19941_15_gram184_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x74bab74174ba71bab754b07374ba75b470b4b75475ba74bab75475ba74bab754b07375ba74ba70b4b75475ba74bab75475ba74bab75475ba74bab75475ba74bab75474bab75475baa5b4a1b474b154b1 box19941_15_gram184_run0_eq (box19941_15_gram184_run32_eq)

private def box19941_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram184_run32 0 0 1 11 (79518198899637) false).map Grid.toRows)
private def box19941_15_gram184_left : Option (Grid 12) := box19941_15_gram184_leftRows.map Grid.ofRows
private theorem box19941_15_gram184_left_eq : splitChild? row19941Orientation.signs box19941_15_gram184_run32 0 0 1 11 (79518198899637) false = box19941_15_gram184_left := by decide +kernel

private def box19941_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram184_run32 0 0 1 11 (79518198899637) true).map Grid.toRows)
private def box19941_15_gram184_right : Option (Grid 12) := box19941_15_gram184_rightRows.map Grid.ofRows
private theorem box19941_15_gram184_right_eq : splitChild? row19941Orientation.signs box19941_15_gram184_run32 0 0 1 11 (79518198899637) true = box19941_15_gram184_right := by decide +kernel

private def box19941_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram184_left.bind (run row19941Orientation.signs 4 0x105353b150b1b031))).map Grid.toRows)
private def box19941_15_gram185_run0 : Option (Grid 12) := box19941_15_gram185_run0Rows.map Grid.ofRows
private theorem box19941_15_gram185_run0_eq : (box19941_15_gram184_left.bind (run row19941Orientation.signs 4 0x105353b150b1b031)) = box19941_15_gram185_run0 := by decide +kernel

private theorem box19941_15_gram185_run : box19941_15_gram184_left.bind (run row19941Orientation.signs 4 0x105353b150b1b031) = box19941_15_gram185_run0 :=
  box19941_15_gram185_run0_eq

def box19941_15_gram185 : Tree 12 := .close 4 0x105353b150b1b031
private theorem box19941_15_gram185_checked : box19941_15_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram184_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram185_run (by decide +kernel)

private def box19941_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram184_right.bind (run row19941Orientation.signs 6 0xba71b74174ba71bab7a1b741))).map Grid.toRows)
private def box19941_15_gram186_run0 : Option (Grid 12) := box19941_15_gram186_run0Rows.map Grid.ofRows
private theorem box19941_15_gram186_run0_eq : (box19941_15_gram184_right.bind (run row19941Orientation.signs 6 0xba71b74174ba71bab7a1b741)) = box19941_15_gram186_run0 := by decide +kernel

private theorem box19941_15_gram186_run : box19941_15_gram184_right.bind (run row19941Orientation.signs 6 0xba71b74174ba71bab7a1b741) = box19941_15_gram186_run0 :=
  box19941_15_gram186_run0_eq

def box19941_15_gram186 : Tree 12 := .close 6 0xba71b74174ba71bab7a1b741
private theorem box19941_15_gram186_checked : box19941_15_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram184_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram186_run (by decide +kernel)

def box19941_15_gram184 : Tree 12 := .split 40 0x74bab74174ba71bab754b07374ba75b470b4b75475ba74bab75475ba74bab754b07375ba74ba70b4b75475ba74bab75475ba74bab75475ba74bab75475ba74bab75474bab75475baa5b4a1b474b154b1 1 11 (79518198899637) box19941_15_gram185 box19941_15_gram186
private theorem box19941_15_gram184_checked : box19941_15_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram183_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram184_run box19941_15_gram184_left_eq box19941_15_gram184_right_eq box19941_15_gram185_checked box19941_15_gram186_checked

private def box19941_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram183_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4))).map Grid.toRows)
private def box19941_15_gram187_run0 : Option (Grid 12) := box19941_15_gram187_run0Rows.map Grid.ofRows
private theorem box19941_15_gram187_run0_eq : (box19941_15_gram183_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4)) = box19941_15_gram187_run0 := by decide +kernel

private theorem box19941_15_gram187_run : box19941_15_gram183_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4) = box19941_15_gram187_run0 :=
  box19941_15_gram187_run0_eq

def box19941_15_gram187 : Tree 12 := .close 8 0xb7a474b1b7a1b74174bab74174baa1b4
private theorem box19941_15_gram187_checked : box19941_15_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram183_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram187_run (by decide +kernel)

def box19941_15_gram183 : Tree 12 := .split 2 0x74bab731 4 11 (91084123580941) box19941_15_gram184 box19941_15_gram187
private theorem box19941_15_gram183_checked : box19941_15_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram182_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram183_run box19941_15_gram183_left_eq box19941_15_gram183_right_eq box19941_15_gram184_checked box19941_15_gram187_checked

private def box19941_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram182_right.bind (run row19941Orientation.signs 3 0x21b3b253b231))).map Grid.toRows)
private def box19941_15_gram188_run0 : Option (Grid 12) := box19941_15_gram188_run0Rows.map Grid.ofRows
private theorem box19941_15_gram188_run0_eq : (box19941_15_gram182_right.bind (run row19941Orientation.signs 3 0x21b3b253b231)) = box19941_15_gram188_run0 := by decide +kernel

private theorem box19941_15_gram188_run : box19941_15_gram182_right.bind (run row19941Orientation.signs 3 0x21b3b253b231) = box19941_15_gram188_run0 :=
  box19941_15_gram188_run0_eq

def box19941_15_gram188 : Tree 12 := .close 3 0x21b3b253b231
private theorem box19941_15_gram188_checked : box19941_15_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram182_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram188_run (by decide +kernel)

def box19941_15_gram182 : Tree 12 := .split 2 0xb251b051 3 11 (-91084123580941) box19941_15_gram183 box19941_15_gram188
private theorem box19941_15_gram182_checked : box19941_15_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram181_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram182_run box19941_15_gram182_left_eq box19941_15_gram182_right_eq box19941_15_gram183_checked box19941_15_gram188_checked

private def box19941_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram181_right.bind (run row19941Orientation.signs 9 0xa3544351a2b5a1b4b253a5b154b1b251b051))).map Grid.toRows)
private def box19941_15_gram189_run0 : Option (Grid 12) := box19941_15_gram189_run0Rows.map Grid.ofRows
private theorem box19941_15_gram189_run0_eq : (box19941_15_gram181_right.bind (run row19941Orientation.signs 9 0xa3544351a2b5a1b4b253a5b154b1b251b051)) = box19941_15_gram189_run0 := by decide +kernel

private theorem box19941_15_gram189_run : box19941_15_gram181_right.bind (run row19941Orientation.signs 9 0xa3544351a2b5a1b4b253a5b154b1b251b051) = box19941_15_gram189_run0 :=
  box19941_15_gram189_run0_eq

private def box19941_15_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram189_run0 0 0 3 11 (-91084123580941) false).map Grid.toRows)
private def box19941_15_gram189_left : Option (Grid 12) := box19941_15_gram189_leftRows.map Grid.ofRows
private theorem box19941_15_gram189_left_eq : splitChild? row19941Orientation.signs box19941_15_gram189_run0 0 0 3 11 (-91084123580941) false = box19941_15_gram189_left := by decide +kernel

private def box19941_15_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram189_run0 0 0 3 11 (-91084123580941) true).map Grid.toRows)
private def box19941_15_gram189_right : Option (Grid 12) := box19941_15_gram189_rightRows.map Grid.ofRows
private theorem box19941_15_gram189_right_eq : splitChild? row19941Orientation.signs box19941_15_gram189_run0 0 0 3 11 (-91084123580941) true = box19941_15_gram189_right := by decide +kernel

private def box19941_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram189_left.bind (run row19941Orientation.signs 32 0x74bab74174bab74174bab74174bab741612074ba6052653250b1b741632074bab073605250b1b73070b4b07374ba70b4b73074ba70b4b073b73074ba70b4b073b73070b4b073708174ba87b381b3b731))).map Grid.toRows)
private def box19941_15_gram190_run0 : Option (Grid 12) := box19941_15_gram190_run0Rows.map Grid.ofRows
private theorem box19941_15_gram190_run0_eq : (box19941_15_gram189_left.bind (run row19941Orientation.signs 32 0x74bab74174bab74174bab74174bab741612074ba6052653250b1b741632074bab073605250b1b73070b4b07374ba70b4b73074ba70b4b073b73074ba70b4b073b73070b4b073708174ba87b381b3b731)) = box19941_15_gram190_run0 := by decide +kernel

private def box19941_15_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram190_run0.bind (run row19941Orientation.signs 8 0x74bab74174bab74174bab74174bab741))).map Grid.toRows)
private def box19941_15_gram190_run32 : Option (Grid 12) := box19941_15_gram190_run32Rows.map Grid.ofRows
private theorem box19941_15_gram190_run32_eq : (box19941_15_gram190_run0.bind (run row19941Orientation.signs 8 0x74bab74174bab74174bab74174bab741)) = box19941_15_gram190_run32 := by decide +kernel

private theorem box19941_15_gram190_run : box19941_15_gram189_left.bind (run row19941Orientation.signs 40 0x74bab74174bab74174bab74174bab741612074ba6052653250b1b741632074bab073605250b1b73070b4b07374ba70b4b73074ba70b4b073b73074ba70b4b073b73070b4b073708174ba87b381b3b731) = box19941_15_gram190_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x74bab74174bab74174bab74174bab741612074ba6052653250b1b741632074bab073605250b1b73070b4b07374ba70b4b73074ba70b4b073b73074ba70b4b073b73070b4b073708174ba87b381b3b731 box19941_15_gram190_run0_eq (box19941_15_gram190_run32_eq)

private def box19941_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram190_run32 0 0 4 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram190_left : Option (Grid 12) := box19941_15_gram190_leftRows.map Grid.ofRows
private theorem box19941_15_gram190_left_eq : splitChild? row19941Orientation.signs box19941_15_gram190_run32 0 0 4 11 (91084123580941) false = box19941_15_gram190_left := by decide +kernel

private def box19941_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram190_run32 0 0 4 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram190_right : Option (Grid 12) := box19941_15_gram190_rightRows.map Grid.ofRows
private theorem box19941_15_gram190_right_eq : splitChild? row19941Orientation.signs box19941_15_gram190_run32 0 0 4 11 (91084123580941) true = box19941_15_gram190_right := by decide +kernel

private def box19941_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram190_left.bind (run row19941Orientation.signs 32 0x54212130321054ba42962196a57664b561b5a67575b461b492749174b653a653653264b1976163b0b6a74296637561b460b4a67472536152b632653264b192b1b671b74174bab6a763759174a65361526532b74174ba637597b475b491a4b974a9746532b74174ba63756532b74174ba637575b4b74174baa3b7b74174bab74174bab74174baa5b4a1b454b142b1b741))).map Grid.toRows)
private def box19941_15_gram191_run0 : Option (Grid 12) := box19941_15_gram191_run0Rows.map Grid.ofRows
private theorem box19941_15_gram191_run0_eq : (box19941_15_gram190_left.bind (run row19941Orientation.signs 32 0x54212130321054ba42962196a57664b561b5a67575b461b492749174b653a653653264b1976163b0b6a74296637561b460b4a67472536152b632653264b192b1b671b74174bab6a763759174a65361526532b74174ba637597b475b491a4b974a9746532b74174ba63756532b74174ba637575b4b74174baa3b7b74174bab74174bab74174baa5b4a1b454b142b1b741)) = box19941_15_gram191_run0 := by decide +kernel

private def box19941_15_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram191_run0.bind (run row19941Orientation.signs 32 0x54212130321054ba42962196a57664b561b5a67575b461b492749174b653a653653264b1976163b0b6a74296637561b460b4a67472536152b632653264b192b1b671b74174bab6a763759174a6536152))).map Grid.toRows)
private def box19941_15_gram191_run32 : Option (Grid 12) := box19941_15_gram191_run32Rows.map Grid.ofRows
private theorem box19941_15_gram191_run32_eq : (box19941_15_gram191_run0.bind (run row19941Orientation.signs 32 0x54212130321054ba42962196a57664b561b5a67575b461b492749174b653a653653264b1976163b0b6a74296637561b460b4a67472536152b632653264b192b1b671b74174bab6a763759174a6536152)) = box19941_15_gram191_run32 := by decide +kernel

private def box19941_15_gram191_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram191_run32.bind (run row19941Orientation.signs 8 0x54212130321054ba42962196a57664b5))).map Grid.toRows)
private def box19941_15_gram191_run64 : Option (Grid 12) := box19941_15_gram191_run64Rows.map Grid.ofRows
private theorem box19941_15_gram191_run64_eq : (box19941_15_gram191_run32.bind (run row19941Orientation.signs 8 0x54212130321054ba42962196a57664b5)) = box19941_15_gram191_run64 := by decide +kernel

private theorem box19941_15_gram191_run : box19941_15_gram190_left.bind (run row19941Orientation.signs 72 0x54212130321054ba42962196a57664b561b5a67575b461b492749174b653a653653264b1976163b0b6a74296637561b460b4a67472536152b632653264b192b1b671b74174bab6a763759174a65361526532b74174ba637597b475b491a4b974a9746532b74174ba63756532b74174ba637575b4b74174baa3b7b74174bab74174bab74174baa5b4a1b454b142b1b741) = box19941_15_gram191_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x54212130321054ba42962196a57664b561b5a67575b461b492749174b653a653653264b1976163b0b6a74296637561b460b4a67472536152b632653264b192b1b671b74174bab6a763759174a65361526532b74174ba637597b475b491a4b974a9746532b74174ba63756532b74174ba637575b4b74174baa3b7b74174bab74174bab74174baa5b4a1b454b142b1b741 box19941_15_gram191_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x54212130321054ba42962196a57664b561b5a67575b461b492749174b653a653653264b1976163b0b6a74296637561b460b4a67472536152b632653264b192b1b671b74174bab6a763759174a6536152 box19941_15_gram191_run32_eq (box19941_15_gram191_run64_eq))

def box19941_15_gram191 : Tree 12 := .close 72 0x54212130321054ba42962196a57664b561b5a67575b461b492749174b653a653653264b1976163b0b6a74296637561b460b4a67472536152b632653264b192b1b671b74174bab6a763759174a65361526532b74174ba637597b475b491a4b974a9746532b74174ba63756532b74174ba637575b4b74174baa3b7b74174bab74174bab74174baa5b4a1b454b142b1b741
private theorem box19941_15_gram191_checked : box19941_15_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram190_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram191_run (by decide +kernel)

private def box19941_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram190_right.bind (run row19941Orientation.signs 32 0x5362635265b16391612061b993b8b6a761b460b4b974b674a6749174b741403164b074ba43baa3b7b6a797b491a4a974a653b6714371b74174ba71baa3b7a5b4a1b454b1b741))).map Grid.toRows)
private def box19941_15_gram192_run0 : Option (Grid 12) := box19941_15_gram192_run0Rows.map Grid.ofRows
private theorem box19941_15_gram192_run0_eq : (box19941_15_gram190_right.bind (run row19941Orientation.signs 32 0x5362635265b16391612061b993b8b6a761b460b4b974b674a6749174b741403164b074ba43baa3b7b6a797b491a4a974a653b6714371b74174ba71baa3b7a5b4a1b454b1b741)) = box19941_15_gram192_run0 := by decide +kernel

private def box19941_15_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram192_run0.bind (run row19941Orientation.signs 3 0x5362635265b1))).map Grid.toRows)
private def box19941_15_gram192_run32 : Option (Grid 12) := box19941_15_gram192_run32Rows.map Grid.ofRows
private theorem box19941_15_gram192_run32_eq : (box19941_15_gram192_run0.bind (run row19941Orientation.signs 3 0x5362635265b1)) = box19941_15_gram192_run32 := by decide +kernel

private theorem box19941_15_gram192_run : box19941_15_gram190_right.bind (run row19941Orientation.signs 35 0x5362635265b16391612061b993b8b6a761b460b4b974b674a6749174b741403164b074ba43baa3b7b6a797b491a4a974a653b6714371b74174ba71baa3b7a5b4a1b454b1b741) = box19941_15_gram192_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x5362635265b16391612061b993b8b6a761b460b4b974b674a6749174b741403164b074ba43baa3b7b6a797b491a4a974a653b6714371b74174ba71baa3b7a5b4a1b454b1b741 box19941_15_gram192_run0_eq (box19941_15_gram192_run32_eq)

def box19941_15_gram192 : Tree 12 := .close 35 0x5362635265b16391612061b993b8b6a761b460b4b974b674a6749174b741403164b074ba43baa3b7b6a797b491a4a974a653b6714371b74174ba71baa3b7a5b4a1b454b1b741
private theorem box19941_15_gram192_checked : box19941_15_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram190_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram192_run (by decide +kernel)

def box19941_15_gram190 : Tree 12 := .split 40 0x74bab74174bab74174bab74174bab741612074ba6052653250b1b741632074bab073605250b1b73070b4b07374ba70b4b73074ba70b4b073b73074ba70b4b073b73070b4b073708174ba87b381b3b731 4 11 (91084123580941) box19941_15_gram191 box19941_15_gram192
private theorem box19941_15_gram190_checked : box19941_15_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram189_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram190_run box19941_15_gram190_left_eq box19941_15_gram190_right_eq box19941_15_gram191_checked box19941_15_gram192_checked

private def box19941_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram189_right.bind (run row19941Orientation.signs 32 0x321032baa27621b5a375a354a5b372b3a653b253725353627532653243517531a32121306320321021b5a2b372b3b25353626052653250212130321021b5b253))).map Grid.toRows)
private def box19941_15_gram193_run0 : Option (Grid 12) := box19941_15_gram193_run0Rows.map Grid.ofRows
private theorem box19941_15_gram193_run0_eq : (box19941_15_gram189_right.bind (run row19941Orientation.signs 32 0x321032baa27621b5a375a354a5b372b3a653b253725353627532653243517531a32121306320321021b5a2b372b3b25353626052653250212130321021b5b253)) = box19941_15_gram193_run0 := by decide +kernel

private theorem box19941_15_gram193_run : box19941_15_gram189_right.bind (run row19941Orientation.signs 32 0x321032baa27621b5a375a354a5b372b3a653b253725353627532653243517531a32121306320321021b5a2b372b3b25353626052653250212130321021b5b253) = box19941_15_gram193_run0 :=
  box19941_15_gram193_run0_eq

def box19941_15_gram193 : Tree 12 := .close 32 0x321032baa27621b5a375a354a5b372b3a653b253725353627532653243517531a32121306320321021b5a2b372b3b25353626052653250212130321021b5b253
private theorem box19941_15_gram193_checked : box19941_15_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram189_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram193_run (by decide +kernel)

def box19941_15_gram189 : Tree 12 := .split 9 0xa3544351a2b5a1b4b253a5b154b1b251b051 3 11 (-91084123580941) box19941_15_gram190 box19941_15_gram193
private theorem box19941_15_gram189_checked : box19941_15_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram181_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram189_run box19941_15_gram189_left_eq box19941_15_gram189_right_eq box19941_15_gram190_checked box19941_15_gram193_checked

def box19941_15_gram181 : Tree 12 := .split 1 0xa1b4 1 11 (91084123580941) box19941_15_gram182 box19941_15_gram189
private theorem box19941_15_gram181_checked : box19941_15_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram159_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram181_run box19941_15_gram181_left_eq box19941_15_gram181_right_eq box19941_15_gram182_checked box19941_15_gram189_checked

def box19941_15_gram159 : Tree 12 := .split 0 0x0 4 11 (67952274218334) box19941_15_gram160 box19941_15_gram181
private theorem box19941_15_gram159_checked : box19941_15_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram158_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram159_run box19941_15_gram159_left_eq box19941_15_gram159_right_eq box19941_15_gram160_checked box19941_15_gram181_checked

private def box19941_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram158_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_15_gram194_run0 : Option (Grid 12) := box19941_15_gram194_run0Rows.map Grid.ofRows
private theorem box19941_15_gram194_run0_eq : (box19941_15_gram158_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_15_gram194_run0 := by decide +kernel

private theorem box19941_15_gram194_run : box19941_15_gram158_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_15_gram194_run0 :=
  box19941_15_gram194_run0_eq

def box19941_15_gram194 : Tree 12 := .close 2 0xb253b231
private theorem box19941_15_gram194_checked : box19941_15_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram158_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram194_run (by decide +kernel)

def box19941_15_gram158 : Tree 12 := .split 0 0x0 3 11 (-67952274218334) box19941_15_gram159 box19941_15_gram194
private theorem box19941_15_gram158_checked : box19941_15_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram138_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram158_run box19941_15_gram158_left_eq box19941_15_gram158_right_eq box19941_15_gram159_checked box19941_15_gram194_checked

def box19941_15_gram138 : Tree 12 := .split 0 0x0 1 11 (67952274218334) box19941_15_gram139 box19941_15_gram158
theorem box19941_15_gram138_checked : box19941_15_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram137_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram138_run box19941_15_gram138_left_eq box19941_15_gram138_right_eq box19941_15_gram139_checked box19941_15_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
