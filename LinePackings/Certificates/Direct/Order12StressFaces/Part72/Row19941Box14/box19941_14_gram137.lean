module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

/-! # Gram checks for row 19941 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_14_gram137_run0 : Option (Grid 12) := box19941_14_gram137_run0Rows.map Grid.ofRows
private theorem box19941_14_gram137_run0_eq : (box19941_14_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_14_gram137_run0 := by decide +kernel

private theorem box19941_14_gram137_run : box19941_14_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_14_gram137_run0 :=
  box19941_14_gram137_run0_eq

private def box19941_14_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram137_run0 0 0 4 11 (113852626956644) false).map Grid.toRows)
private def box19941_14_gram137_left : Option (Grid 12) := box19941_14_gram137_leftRows.map Grid.ofRows
private theorem box19941_14_gram137_left_eq : splitChild? row19941Orientation.signs box19941_14_gram137_run0 0 0 4 11 (113852626956644) false = box19941_14_gram137_left := by decide +kernel

private def box19941_14_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram137_run0 0 0 4 11 (113852626956644) true).map Grid.toRows)
private def box19941_14_gram137_right : Option (Grid 12) := box19941_14_gram137_rightRows.map Grid.ofRows
private theorem box19941_14_gram137_right_eq : splitChild? row19941Orientation.signs box19941_14_gram137_run0 0 0 4 11 (113852626956644) true = box19941_14_gram137_right := by decide +kernel

private theorem box19941_14_gram138_run : box19941_14_gram137_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram137_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram137_left

private def box19941_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram137_left 0 0 3 11 (-67499614214713) false).map Grid.toRows)
private def box19941_14_gram138_left : Option (Grid 12) := box19941_14_gram138_leftRows.map Grid.ofRows
private theorem box19941_14_gram138_left_eq : splitChild? row19941Orientation.signs box19941_14_gram137_left 0 0 3 11 (-67499614214713) false = box19941_14_gram138_left := by decide +kernel

private def box19941_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram137_left 0 0 3 11 (-67499614214713) true).map Grid.toRows)
private def box19941_14_gram138_right : Option (Grid 12) := box19941_14_gram138_rightRows.map Grid.ofRows
private theorem box19941_14_gram138_right_eq : splitChild? row19941Orientation.signs box19941_14_gram137_left 0 0 3 11 (-67499614214713) true = box19941_14_gram138_right := by decide +kernel

private theorem box19941_14_gram139_run : box19941_14_gram138_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram138_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram138_left

private def box19941_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram138_left 0 0 1 11 (67499614214712) false).map Grid.toRows)
private def box19941_14_gram139_left : Option (Grid 12) := box19941_14_gram139_leftRows.map Grid.ofRows
private theorem box19941_14_gram139_left_eq : splitChild? row19941Orientation.signs box19941_14_gram138_left 0 0 1 11 (67499614214712) false = box19941_14_gram139_left := by decide +kernel

private def box19941_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram138_left 0 0 1 11 (67499614214712) true).map Grid.toRows)
private def box19941_14_gram139_right : Option (Grid 12) := box19941_14_gram139_rightRows.map Grid.ofRows
private theorem box19941_14_gram139_right_eq : splitChild? row19941Orientation.signs box19941_14_gram138_left 0 0 1 11 (67499614214712) true = box19941_14_gram139_right := by decide +kernel

private theorem box19941_14_gram140_run : box19941_14_gram139_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram139_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram139_left

private def box19941_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram139_left 0 0 4 11 (67499614214712) false).map Grid.toRows)
private def box19941_14_gram140_left : Option (Grid 12) := box19941_14_gram140_leftRows.map Grid.ofRows
private theorem box19941_14_gram140_left_eq : splitChild? row19941Orientation.signs box19941_14_gram139_left 0 0 4 11 (67499614214712) false = box19941_14_gram140_left := by decide +kernel

private def box19941_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram139_left 0 0 4 11 (67499614214712) true).map Grid.toRows)
private def box19941_14_gram140_right : Option (Grid 12) := box19941_14_gram140_rightRows.map Grid.ofRows
private theorem box19941_14_gram140_right_eq : splitChild? row19941Orientation.signs box19941_14_gram139_left 0 0 4 11 (67499614214712) true = box19941_14_gram140_right := by decide +kernel

private theorem box19941_14_gram141_run : box19941_14_gram140_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram140_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram140_left

private def box19941_14_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram140_left 0 0 1 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram141_left : Option (Grid 12) := box19941_14_gram141_leftRows.map Grid.ofRows
private theorem box19941_14_gram141_left_eq : splitChild? row19941Orientation.signs box19941_14_gram140_left 0 0 1 11 (44323107843746) false = box19941_14_gram141_left := by decide +kernel

private def box19941_14_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram140_left 0 0 1 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram141_right : Option (Grid 12) := box19941_14_gram141_rightRows.map Grid.ofRows
private theorem box19941_14_gram141_right_eq : splitChild? row19941Orientation.signs box19941_14_gram140_left 0 0 1 11 (44323107843746) true = box19941_14_gram141_right := by decide +kernel

private def box19941_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram141_left.bind (run row19941Orientation.signs 11 0x53626532325153212130321032b55321213032b5b231))).map Grid.toRows)
private def box19941_14_gram142_run0 : Option (Grid 12) := box19941_14_gram142_run0Rows.map Grid.ofRows
private theorem box19941_14_gram142_run0_eq : (box19941_14_gram141_left.bind (run row19941Orientation.signs 11 0x53626532325153212130321032b55321213032b5b231)) = box19941_14_gram142_run0 := by decide +kernel

private theorem box19941_14_gram142_run : box19941_14_gram141_left.bind (run row19941Orientation.signs 11 0x53626532325153212130321032b55321213032b5b231) = box19941_14_gram142_run0 :=
  box19941_14_gram142_run0_eq

def box19941_14_gram142 : Tree 12 := .close 11 0x53626532325153212130321032b55321213032b5b231
private theorem box19941_14_gram142_checked : box19941_14_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram142_run (by decide +kernel)

private theorem box19941_14_gram143_run : box19941_14_gram141_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram141_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram141_right

private def box19941_14_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram141_right 0 0 4 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram143_left : Option (Grid 12) := box19941_14_gram143_leftRows.map Grid.ofRows
private theorem box19941_14_gram143_left_eq : splitChild? row19941Orientation.signs box19941_14_gram141_right 0 0 4 11 (44323107843746) false = box19941_14_gram143_left := by decide +kernel

private def box19941_14_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram141_right 0 0 4 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram143_right : Option (Grid 12) := box19941_14_gram143_rightRows.map Grid.ofRows
private theorem box19941_14_gram143_right_eq : splitChild? row19941Orientation.signs box19941_14_gram141_right 0 0 4 11 (44323107843746) true = box19941_14_gram143_right := by decide +kernel

private def box19941_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram143_left.bind (run row19941Orientation.signs 4 0xb43143ba43b554b1))).map Grid.toRows)
private def box19941_14_gram144_run0 : Option (Grid 12) := box19941_14_gram144_run0Rows.map Grid.ofRows
private theorem box19941_14_gram144_run0_eq : (box19941_14_gram143_left.bind (run row19941Orientation.signs 4 0xb43143ba43b554b1)) = box19941_14_gram144_run0 := by decide +kernel

private theorem box19941_14_gram144_run : box19941_14_gram143_left.bind (run row19941Orientation.signs 4 0xb43143ba43b554b1) = box19941_14_gram144_run0 :=
  box19941_14_gram144_run0_eq

def box19941_14_gram144 : Tree 12 := .close 4 0xb43143ba43b554b1
private theorem box19941_14_gram144_checked : box19941_14_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram143_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram144_run (by decide +kernel)

private def box19941_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram143_right.bind (run row19941Orientation.signs 7 0xb43143baa3b1b34143b5a1b454b1))).map Grid.toRows)
private def box19941_14_gram145_run0 : Option (Grid 12) := box19941_14_gram145_run0Rows.map Grid.ofRows
private theorem box19941_14_gram145_run0_eq : (box19941_14_gram143_right.bind (run row19941Orientation.signs 7 0xb43143baa3b1b34143b5a1b454b1)) = box19941_14_gram145_run0 := by decide +kernel

private theorem box19941_14_gram145_run : box19941_14_gram143_right.bind (run row19941Orientation.signs 7 0xb43143baa3b1b34143b5a1b454b1) = box19941_14_gram145_run0 :=
  box19941_14_gram145_run0_eq

def box19941_14_gram145 : Tree 12 := .close 7 0xb43143baa3b1b34143b5a1b454b1
private theorem box19941_14_gram145_checked : box19941_14_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram143_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram145_run (by decide +kernel)

def box19941_14_gram143 : Tree 12 := .split 0 0x0 4 11 (44323107843746) box19941_14_gram144 box19941_14_gram145
private theorem box19941_14_gram143_checked : box19941_14_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram141_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram143_run box19941_14_gram143_left_eq box19941_14_gram143_right_eq box19941_14_gram144_checked box19941_14_gram145_checked

def box19941_14_gram141 : Tree 12 := .split 0 0x0 1 11 (44323107843746) box19941_14_gram142 box19941_14_gram143
private theorem box19941_14_gram141_checked : box19941_14_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram140_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram141_run box19941_14_gram141_left_eq box19941_14_gram141_right_eq box19941_14_gram142_checked box19941_14_gram143_checked

private theorem box19941_14_gram146_run : box19941_14_gram140_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram140_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram140_right

private def box19941_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram140_right 0 0 1 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram146_left : Option (Grid 12) := box19941_14_gram146_leftRows.map Grid.ofRows
private theorem box19941_14_gram146_left_eq : splitChild? row19941Orientation.signs box19941_14_gram140_right 0 0 1 11 (44323107843746) false = box19941_14_gram146_left := by decide +kernel

private def box19941_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram140_right 0 0 1 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram146_right : Option (Grid 12) := box19941_14_gram146_rightRows.map Grid.ofRows
private theorem box19941_14_gram146_right_eq : splitChild? row19941Orientation.signs box19941_14_gram140_right 0 0 1 11 (44323107843746) true = box19941_14_gram146_right := by decide +kernel

private def box19941_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram146_left.bind (run row19941Orientation.signs 11 0x53626532325153212130321032b55321213032b5b231))).map Grid.toRows)
private def box19941_14_gram147_run0 : Option (Grid 12) := box19941_14_gram147_run0Rows.map Grid.ofRows
private theorem box19941_14_gram147_run0_eq : (box19941_14_gram146_left.bind (run row19941Orientation.signs 11 0x53626532325153212130321032b55321213032b5b231)) = box19941_14_gram147_run0 := by decide +kernel

private theorem box19941_14_gram147_run : box19941_14_gram146_left.bind (run row19941Orientation.signs 11 0x53626532325153212130321032b55321213032b5b231) = box19941_14_gram147_run0 :=
  box19941_14_gram147_run0_eq

def box19941_14_gram147 : Tree 12 := .close 11 0x53626532325153212130321032b55321213032b5b231
private theorem box19941_14_gram147_checked : box19941_14_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram146_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram147_run (by decide +kernel)

private def box19941_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram146_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_14_gram148_run0 : Option (Grid 12) := box19941_14_gram148_run0Rows.map Grid.ofRows
private theorem box19941_14_gram148_run0_eq : (box19941_14_gram146_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_14_gram148_run0 := by decide +kernel

private theorem box19941_14_gram148_run : box19941_14_gram146_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_14_gram148_run0 :=
  box19941_14_gram148_run0_eq

private def box19941_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram148_run0 0 0 3 11 (-90676120585679) false).map Grid.toRows)
private def box19941_14_gram148_left : Option (Grid 12) := box19941_14_gram148_leftRows.map Grid.ofRows
private theorem box19941_14_gram148_left_eq : splitChild? row19941Orientation.signs box19941_14_gram148_run0 0 0 3 11 (-90676120585679) false = box19941_14_gram148_left := by decide +kernel

private def box19941_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram148_run0 0 0 3 11 (-90676120585679) true).map Grid.toRows)
private def box19941_14_gram148_right : Option (Grid 12) := box19941_14_gram148_rightRows.map Grid.ofRows
private theorem box19941_14_gram148_right_eq : splitChild? row19941Orientation.signs box19941_14_gram148_run0 0 0 3 11 (-90676120585679) true = box19941_14_gram148_right := by decide +kernel

private theorem box19941_14_gram149_run : box19941_14_gram148_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram148_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram148_left

private def box19941_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram148_left 0 0 4 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram149_left : Option (Grid 12) := box19941_14_gram149_leftRows.map Grid.ofRows
private theorem box19941_14_gram149_left_eq : splitChild? row19941Orientation.signs box19941_14_gram148_left 0 0 4 11 (90676120585678) false = box19941_14_gram149_left := by decide +kernel

private def box19941_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram148_left 0 0 4 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram149_right : Option (Grid 12) := box19941_14_gram149_rightRows.map Grid.ofRows
private theorem box19941_14_gram149_right_eq : splitChild? row19941Orientation.signs box19941_14_gram148_left 0 0 4 11 (90676120585678) true = box19941_14_gram149_right := by decide +kernel

private theorem box19941_14_gram150_run : box19941_14_gram149_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram149_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram149_left

private def box19941_14_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram149_left 0 0 1 11 (55911361029229) false).map Grid.toRows)
private def box19941_14_gram150_left : Option (Grid 12) := box19941_14_gram150_leftRows.map Grid.ofRows
private theorem box19941_14_gram150_left_eq : splitChild? row19941Orientation.signs box19941_14_gram149_left 0 0 1 11 (55911361029229) false = box19941_14_gram150_left := by decide +kernel

private def box19941_14_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram149_left 0 0 1 11 (55911361029229) true).map Grid.toRows)
private def box19941_14_gram150_right : Option (Grid 12) := box19941_14_gram150_rightRows.map Grid.ofRows
private theorem box19941_14_gram150_right_eq : splitChild? row19941Orientation.signs box19941_14_gram149_left 0 0 1 11 (55911361029229) true = box19941_14_gram150_right := by decide +kernel

private def box19941_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram150_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram151_run0 : Option (Grid 12) := box19941_14_gram151_run0Rows.map Grid.ofRows
private theorem box19941_14_gram151_run0_eq : (box19941_14_gram150_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram151_run0 := by decide +kernel

private theorem box19941_14_gram151_run : box19941_14_gram150_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram151_run0 :=
  box19941_14_gram151_run0_eq

def box19941_14_gram151 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram151_checked : box19941_14_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram150_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram151_run (by decide +kernel)

private def box19941_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram150_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b251))).map Grid.toRows)
private def box19941_14_gram152_run0 : Option (Grid 12) := box19941_14_gram152_run0Rows.map Grid.ofRows
private theorem box19941_14_gram152_run0_eq : (box19941_14_gram150_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b251)) = box19941_14_gram152_run0 := by decide +kernel

private theorem box19941_14_gram152_run : box19941_14_gram150_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b251) = box19941_14_gram152_run0 :=
  box19941_14_gram152_run0_eq

def box19941_14_gram152 : Tree 12 := .close 4 0x21b3b25353b1b251
private theorem box19941_14_gram152_checked : box19941_14_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram150_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram152_run (by decide +kernel)

def box19941_14_gram150 : Tree 12 := .split 0 0x0 1 11 (55911361029229) box19941_14_gram151 box19941_14_gram152
private theorem box19941_14_gram150_checked : box19941_14_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram149_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram150_run box19941_14_gram150_left_eq box19941_14_gram150_right_eq box19941_14_gram151_checked box19941_14_gram152_checked

private def box19941_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram149_right.bind (run row19941Orientation.signs 10 0x10b3b07370b1b7a1b7a4743043b5a1b474b154b1))).map Grid.toRows)
private def box19941_14_gram153_run0 : Option (Grid 12) := box19941_14_gram153_run0Rows.map Grid.ofRows
private theorem box19941_14_gram153_run0_eq : (box19941_14_gram149_right.bind (run row19941Orientation.signs 10 0x10b3b07370b1b7a1b7a4743043b5a1b474b154b1)) = box19941_14_gram153_run0 := by decide +kernel

private theorem box19941_14_gram153_run : box19941_14_gram149_right.bind (run row19941Orientation.signs 10 0x10b3b07370b1b7a1b7a4743043b5a1b474b154b1) = box19941_14_gram153_run0 :=
  box19941_14_gram153_run0_eq

def box19941_14_gram153 : Tree 12 := .close 10 0x10b3b07370b1b7a1b7a4743043b5a1b474b154b1
private theorem box19941_14_gram153_checked : box19941_14_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram149_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram153_run (by decide +kernel)

def box19941_14_gram149 : Tree 12 := .split 0 0x0 4 11 (90676120585678) box19941_14_gram150 box19941_14_gram153
private theorem box19941_14_gram149_checked : box19941_14_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram148_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram149_run box19941_14_gram149_left_eq box19941_14_gram149_right_eq box19941_14_gram150_checked box19941_14_gram153_checked

private def box19941_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram148_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram154_run0 : Option (Grid 12) := box19941_14_gram154_run0Rows.map Grid.ofRows
private theorem box19941_14_gram154_run0_eq : (box19941_14_gram148_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram154_run0 := by decide +kernel

private theorem box19941_14_gram154_run : box19941_14_gram148_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram154_run0 :=
  box19941_14_gram154_run0_eq

def box19941_14_gram154 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram154_checked : box19941_14_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram148_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram154_run (by decide +kernel)

def box19941_14_gram148 : Tree 12 := .split 1 0xb051 3 11 (-90676120585679) box19941_14_gram149 box19941_14_gram154
private theorem box19941_14_gram148_checked : box19941_14_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram146_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram148_run box19941_14_gram148_left_eq box19941_14_gram148_right_eq box19941_14_gram149_checked box19941_14_gram154_checked

def box19941_14_gram146 : Tree 12 := .split 0 0x0 1 11 (44323107843746) box19941_14_gram147 box19941_14_gram148
private theorem box19941_14_gram146_checked : box19941_14_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram140_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram146_run box19941_14_gram146_left_eq box19941_14_gram146_right_eq box19941_14_gram147_checked box19941_14_gram148_checked

def box19941_14_gram140 : Tree 12 := .split 0 0x0 4 11 (67499614214712) box19941_14_gram141 box19941_14_gram146
private theorem box19941_14_gram140_checked : box19941_14_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram139_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram140_run box19941_14_gram140_left_eq box19941_14_gram140_right_eq box19941_14_gram141_checked box19941_14_gram146_checked

private theorem box19941_14_gram155_run : box19941_14_gram139_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram139_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram139_right

private def box19941_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram139_right 0 0 4 11 (67499614214712) false).map Grid.toRows)
private def box19941_14_gram155_left : Option (Grid 12) := box19941_14_gram155_leftRows.map Grid.ofRows
private theorem box19941_14_gram155_left_eq : splitChild? row19941Orientation.signs box19941_14_gram139_right 0 0 4 11 (67499614214712) false = box19941_14_gram155_left := by decide +kernel

private def box19941_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram139_right 0 0 4 11 (67499614214712) true).map Grid.toRows)
private def box19941_14_gram155_right : Option (Grid 12) := box19941_14_gram155_rightRows.map Grid.ofRows
private theorem box19941_14_gram155_right_eq : splitChild? row19941Orientation.signs box19941_14_gram139_right 0 0 4 11 (67499614214712) true = box19941_14_gram155_right := by decide +kernel

private theorem box19941_14_gram156_run : box19941_14_gram155_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram155_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram155_left

private def box19941_14_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram155_left 0 0 1 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram156_left : Option (Grid 12) := box19941_14_gram156_leftRows.map Grid.ofRows
private theorem box19941_14_gram156_left_eq : splitChild? row19941Orientation.signs box19941_14_gram155_left 0 0 1 11 (90676120585678) false = box19941_14_gram156_left := by decide +kernel

private def box19941_14_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram155_left 0 0 1 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram156_right : Option (Grid 12) := box19941_14_gram156_rightRows.map Grid.ofRows
private theorem box19941_14_gram156_right_eq : splitChild? row19941Orientation.signs box19941_14_gram155_left 0 0 1 11 (90676120585678) true = box19941_14_gram156_right := by decide +kernel

private theorem box19941_14_gram157_run : box19941_14_gram156_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram156_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram156_left

private def box19941_14_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram156_left 0 0 3 11 (-90676120585679) false).map Grid.toRows)
private def box19941_14_gram157_left : Option (Grid 12) := box19941_14_gram157_leftRows.map Grid.ofRows
private theorem box19941_14_gram157_left_eq : splitChild? row19941Orientation.signs box19941_14_gram156_left 0 0 3 11 (-90676120585679) false = box19941_14_gram157_left := by decide +kernel

private def box19941_14_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram156_left 0 0 3 11 (-90676120585679) true).map Grid.toRows)
private def box19941_14_gram157_right : Option (Grid 12) := box19941_14_gram157_rightRows.map Grid.ofRows
private theorem box19941_14_gram157_right_eq : splitChild? row19941Orientation.signs box19941_14_gram156_left 0 0 3 11 (-90676120585679) true = box19941_14_gram157_right := by decide +kernel

private theorem box19941_14_gram158_run : box19941_14_gram157_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram157_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram157_left

private def box19941_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram157_left 0 0 4 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram158_left : Option (Grid 12) := box19941_14_gram158_leftRows.map Grid.ofRows
private theorem box19941_14_gram158_left_eq : splitChild? row19941Orientation.signs box19941_14_gram157_left 0 0 4 11 (44323107843746) false = box19941_14_gram158_left := by decide +kernel

private def box19941_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram157_left 0 0 4 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram158_right : Option (Grid 12) := box19941_14_gram158_rightRows.map Grid.ofRows
private theorem box19941_14_gram158_right_eq : splitChild? row19941Orientation.signs box19941_14_gram157_left 0 0 4 11 (44323107843746) true = box19941_14_gram158_right := by decide +kernel

private def box19941_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram158_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_14_gram159_run0 : Option (Grid 12) := box19941_14_gram159_run0Rows.map Grid.ofRows
private theorem box19941_14_gram159_run0_eq : (box19941_14_gram158_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_14_gram159_run0 := by decide +kernel

private theorem box19941_14_gram159_run : box19941_14_gram158_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_14_gram159_run0 :=
  box19941_14_gram159_run0_eq

private def box19941_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram159_run0 0 0 1 11 (79087867400195) false).map Grid.toRows)
private def box19941_14_gram159_left : Option (Grid 12) := box19941_14_gram159_leftRows.map Grid.ofRows
private theorem box19941_14_gram159_left_eq : splitChild? row19941Orientation.signs box19941_14_gram159_run0 0 0 1 11 (79087867400195) false = box19941_14_gram159_left := by decide +kernel

private def box19941_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram159_run0 0 0 1 11 (79087867400195) true).map Grid.toRows)
private def box19941_14_gram159_right : Option (Grid 12) := box19941_14_gram159_rightRows.map Grid.ofRows
private theorem box19941_14_gram159_right_eq : splitChild? row19941Orientation.signs box19941_14_gram159_run0 0 0 1 11 (79087867400195) true = box19941_14_gram159_right := by decide +kernel

private def box19941_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram159_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1))).map Grid.toRows)
private def box19941_14_gram160_run0 : Option (Grid 12) := box19941_14_gram160_run0Rows.map Grid.ofRows
private theorem box19941_14_gram160_run0_eq : (box19941_14_gram159_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1)) = box19941_14_gram160_run0 := by decide +kernel

private theorem box19941_14_gram160_run : box19941_14_gram159_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1) = box19941_14_gram160_run0 :=
  box19941_14_gram160_run0_eq

def box19941_14_gram160 : Tree 12 := .close 4 0xb45354b153b143b1
private theorem box19941_14_gram160_checked : box19941_14_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram159_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram160_run (by decide +kernel)

private def box19941_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram159_right.bind (run row19941Orientation.signs 32 0x3210327621b563a5a5b372b3b2535362a6326532a3416320321021b5a2b3b253a25353626052653265714351a341504140312130321043b5a2b521b5a5b4a1b4b25354b1b251))).map Grid.toRows)
private def box19941_14_gram161_run0 : Option (Grid 12) := box19941_14_gram161_run0Rows.map Grid.ofRows
private theorem box19941_14_gram161_run0_eq : (box19941_14_gram159_right.bind (run row19941Orientation.signs 32 0x3210327621b563a5a5b372b3b2535362a6326532a3416320321021b5a2b3b253a25353626052653265714351a341504140312130321043b5a2b521b5a5b4a1b4b25354b1b251)) = box19941_14_gram161_run0 := by decide +kernel

private def box19941_14_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram161_run0.bind (run row19941Orientation.signs 3 0x3210327621b5))).map Grid.toRows)
private def box19941_14_gram161_run32 : Option (Grid 12) := box19941_14_gram161_run32Rows.map Grid.ofRows
private theorem box19941_14_gram161_run32_eq : (box19941_14_gram161_run0.bind (run row19941Orientation.signs 3 0x3210327621b5)) = box19941_14_gram161_run32 := by decide +kernel

private theorem box19941_14_gram161_run : box19941_14_gram159_right.bind (run row19941Orientation.signs 35 0x3210327621b563a5a5b372b3b2535362a6326532a3416320321021b5a2b3b253a25353626052653265714351a341504140312130321043b5a2b521b5a5b4a1b4b25354b1b251) = box19941_14_gram161_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x3210327621b563a5a5b372b3b2535362a6326532a3416320321021b5a2b3b253a25353626052653265714351a341504140312130321043b5a2b521b5a5b4a1b4b25354b1b251 box19941_14_gram161_run0_eq (box19941_14_gram161_run32_eq)

def box19941_14_gram161 : Tree 12 := .close 35 0x3210327621b563a5a5b372b3b2535362a6326532a3416320321021b5a2b3b253a25353626052653265714351a341504140312130321043b5a2b521b5a5b4a1b4b25354b1b251
private theorem box19941_14_gram161_checked : box19941_14_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram159_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram161_run (by decide +kernel)

def box19941_14_gram159 : Tree 12 := .split 1 0x43ba 1 11 (79087867400195) box19941_14_gram160 box19941_14_gram161
private theorem box19941_14_gram159_checked : box19941_14_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram158_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram159_run box19941_14_gram159_left_eq box19941_14_gram159_right_eq box19941_14_gram160_checked box19941_14_gram161_checked

private def box19941_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram158_right.bind (run row19941Orientation.signs 5 0x4351a251a5b4a1b454b1))).map Grid.toRows)
private def box19941_14_gram162_run0 : Option (Grid 12) := box19941_14_gram162_run0Rows.map Grid.ofRows
private theorem box19941_14_gram162_run0_eq : (box19941_14_gram158_right.bind (run row19941Orientation.signs 5 0x4351a251a5b4a1b454b1)) = box19941_14_gram162_run0 := by decide +kernel

private theorem box19941_14_gram162_run : box19941_14_gram158_right.bind (run row19941Orientation.signs 5 0x4351a251a5b4a1b454b1) = box19941_14_gram162_run0 :=
  box19941_14_gram162_run0_eq

private def box19941_14_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram162_run0 0 0 1 11 (79087867400195) false).map Grid.toRows)
private def box19941_14_gram162_left : Option (Grid 12) := box19941_14_gram162_leftRows.map Grid.ofRows
private theorem box19941_14_gram162_left_eq : splitChild? row19941Orientation.signs box19941_14_gram162_run0 0 0 1 11 (79087867400195) false = box19941_14_gram162_left := by decide +kernel

private def box19941_14_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram162_run0 0 0 1 11 (79087867400195) true).map Grid.toRows)
private def box19941_14_gram162_right : Option (Grid 12) := box19941_14_gram162_rightRows.map Grid.ofRows
private theorem box19941_14_gram162_right_eq : splitChild? row19941Orientation.signs box19941_14_gram162_run0 0 0 1 11 (79087867400195) true = box19941_14_gram162_right := by decide +kernel

private def box19941_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram162_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251))).map Grid.toRows)
private def box19941_14_gram163_run0 : Option (Grid 12) := box19941_14_gram163_run0Rows.map Grid.ofRows
private theorem box19941_14_gram163_run0_eq : (box19941_14_gram162_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251)) = box19941_14_gram163_run0 := by decide +kernel

private theorem box19941_14_gram163_run : box19941_14_gram162_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251) = box19941_14_gram163_run0 :=
  box19941_14_gram163_run0_eq

def box19941_14_gram163 : Tree 12 := .close 6 0x312021b3b253215353b1b251
private theorem box19941_14_gram163_checked : box19941_14_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram162_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram163_run (by decide +kernel)

private def box19941_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram162_right.bind (run row19941Orientation.signs 32 0x312032baa27621b5a675a5b3a2b372b3a653b25353626532723121306320321075ba21b5a5b3b253536260526532a5b1a341502121306320321021b5a1b4b253b251b731))).map Grid.toRows)
private def box19941_14_gram164_run0 : Option (Grid 12) := box19941_14_gram164_run0Rows.map Grid.ofRows
private theorem box19941_14_gram164_run0_eq : (box19941_14_gram162_right.bind (run row19941Orientation.signs 32 0x312032baa27621b5a675a5b3a2b372b3a653b25353626532723121306320321075ba21b5a5b3b253536260526532a5b1a341502121306320321021b5a1b4b253b251b731)) = box19941_14_gram164_run0 := by decide +kernel

private def box19941_14_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram164_run0.bind (run row19941Orientation.signs 2 0x312032ba))).map Grid.toRows)
private def box19941_14_gram164_run32 : Option (Grid 12) := box19941_14_gram164_run32Rows.map Grid.ofRows
private theorem box19941_14_gram164_run32_eq : (box19941_14_gram164_run0.bind (run row19941Orientation.signs 2 0x312032ba)) = box19941_14_gram164_run32 := by decide +kernel

private theorem box19941_14_gram164_run : box19941_14_gram162_right.bind (run row19941Orientation.signs 34 0x312032baa27621b5a675a5b3a2b372b3a653b25353626532723121306320321075ba21b5a5b3b253536260526532a5b1a341502121306320321021b5a1b4b253b251b731) = box19941_14_gram164_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x312032baa27621b5a675a5b3a2b372b3a653b25353626532723121306320321075ba21b5a5b3b253536260526532a5b1a341502121306320321021b5a1b4b253b251b731 box19941_14_gram164_run0_eq (box19941_14_gram164_run32_eq)

def box19941_14_gram164 : Tree 12 := .close 34 0x312032baa27621b5a675a5b3a2b372b3a653b25353626532723121306320321075ba21b5a5b3b253536260526532a5b1a341502121306320321021b5a1b4b253b251b731
private theorem box19941_14_gram164_checked : box19941_14_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram164_run (by decide +kernel)

def box19941_14_gram162 : Tree 12 := .split 5 0x4351a251a5b4a1b454b1 1 11 (79087867400195) box19941_14_gram163 box19941_14_gram164
private theorem box19941_14_gram162_checked : box19941_14_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram158_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram162_run box19941_14_gram162_left_eq box19941_14_gram162_right_eq box19941_14_gram163_checked box19941_14_gram164_checked

def box19941_14_gram158 : Tree 12 := .split 0 0x0 4 11 (44323107843746) box19941_14_gram159 box19941_14_gram162
private theorem box19941_14_gram158_checked : box19941_14_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram157_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram158_run box19941_14_gram158_left_eq box19941_14_gram158_right_eq box19941_14_gram159_checked box19941_14_gram162_checked

private def box19941_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram157_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_14_gram165_run0 : Option (Grid 12) := box19941_14_gram165_run0Rows.map Grid.ofRows
private theorem box19941_14_gram165_run0_eq : (box19941_14_gram157_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_14_gram165_run0 := by decide +kernel

private theorem box19941_14_gram165_run : box19941_14_gram157_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_14_gram165_run0 :=
  box19941_14_gram165_run0_eq

def box19941_14_gram165 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_14_gram165_checked : box19941_14_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram157_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram165_run (by decide +kernel)

def box19941_14_gram157 : Tree 12 := .split 0 0x0 3 11 (-90676120585679) box19941_14_gram158 box19941_14_gram165
private theorem box19941_14_gram157_checked : box19941_14_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram156_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram157_run box19941_14_gram157_left_eq box19941_14_gram157_right_eq box19941_14_gram158_checked box19941_14_gram165_checked

private def box19941_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram156_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_14_gram166_run0 : Option (Grid 12) := box19941_14_gram166_run0Rows.map Grid.ofRows
private theorem box19941_14_gram166_run0_eq : (box19941_14_gram156_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051)) = box19941_14_gram166_run0 := by decide +kernel

private theorem box19941_14_gram166_run : box19941_14_gram156_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051) = box19941_14_gram166_run0 :=
  box19941_14_gram166_run0_eq

private def box19941_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram166_run0 0 0 3 11 (-90676120585679) false).map Grid.toRows)
private def box19941_14_gram166_left : Option (Grid 12) := box19941_14_gram166_leftRows.map Grid.ofRows
private theorem box19941_14_gram166_left_eq : splitChild? row19941Orientation.signs box19941_14_gram166_run0 0 0 3 11 (-90676120585679) false = box19941_14_gram166_left := by decide +kernel

private def box19941_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram166_run0 0 0 3 11 (-90676120585679) true).map Grid.toRows)
private def box19941_14_gram166_right : Option (Grid 12) := box19941_14_gram166_rightRows.map Grid.ofRows
private theorem box19941_14_gram166_right_eq : splitChild? row19941Orientation.signs box19941_14_gram166_run0 0 0 3 11 (-90676120585679) true = box19941_14_gram166_right := by decide +kernel

private def box19941_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram166_left.bind (run row19941Orientation.signs 2 0xb253b731))).map Grid.toRows)
private def box19941_14_gram167_run0 : Option (Grid 12) := box19941_14_gram167_run0Rows.map Grid.ofRows
private theorem box19941_14_gram167_run0_eq : (box19941_14_gram166_left.bind (run row19941Orientation.signs 2 0xb253b731)) = box19941_14_gram167_run0 := by decide +kernel

private theorem box19941_14_gram167_run : box19941_14_gram166_left.bind (run row19941Orientation.signs 2 0xb253b731) = box19941_14_gram167_run0 :=
  box19941_14_gram167_run0_eq

private def box19941_14_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram167_run0 0 0 4 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram167_left : Option (Grid 12) := box19941_14_gram167_leftRows.map Grid.ofRows
private theorem box19941_14_gram167_left_eq : splitChild? row19941Orientation.signs box19941_14_gram167_run0 0 0 4 11 (44323107843746) false = box19941_14_gram167_left := by decide +kernel

private def box19941_14_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram167_run0 0 0 4 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram167_right : Option (Grid 12) := box19941_14_gram167_rightRows.map Grid.ofRows
private theorem box19941_14_gram167_right_eq : splitChild? row19941Orientation.signs box19941_14_gram167_run0 0 0 4 11 (44323107843746) true = box19941_14_gram167_right := by decide +kernel

private def box19941_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram167_left.bind (run row19941Orientation.signs 32 0x6052502121b560b4b054b6a365a3b2a3a263a653506263b060b4b654653264b0b680b6a76375869480a36052a632653284b064b0b6a7637550b4b754a0b380a374536052a6326532b041a0314031a630632075ba43baa1b550b4a054a8b3a5b3b7a3a253a04360526532a341b041a0415041403165206320a2b360524351a3415041a531403143baa2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_14_gram168_run0 : Option (Grid 12) := box19941_14_gram168_run0Rows.map Grid.ofRows
private theorem box19941_14_gram168_run0_eq : (box19941_14_gram167_left.bind (run row19941Orientation.signs 32 0x6052502121b560b4b054b6a365a3b2a3a263a653506263b060b4b654653264b0b680b6a76375869480a36052a632653284b064b0b6a7637550b4b754a0b380a374536052a6326532b041a0314031a630632075ba43baa1b550b4a054a8b3a5b3b7a3a253a04360526532a341b041a0415041403165206320a2b360524351a3415041a531403143baa2b5a5b4a1b454b1)) = box19941_14_gram168_run0 := by decide +kernel

private def box19941_14_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram168_run0.bind (run row19941Orientation.signs 32 0x6052502121b560b4b054b6a365a3b2a3a263a653506263b060b4b654653264b0b680b6a76375869480a36052a632653284b064b0b6a7637550b4b754a0b380a374536052a6326532b041a0314031a630))).map Grid.toRows)
private def box19941_14_gram168_run32 : Option (Grid 12) := box19941_14_gram168_run32Rows.map Grid.ofRows
private theorem box19941_14_gram168_run32_eq : (box19941_14_gram168_run0.bind (run row19941Orientation.signs 32 0x6052502121b560b4b054b6a365a3b2a3a263a653506263b060b4b654653264b0b680b6a76375869480a36052a632653284b064b0b6a7637550b4b754a0b380a374536052a6326532b041a0314031a630)) = box19941_14_gram168_run32 := by decide +kernel

private def box19941_14_gram168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram168_run32.bind (run row19941Orientation.signs 8 0x6052502121b560b4b054b6a365a3b2a3))).map Grid.toRows)
private def box19941_14_gram168_run64 : Option (Grid 12) := box19941_14_gram168_run64Rows.map Grid.ofRows
private theorem box19941_14_gram168_run64_eq : (box19941_14_gram168_run32.bind (run row19941Orientation.signs 8 0x6052502121b560b4b054b6a365a3b2a3)) = box19941_14_gram168_run64 := by decide +kernel

private theorem box19941_14_gram168_run : box19941_14_gram167_left.bind (run row19941Orientation.signs 72 0x6052502121b560b4b054b6a365a3b2a3a263a653506263b060b4b654653264b0b680b6a76375869480a36052a632653284b064b0b6a7637550b4b754a0b380a374536052a6326532b041a0314031a630632075ba43baa1b550b4a054a8b3a5b3b7a3a253a04360526532a341b041a0415041403165206320a2b360524351a3415041a531403143baa2b5a5b4a1b454b1) = box19941_14_gram168_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x6052502121b560b4b054b6a365a3b2a3a263a653506263b060b4b654653264b0b680b6a76375869480a36052a632653284b064b0b6a7637550b4b754a0b380a374536052a6326532b041a0314031a630632075ba43baa1b550b4a054a8b3a5b3b7a3a253a04360526532a341b041a0415041403165206320a2b360524351a3415041a531403143baa2b5a5b4a1b454b1 box19941_14_gram168_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x6052502121b560b4b054b6a365a3b2a3a263a653506263b060b4b654653264b0b680b6a76375869480a36052a632653284b064b0b6a7637550b4b754a0b380a374536052a6326532b041a0314031a630 box19941_14_gram168_run32_eq (box19941_14_gram168_run64_eq))

def box19941_14_gram168 : Tree 12 := .close 72 0x6052502121b560b4b054b6a365a3b2a3a263a653506263b060b4b654653264b0b680b6a76375869480a36052a632653284b064b0b6a7637550b4b754a0b380a374536052a6326532b041a0314031a630632075ba43baa1b550b4a054a8b3a5b3b7a3a253a04360526532a341b041a0415041403165206320a2b360524351a3415041a531403143baa2b5a5b4a1b454b1
private theorem box19941_14_gram168_checked : box19941_14_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram167_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram168_run (by decide +kernel)

private def box19941_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram167_right.bind (run row19941Orientation.signs 3 0xb07370b474ba))).map Grid.toRows)
private def box19941_14_gram169_run0 : Option (Grid 12) := box19941_14_gram169_run0Rows.map Grid.ofRows
private theorem box19941_14_gram169_run0_eq : (box19941_14_gram167_right.bind (run row19941Orientation.signs 3 0xb07370b474ba)) = box19941_14_gram169_run0 := by decide +kernel

private theorem box19941_14_gram169_run : box19941_14_gram167_right.bind (run row19941Orientation.signs 3 0xb07370b474ba) = box19941_14_gram169_run0 :=
  box19941_14_gram169_run0_eq

private def box19941_14_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram169_run0 0 0 1 11 (102264373771161) false).map Grid.toRows)
private def box19941_14_gram169_left : Option (Grid 12) := box19941_14_gram169_leftRows.map Grid.ofRows
private theorem box19941_14_gram169_left_eq : splitChild? row19941Orientation.signs box19941_14_gram169_run0 0 0 1 11 (102264373771161) false = box19941_14_gram169_left := by decide +kernel

private def box19941_14_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram169_run0 0 0 1 11 (102264373771161) true).map Grid.toRows)
private def box19941_14_gram169_right : Option (Grid 12) := box19941_14_gram169_rightRows.map Grid.ofRows
private theorem box19941_14_gram169_right_eq : splitChild? row19941Orientation.signs box19941_14_gram169_run0 0 0 1 11 (102264373771161) true = box19941_14_gram169_right := by decide +kernel

private def box19941_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram169_left.bind (run row19941Orientation.signs 32 0xa632a65365326320612070b3b0736052653250b1b73021306320321021b570b4a2b3b073b253a253a341b7302130321074ba70b4b07365714351b73021306120321074ba21b5a5b4a1b470b454b1b051b731))).map Grid.toRows)
private def box19941_14_gram170_run0 : Option (Grid 12) := box19941_14_gram170_run0Rows.map Grid.ofRows
private theorem box19941_14_gram170_run0_eq : (box19941_14_gram169_left.bind (run row19941Orientation.signs 32 0xa632a65365326320612070b3b0736052653250b1b73021306320321021b570b4a2b3b073b253a253a341b7302130321074ba70b4b07365714351b73021306120321074ba21b5a5b4a1b470b454b1b051b731)) = box19941_14_gram170_run0 := by decide +kernel

private def box19941_14_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram170_run0.bind (run row19941Orientation.signs 9 0xa632a65365326320612070b3b07360526532))).map Grid.toRows)
private def box19941_14_gram170_run32 : Option (Grid 12) := box19941_14_gram170_run32Rows.map Grid.ofRows
private theorem box19941_14_gram170_run32_eq : (box19941_14_gram170_run0.bind (run row19941Orientation.signs 9 0xa632a65365326320612070b3b07360526532)) = box19941_14_gram170_run32 := by decide +kernel

private theorem box19941_14_gram170_run : box19941_14_gram169_left.bind (run row19941Orientation.signs 41 0xa632a65365326320612070b3b0736052653250b1b73021306320321021b570b4a2b3b073b253a253a341b7302130321074ba70b4b07365714351b73021306120321074ba21b5a5b4a1b470b454b1b051b731) = box19941_14_gram170_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xa632a65365326320612070b3b0736052653250b1b73021306320321021b570b4a2b3b073b253a253a341b7302130321074ba70b4b07365714351b73021306120321074ba21b5a5b4a1b470b454b1b051b731 box19941_14_gram170_run0_eq (box19941_14_gram170_run32_eq)

private def box19941_14_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram170_run32 0 0 3 11 (-102264373771162) false).map Grid.toRows)
private def box19941_14_gram170_left : Option (Grid 12) := box19941_14_gram170_leftRows.map Grid.ofRows
private theorem box19941_14_gram170_left_eq : splitChild? row19941Orientation.signs box19941_14_gram170_run32 0 0 3 11 (-102264373771162) false = box19941_14_gram170_left := by decide +kernel

private def box19941_14_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram170_run32 0 0 3 11 (-102264373771162) true).map Grid.toRows)
private def box19941_14_gram170_right : Option (Grid 12) := box19941_14_gram170_rightRows.map Grid.ofRows
private theorem box19941_14_gram170_right_eq : splitChild? row19941Orientation.signs box19941_14_gram170_run32 0 0 3 11 (-102264373771162) true = box19941_14_gram170_right := by decide +kernel

private def box19941_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram170_left.bind (run row19941Orientation.signs 32 0xa3b663b5b6a5a365b654a6b3b6a3a563b653a653653264b063b0b630321021b560b4b2536052b6326532b251b680213063203210869480736052653284b064b0213063203210b6a721b56052a63250b140b1b73087b3a5b3a2b3b073b253))).map Grid.toRows)
private def box19941_14_gram171_run0 : Option (Grid 12) := box19941_14_gram171_run0Rows.map Grid.ofRows
private theorem box19941_14_gram171_run0_eq : (box19941_14_gram170_left.bind (run row19941Orientation.signs 32 0xa3b663b5b6a5a365b654a6b3b6a3a563b653a653653264b063b0b630321021b560b4b2536052b6326532b251b680213063203210869480736052653284b064b0213063203210b6a721b56052a63250b140b1b73087b3a5b3a2b3b073b253)) = box19941_14_gram171_run0 := by decide +kernel

private def box19941_14_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram171_run0.bind (run row19941Orientation.signs 15 0xa3b663b5b6a5a365b654a6b3b6a3a563b653a653653264b063b0b6303210))).map Grid.toRows)
private def box19941_14_gram171_run32 : Option (Grid 12) := box19941_14_gram171_run32Rows.map Grid.ofRows
private theorem box19941_14_gram171_run32_eq : (box19941_14_gram171_run0.bind (run row19941Orientation.signs 15 0xa3b663b5b6a5a365b654a6b3b6a3a563b653a653653264b063b0b6303210)) = box19941_14_gram171_run32 := by decide +kernel

private theorem box19941_14_gram171_run : box19941_14_gram170_left.bind (run row19941Orientation.signs 47 0xa3b663b5b6a5a365b654a6b3b6a3a563b653a653653264b063b0b630321021b560b4b2536052b6326532b251b680213063203210869480736052653284b064b0213063203210b6a721b56052a63250b140b1b73087b3a5b3a2b3b073b253) = box19941_14_gram171_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0xa3b663b5b6a5a365b654a6b3b6a3a563b653a653653264b063b0b630321021b560b4b2536052b6326532b251b680213063203210869480736052653284b064b0213063203210b6a721b56052a63250b140b1b73087b3a5b3a2b3b073b253 box19941_14_gram171_run0_eq (box19941_14_gram171_run32_eq)

def box19941_14_gram171 : Tree 12 := .close 47 0xa3b663b5b6a5a365b654a6b3b6a3a563b653a653653264b063b0b630321021b560b4b2536052b6326532b251b680213063203210869480736052653284b064b0213063203210b6a721b56052a63250b140b1b73087b3a5b3a2b3b073b253
private theorem box19941_14_gram171_checked : box19941_14_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram170_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram171_run (by decide +kernel)

private def box19941_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram170_right.bind (run row19941Orientation.signs 23 0x32a663b5a6756375a5b365b3a2b3b653b2535362b632a6326532b2516320321075bab6a721b5a5b3b253b671b730))).map Grid.toRows)
private def box19941_14_gram172_run0 : Option (Grid 12) := box19941_14_gram172_run0Rows.map Grid.ofRows
private theorem box19941_14_gram172_run0_eq : (box19941_14_gram170_right.bind (run row19941Orientation.signs 23 0x32a663b5a6756375a5b365b3a2b3b653b2535362b632a6326532b2516320321075bab6a721b5a5b3b253b671b730)) = box19941_14_gram172_run0 := by decide +kernel

private theorem box19941_14_gram172_run : box19941_14_gram170_right.bind (run row19941Orientation.signs 23 0x32a663b5a6756375a5b365b3a2b3b653b2535362b632a6326532b2516320321075bab6a721b5a5b3b253b671b730) = box19941_14_gram172_run0 :=
  box19941_14_gram172_run0_eq

def box19941_14_gram172 : Tree 12 := .close 23 0x32a663b5a6756375a5b365b3a2b3b653b2535362b632a6326532b2516320321075bab6a721b5a5b3b253b671b730
private theorem box19941_14_gram172_checked : box19941_14_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram170_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram172_run (by decide +kernel)

def box19941_14_gram170 : Tree 12 := .split 41 0xa632a65365326320612070b3b0736052653250b1b73021306320321021b570b4a2b3b073b253a253a341b7302130321074ba70b4b07365714351b73021306120321074ba21b5a5b4a1b470b454b1b051b731 3 11 (-102264373771162) box19941_14_gram171 box19941_14_gram172
private theorem box19941_14_gram170_checked : box19941_14_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram169_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram170_run box19941_14_gram170_left_eq box19941_14_gram170_right_eq box19941_14_gram171_checked box19941_14_gram172_checked

private def box19941_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram169_right.bind (run row19941Orientation.signs 22 0x6120b6a7a6536052653250b16320b073605250b1a34170b4b0736571435174baa5b4a1b470b454b1b051b731))).map Grid.toRows)
private def box19941_14_gram173_run0 : Option (Grid 12) := box19941_14_gram173_run0Rows.map Grid.ofRows
private theorem box19941_14_gram173_run0_eq : (box19941_14_gram169_right.bind (run row19941Orientation.signs 22 0x6120b6a7a6536052653250b16320b073605250b1a34170b4b0736571435174baa5b4a1b470b454b1b051b731)) = box19941_14_gram173_run0 := by decide +kernel

private theorem box19941_14_gram173_run : box19941_14_gram169_right.bind (run row19941Orientation.signs 22 0x6120b6a7a6536052653250b16320b073605250b1a34170b4b0736571435174baa5b4a1b470b454b1b051b731) = box19941_14_gram173_run0 :=
  box19941_14_gram173_run0_eq

private def box19941_14_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram173_run0 0 0 3 11 (-102264373771162) false).map Grid.toRows)
private def box19941_14_gram173_left : Option (Grid 12) := box19941_14_gram173_leftRows.map Grid.ofRows
private theorem box19941_14_gram173_left_eq : splitChild? row19941Orientation.signs box19941_14_gram173_run0 0 0 3 11 (-102264373771162) false = box19941_14_gram173_left := by decide +kernel

private def box19941_14_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram173_run0 0 0 3 11 (-102264373771162) true).map Grid.toRows)
private def box19941_14_gram173_right : Option (Grid 12) := box19941_14_gram173_rightRows.map Grid.ofRows
private theorem box19941_14_gram173_right_eq : splitChild? row19941Orientation.signs box19941_14_gram173_run0 0 0 3 11 (-102264373771162) true = box19941_14_gram173_right := by decide +kernel

private def box19941_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram173_left.bind (run row19941Orientation.signs 19 0xb654b6a36532a34164b063b0b630b6a760b3a6536052b632653263b143b150b1b671b731b031))).map Grid.toRows)
private def box19941_14_gram174_run0 : Option (Grid 12) := box19941_14_gram174_run0Rows.map Grid.ofRows
private theorem box19941_14_gram174_run0_eq : (box19941_14_gram173_left.bind (run row19941Orientation.signs 19 0xb654b6a36532a34164b063b0b630b6a760b3a6536052b632653263b143b150b1b671b731b031)) = box19941_14_gram174_run0 := by decide +kernel

private theorem box19941_14_gram174_run : box19941_14_gram173_left.bind (run row19941Orientation.signs 19 0xb654b6a36532a34164b063b0b630b6a760b3a6536052b632653263b143b150b1b671b731b031) = box19941_14_gram174_run0 :=
  box19941_14_gram174_run0_eq

def box19941_14_gram174 : Tree 12 := .close 19 0xb654b6a36532a34164b063b0b630b6a760b3a6536052b632653263b143b150b1b671b731b031
private theorem box19941_14_gram174_checked : box19941_14_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram173_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram174_run (by decide +kernel)

private def box19941_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram173_right.bind (run row19941Orientation.signs 19 0xa362a63263b0b630b620632060b3605250b1b6206320321021b560b4a2b3b073b253b671b730))).map Grid.toRows)
private def box19941_14_gram175_run0 : Option (Grid 12) := box19941_14_gram175_run0Rows.map Grid.ofRows
private theorem box19941_14_gram175_run0_eq : (box19941_14_gram173_right.bind (run row19941Orientation.signs 19 0xa362a63263b0b630b620632060b3605250b1b6206320321021b560b4a2b3b073b253b671b730)) = box19941_14_gram175_run0 := by decide +kernel

private theorem box19941_14_gram175_run : box19941_14_gram173_right.bind (run row19941Orientation.signs 19 0xa362a63263b0b630b620632060b3605250b1b6206320321021b560b4a2b3b073b253b671b730) = box19941_14_gram175_run0 :=
  box19941_14_gram175_run0_eq

def box19941_14_gram175 : Tree 12 := .close 19 0xa362a63263b0b630b620632060b3605250b1b6206320321021b560b4a2b3b073b253b671b730
private theorem box19941_14_gram175_checked : box19941_14_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram173_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram175_run (by decide +kernel)

def box19941_14_gram173 : Tree 12 := .split 22 0x6120b6a7a6536052653250b16320b073605250b1a34170b4b0736571435174baa5b4a1b470b454b1b051b731 3 11 (-102264373771162) box19941_14_gram174 box19941_14_gram175
private theorem box19941_14_gram173_checked : box19941_14_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram169_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram173_run box19941_14_gram173_left_eq box19941_14_gram173_right_eq box19941_14_gram174_checked box19941_14_gram175_checked

def box19941_14_gram169 : Tree 12 := .split 3 0xb07370b474ba 1 11 (102264373771161) box19941_14_gram170 box19941_14_gram173
private theorem box19941_14_gram169_checked : box19941_14_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram167_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram169_run box19941_14_gram169_left_eq box19941_14_gram169_right_eq box19941_14_gram170_checked box19941_14_gram173_checked

def box19941_14_gram167 : Tree 12 := .split 2 0xb253b731 4 11 (44323107843746) box19941_14_gram168 box19941_14_gram169
private theorem box19941_14_gram167_checked : box19941_14_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram166_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram167_run box19941_14_gram167_left_eq box19941_14_gram167_right_eq box19941_14_gram168_checked box19941_14_gram169_checked

private def box19941_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram166_right.bind (run row19941Orientation.signs 21 0xa362a63263203210a27621b5a2b372b3a653b25353626052a5326532502121306320321021b5a2b3b253))).map Grid.toRows)
private def box19941_14_gram176_run0 : Option (Grid 12) := box19941_14_gram176_run0Rows.map Grid.ofRows
private theorem box19941_14_gram176_run0_eq : (box19941_14_gram166_right.bind (run row19941Orientation.signs 21 0xa362a63263203210a27621b5a2b372b3a653b25353626052a5326532502121306320321021b5a2b3b253)) = box19941_14_gram176_run0 := by decide +kernel

private theorem box19941_14_gram176_run : box19941_14_gram166_right.bind (run row19941Orientation.signs 21 0xa362a63263203210a27621b5a2b372b3a653b25353626052a5326532502121306320321021b5a2b3b253) = box19941_14_gram176_run0 :=
  box19941_14_gram176_run0_eq

def box19941_14_gram176 : Tree 12 := .close 21 0xa362a63263203210a27621b5a2b372b3a653b25353626052a5326532502121306320321021b5a2b3b253
private theorem box19941_14_gram176_checked : box19941_14_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram166_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram176_run (by decide +kernel)

def box19941_14_gram166 : Tree 12 := .split 8 0xa3414351a2b5a1b4b25354b1b251b051 3 11 (-90676120585679) box19941_14_gram167 box19941_14_gram176
private theorem box19941_14_gram166_checked : box19941_14_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram156_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram166_run box19941_14_gram166_left_eq box19941_14_gram166_right_eq box19941_14_gram167_checked box19941_14_gram176_checked

def box19941_14_gram156 : Tree 12 := .split 0 0x0 1 11 (90676120585678) box19941_14_gram157 box19941_14_gram166
private theorem box19941_14_gram156_checked : box19941_14_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram155_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram156_run box19941_14_gram156_left_eq box19941_14_gram156_right_eq box19941_14_gram157_checked box19941_14_gram166_checked

private def box19941_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram155_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_14_gram177_run0 : Option (Grid 12) := box19941_14_gram177_run0Rows.map Grid.ofRows
private theorem box19941_14_gram177_run0_eq : (box19941_14_gram155_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_14_gram177_run0 := by decide +kernel

private theorem box19941_14_gram177_run : box19941_14_gram155_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_14_gram177_run0 :=
  box19941_14_gram177_run0_eq

private def box19941_14_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram177_run0 0 0 1 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram177_left : Option (Grid 12) := box19941_14_gram177_leftRows.map Grid.ofRows
private theorem box19941_14_gram177_left_eq : splitChild? row19941Orientation.signs box19941_14_gram177_run0 0 0 1 11 (90676120585678) false = box19941_14_gram177_left := by decide +kernel

private def box19941_14_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram177_run0 0 0 1 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram177_right : Option (Grid 12) := box19941_14_gram177_rightRows.map Grid.ofRows
private theorem box19941_14_gram177_right_eq : splitChild? row19941Orientation.signs box19941_14_gram177_run0 0 0 1 11 (90676120585678) true = box19941_14_gram177_right := by decide +kernel

private theorem box19941_14_gram178_run : box19941_14_gram177_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram177_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram177_left

private def box19941_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram177_left 0 0 3 11 (-90676120585679) false).map Grid.toRows)
private def box19941_14_gram178_left : Option (Grid 12) := box19941_14_gram178_leftRows.map Grid.ofRows
private theorem box19941_14_gram178_left_eq : splitChild? row19941Orientation.signs box19941_14_gram177_left 0 0 3 11 (-90676120585679) false = box19941_14_gram178_left := by decide +kernel

private def box19941_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram177_left 0 0 3 11 (-90676120585679) true).map Grid.toRows)
private def box19941_14_gram178_right : Option (Grid 12) := box19941_14_gram178_rightRows.map Grid.ofRows
private theorem box19941_14_gram178_right_eq : splitChild? row19941Orientation.signs box19941_14_gram177_left 0 0 3 11 (-90676120585679) true = box19941_14_gram178_right := by decide +kernel

private def box19941_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram178_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_14_gram179_run0 : Option (Grid 12) := box19941_14_gram179_run0Rows.map Grid.ofRows
private theorem box19941_14_gram179_run0_eq : (box19941_14_gram178_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_14_gram179_run0 := by decide +kernel

private theorem box19941_14_gram179_run : box19941_14_gram178_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_14_gram179_run0 :=
  box19941_14_gram179_run0_eq

private def box19941_14_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram179_run0 0 0 4 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram179_left : Option (Grid 12) := box19941_14_gram179_leftRows.map Grid.ofRows
private theorem box19941_14_gram179_left_eq : splitChild? row19941Orientation.signs box19941_14_gram179_run0 0 0 4 11 (90676120585678) false = box19941_14_gram179_left := by decide +kernel

private def box19941_14_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram179_run0 0 0 4 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram179_right : Option (Grid 12) := box19941_14_gram179_rightRows.map Grid.ofRows
private theorem box19941_14_gram179_right_eq : splitChild? row19941Orientation.signs box19941_14_gram179_run0 0 0 4 11 (90676120585678) true = box19941_14_gram179_right := by decide +kernel

private def box19941_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram179_left.bind (run row19941Orientation.signs 30 0xba71b74174bab7a1b74174ba71bab74174bab74174bab75474bab75475ba74bab75475ba74bab75475ba74bab75474bab75475baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_14_gram180_run0 : Option (Grid 12) := box19941_14_gram180_run0Rows.map Grid.ofRows
private theorem box19941_14_gram180_run0_eq : (box19941_14_gram179_left.bind (run row19941Orientation.signs 30 0xba71b74174bab7a1b74174ba71bab74174bab74174bab75474bab75475ba74bab75475ba74bab75475ba74bab75474bab75475baa5b4a1b474b154b1)) = box19941_14_gram180_run0 := by decide +kernel

private theorem box19941_14_gram180_run : box19941_14_gram179_left.bind (run row19941Orientation.signs 30 0xba71b74174bab7a1b74174ba71bab74174bab74174bab75474bab75475ba74bab75475ba74bab75475ba74bab75474bab75475baa5b4a1b474b154b1) = box19941_14_gram180_run0 :=
  box19941_14_gram180_run0_eq

def box19941_14_gram180 : Tree 12 := .close 30 0xba71b74174bab7a1b74174ba71bab74174bab74174bab75474bab75475ba74bab75475ba74bab75475ba74bab75474bab75475baa5b4a1b474b154b1
private theorem box19941_14_gram180_checked : box19941_14_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram179_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram180_run (by decide +kernel)

private def box19941_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram179_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4))).map Grid.toRows)
private def box19941_14_gram181_run0 : Option (Grid 12) := box19941_14_gram181_run0Rows.map Grid.ofRows
private theorem box19941_14_gram181_run0_eq : (box19941_14_gram179_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4)) = box19941_14_gram181_run0 := by decide +kernel

private theorem box19941_14_gram181_run : box19941_14_gram179_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4) = box19941_14_gram181_run0 :=
  box19941_14_gram181_run0_eq

def box19941_14_gram181 : Tree 12 := .close 8 0xb7a474b1b7a1b74174bab74174baa1b4
private theorem box19941_14_gram181_checked : box19941_14_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram179_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram181_run (by decide +kernel)

def box19941_14_gram179 : Tree 12 := .split 2 0x74bab731 4 11 (90676120585678) box19941_14_gram180 box19941_14_gram181
private theorem box19941_14_gram179_checked : box19941_14_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram178_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram179_run box19941_14_gram179_left_eq box19941_14_gram179_right_eq box19941_14_gram180_checked box19941_14_gram181_checked

private def box19941_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram178_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_14_gram182_run0 : Option (Grid 12) := box19941_14_gram182_run0Rows.map Grid.ofRows
private theorem box19941_14_gram182_run0_eq : (box19941_14_gram178_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_14_gram182_run0 := by decide +kernel

private theorem box19941_14_gram182_run : box19941_14_gram178_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_14_gram182_run0 :=
  box19941_14_gram182_run0_eq

def box19941_14_gram182 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_14_gram182_checked : box19941_14_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram178_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram182_run (by decide +kernel)

def box19941_14_gram178 : Tree 12 := .split 0 0x0 3 11 (-90676120585679) box19941_14_gram179 box19941_14_gram182
private theorem box19941_14_gram178_checked : box19941_14_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram177_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram178_run box19941_14_gram178_left_eq box19941_14_gram178_right_eq box19941_14_gram179_checked box19941_14_gram182_checked

private def box19941_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram177_right.bind (run row19941Orientation.signs 5 0xa2b5a1b4a5b1b251b051))).map Grid.toRows)
private def box19941_14_gram183_run0 : Option (Grid 12) := box19941_14_gram183_run0Rows.map Grid.ofRows
private theorem box19941_14_gram183_run0_eq : (box19941_14_gram177_right.bind (run row19941Orientation.signs 5 0xa2b5a1b4a5b1b251b051)) = box19941_14_gram183_run0 := by decide +kernel

private theorem box19941_14_gram183_run : box19941_14_gram177_right.bind (run row19941Orientation.signs 5 0xa2b5a1b4a5b1b251b051) = box19941_14_gram183_run0 :=
  box19941_14_gram183_run0_eq

private def box19941_14_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram183_run0 0 0 3 11 (-90676120585679) false).map Grid.toRows)
private def box19941_14_gram183_left : Option (Grid 12) := box19941_14_gram183_leftRows.map Grid.ofRows
private theorem box19941_14_gram183_left_eq : splitChild? row19941Orientation.signs box19941_14_gram183_run0 0 0 3 11 (-90676120585679) false = box19941_14_gram183_left := by decide +kernel

private def box19941_14_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram183_run0 0 0 3 11 (-90676120585679) true).map Grid.toRows)
private def box19941_14_gram183_right : Option (Grid 12) := box19941_14_gram183_rightRows.map Grid.ofRows
private theorem box19941_14_gram183_right_eq : splitChild? row19941Orientation.signs box19941_14_gram183_run0 0 0 3 11 (-90676120585679) true = box19941_14_gram183_right := by decide +kernel

private def box19941_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram183_left.bind (run row19941Orientation.signs 32 0x74bab74174bab74174bab74174bab74174ba6532b741632074ba605250b1b74174bab073b74174ba70b46571b74174bab73070b4b07370b4b073708174ba87b381b3b253b731))).map Grid.toRows)
private def box19941_14_gram184_run0 : Option (Grid 12) := box19941_14_gram184_run0Rows.map Grid.ofRows
private theorem box19941_14_gram184_run0_eq : (box19941_14_gram183_left.bind (run row19941Orientation.signs 32 0x74bab74174bab74174bab74174bab74174ba6532b741632074ba605250b1b74174bab073b74174ba70b46571b74174bab73070b4b07370b4b073708174ba87b381b3b253b731)) = box19941_14_gram184_run0 := by decide +kernel

private def box19941_14_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram184_run0.bind (run row19941Orientation.signs 3 0x74bab74174ba))).map Grid.toRows)
private def box19941_14_gram184_run32 : Option (Grid 12) := box19941_14_gram184_run32Rows.map Grid.ofRows
private theorem box19941_14_gram184_run32_eq : (box19941_14_gram184_run0.bind (run row19941Orientation.signs 3 0x74bab74174ba)) = box19941_14_gram184_run32 := by decide +kernel

private theorem box19941_14_gram184_run : box19941_14_gram183_left.bind (run row19941Orientation.signs 35 0x74bab74174bab74174bab74174bab74174ba6532b741632074ba605250b1b74174bab073b74174ba70b46571b74174bab73070b4b07370b4b073708174ba87b381b3b253b731) = box19941_14_gram184_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x74bab74174bab74174bab74174bab74174ba6532b741632074ba605250b1b74174bab073b74174ba70b46571b74174bab73070b4b07370b4b073708174ba87b381b3b253b731 box19941_14_gram184_run0_eq (box19941_14_gram184_run32_eq)

private def box19941_14_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram184_run32 0 0 4 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram184_left : Option (Grid 12) := box19941_14_gram184_leftRows.map Grid.ofRows
private theorem box19941_14_gram184_left_eq : splitChild? row19941Orientation.signs box19941_14_gram184_run32 0 0 4 11 (90676120585678) false = box19941_14_gram184_left := by decide +kernel

private def box19941_14_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram184_run32 0 0 4 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram184_right : Option (Grid 12) := box19941_14_gram184_rightRows.map Grid.ofRows
private theorem box19941_14_gram184_right_eq : splitChild? row19941Orientation.signs box19941_14_gram184_run32 0 0 4 11 (90676120585678) true = box19941_14_gram184_right := by decide +kernel

private def box19941_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram184_left.bind (run row19941Orientation.signs 32 0x3120219661b561b49174b632653264b192719761726163b074bab6a761b460b49174b6536152b632653264b1b671b74174bab6a7637597b475b461b491a4a974a6536152653264b1b671b74174baa3b7b6a7637575b4a65361526532b74174ba71baa3b76375a5b475b4a1b454b1b741))).map Grid.toRows)
private def box19941_14_gram185_run0 : Option (Grid 12) := box19941_14_gram185_run0Rows.map Grid.ofRows
private theorem box19941_14_gram185_run0_eq : (box19941_14_gram184_left.bind (run row19941Orientation.signs 32 0x3120219661b561b49174b632653264b192719761726163b074bab6a761b460b49174b6536152b632653264b1b671b74174bab6a7637597b475b461b491a4a974a6536152653264b1b671b74174baa3b7b6a7637575b4a65361526532b74174ba71baa3b76375a5b475b4a1b454b1b741)) = box19941_14_gram185_run0 := by decide +kernel

private def box19941_14_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram185_run0.bind (run row19941Orientation.signs 24 0x3120219661b561b49174b632653264b192719761726163b074bab6a761b460b49174b6536152b632653264b1b671b741))).map Grid.toRows)
private def box19941_14_gram185_run32 : Option (Grid 12) := box19941_14_gram185_run32Rows.map Grid.ofRows
private theorem box19941_14_gram185_run32_eq : (box19941_14_gram185_run0.bind (run row19941Orientation.signs 24 0x3120219661b561b49174b632653264b192719761726163b074bab6a761b460b49174b6536152b632653264b1b671b741)) = box19941_14_gram185_run32 := by decide +kernel

private theorem box19941_14_gram185_run : box19941_14_gram184_left.bind (run row19941Orientation.signs 56 0x3120219661b561b49174b632653264b192719761726163b074bab6a761b460b49174b6536152b632653264b1b671b74174bab6a7637597b475b461b491a4a974a6536152653264b1b671b74174baa3b7b6a7637575b4a65361526532b74174ba71baa3b76375a5b475b4a1b454b1b741) = box19941_14_gram185_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x3120219661b561b49174b632653264b192719761726163b074bab6a761b460b49174b6536152b632653264b1b671b74174bab6a7637597b475b461b491a4a974a6536152653264b1b671b74174baa3b7b6a7637575b4a65361526532b74174ba71baa3b76375a5b475b4a1b454b1b741 box19941_14_gram185_run0_eq (box19941_14_gram185_run32_eq)

def box19941_14_gram185 : Tree 12 := .close 56 0x3120219661b561b49174b632653264b192719761726163b074bab6a761b460b49174b6536152b632653264b1b671b74174bab6a7637597b475b461b491a4a974a6536152653264b1b671b74174baa3b7b6a7637575b4a65361526532b74174ba71baa3b76375a5b475b4a1b454b1b741
private theorem box19941_14_gram185_checked : box19941_14_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram184_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram185_run (by decide +kernel)

private def box19941_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram184_right.bind (run row19941Orientation.signs 21 0x61a7a1b461b4b674a674b47164b0612074bab6a764a7a653b671b74174ba71baa3b7a5b4a1b454b1b741))).map Grid.toRows)
private def box19941_14_gram186_run0 : Option (Grid 12) := box19941_14_gram186_run0Rows.map Grid.ofRows
private theorem box19941_14_gram186_run0_eq : (box19941_14_gram184_right.bind (run row19941Orientation.signs 21 0x61a7a1b461b4b674a674b47164b0612074bab6a764a7a653b671b74174ba71baa3b7a5b4a1b454b1b741)) = box19941_14_gram186_run0 := by decide +kernel

private theorem box19941_14_gram186_run : box19941_14_gram184_right.bind (run row19941Orientation.signs 21 0x61a7a1b461b4b674a674b47164b0612074bab6a764a7a653b671b74174ba71baa3b7a5b4a1b454b1b741) = box19941_14_gram186_run0 :=
  box19941_14_gram186_run0_eq

def box19941_14_gram186 : Tree 12 := .close 21 0x61a7a1b461b4b674a674b47164b0612074bab6a764a7a653b671b74174ba71baa3b7a5b4a1b454b1b741
private theorem box19941_14_gram186_checked : box19941_14_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram184_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram186_run (by decide +kernel)

def box19941_14_gram184 : Tree 12 := .split 35 0x74bab74174bab74174bab74174bab74174ba6532b741632074ba605250b1b74174bab073b74174ba70b46571b74174bab73070b4b07370b4b073708174ba87b381b3b253b731 4 11 (90676120585678) box19941_14_gram185 box19941_14_gram186
private theorem box19941_14_gram184_checked : box19941_14_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram183_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram184_run box19941_14_gram184_left_eq box19941_14_gram184_right_eq box19941_14_gram185_checked box19941_14_gram186_checked

private def box19941_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram183_right.bind (run row19941Orientation.signs 23 0xb3a7a365a5b3a6535362b73265327231a3216320321021b5b253536260526532a2b1502121306320321021b5b253))).map Grid.toRows)
private def box19941_14_gram187_run0 : Option (Grid 12) := box19941_14_gram187_run0Rows.map Grid.ofRows
private theorem box19941_14_gram187_run0_eq : (box19941_14_gram183_right.bind (run row19941Orientation.signs 23 0xb3a7a365a5b3a6535362b73265327231a3216320321021b5b253536260526532a2b1502121306320321021b5b253)) = box19941_14_gram187_run0 := by decide +kernel

private theorem box19941_14_gram187_run : box19941_14_gram183_right.bind (run row19941Orientation.signs 23 0xb3a7a365a5b3a6535362b73265327231a3216320321021b5b253536260526532a2b1502121306320321021b5b253) = box19941_14_gram187_run0 :=
  box19941_14_gram187_run0_eq

def box19941_14_gram187 : Tree 12 := .close 23 0xb3a7a365a5b3a6535362b73265327231a3216320321021b5b253536260526532a2b1502121306320321021b5b253
private theorem box19941_14_gram187_checked : box19941_14_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram183_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram187_run (by decide +kernel)

def box19941_14_gram183 : Tree 12 := .split 5 0xa2b5a1b4a5b1b251b051 3 11 (-90676120585679) box19941_14_gram184 box19941_14_gram187
private theorem box19941_14_gram183_checked : box19941_14_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram177_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram183_run box19941_14_gram183_left_eq box19941_14_gram183_right_eq box19941_14_gram184_checked box19941_14_gram187_checked

def box19941_14_gram177 : Tree 12 := .split 1 0xa1b4 1 11 (90676120585678) box19941_14_gram178 box19941_14_gram183
private theorem box19941_14_gram177_checked : box19941_14_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram155_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram177_run box19941_14_gram177_left_eq box19941_14_gram177_right_eq box19941_14_gram178_checked box19941_14_gram183_checked

def box19941_14_gram155 : Tree 12 := .split 0 0x0 4 11 (67499614214712) box19941_14_gram156 box19941_14_gram177
private theorem box19941_14_gram155_checked : box19941_14_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram139_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram155_run box19941_14_gram155_left_eq box19941_14_gram155_right_eq box19941_14_gram156_checked box19941_14_gram177_checked

def box19941_14_gram139 : Tree 12 := .split 0 0x0 1 11 (67499614214712) box19941_14_gram140 box19941_14_gram155
private theorem box19941_14_gram139_checked : box19941_14_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram138_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram139_run box19941_14_gram139_left_eq box19941_14_gram139_right_eq box19941_14_gram140_checked box19941_14_gram155_checked

private def box19941_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram138_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_14_gram188_run0 : Option (Grid 12) := box19941_14_gram188_run0Rows.map Grid.ofRows
private theorem box19941_14_gram188_run0_eq : (box19941_14_gram138_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_14_gram188_run0 := by decide +kernel

private theorem box19941_14_gram188_run : box19941_14_gram138_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_14_gram188_run0 :=
  box19941_14_gram188_run0_eq

def box19941_14_gram188 : Tree 12 := .close 2 0xb253b231
private theorem box19941_14_gram188_checked : box19941_14_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram138_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram188_run (by decide +kernel)

def box19941_14_gram138 : Tree 12 := .split 0 0x0 3 11 (-67499614214713) box19941_14_gram139 box19941_14_gram188
private theorem box19941_14_gram138_checked : box19941_14_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram137_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram138_run box19941_14_gram138_left_eq box19941_14_gram138_right_eq box19941_14_gram139_checked box19941_14_gram188_checked

private theorem box19941_14_gram189_run : box19941_14_gram137_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram137_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram137_right

private def box19941_14_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram137_right 0 0 3 11 (-67499614214713) false).map Grid.toRows)
private def box19941_14_gram189_left : Option (Grid 12) := box19941_14_gram189_leftRows.map Grid.ofRows
private theorem box19941_14_gram189_left_eq : splitChild? row19941Orientation.signs box19941_14_gram137_right 0 0 3 11 (-67499614214713) false = box19941_14_gram189_left := by decide +kernel

private def box19941_14_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram137_right 0 0 3 11 (-67499614214713) true).map Grid.toRows)
private def box19941_14_gram189_right : Option (Grid 12) := box19941_14_gram189_rightRows.map Grid.ofRows
private theorem box19941_14_gram189_right_eq : splitChild? row19941Orientation.signs box19941_14_gram137_right 0 0 3 11 (-67499614214713) true = box19941_14_gram189_right := by decide +kernel

private theorem box19941_14_gram190_run : box19941_14_gram189_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram189_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram189_left

private def box19941_14_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram189_left 0 0 4 11 (160205639698576) false).map Grid.toRows)
private def box19941_14_gram190_left : Option (Grid 12) := box19941_14_gram190_leftRows.map Grid.ofRows
private theorem box19941_14_gram190_left_eq : splitChild? row19941Orientation.signs box19941_14_gram189_left 0 0 4 11 (160205639698576) false = box19941_14_gram190_left := by decide +kernel

private def box19941_14_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram189_left 0 0 4 11 (160205639698576) true).map Grid.toRows)
private def box19941_14_gram190_right : Option (Grid 12) := box19941_14_gram190_rightRows.map Grid.ofRows
private theorem box19941_14_gram190_right_eq : splitChild? row19941Orientation.signs box19941_14_gram189_left 0 0 4 11 (160205639698576) true = box19941_14_gram190_right := by decide +kernel

private theorem box19941_14_gram191_run : box19941_14_gram190_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram190_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram190_left

private def box19941_14_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram190_left 0 0 1 11 (67499614214712) false).map Grid.toRows)
private def box19941_14_gram191_left : Option (Grid 12) := box19941_14_gram191_leftRows.map Grid.ofRows
private theorem box19941_14_gram191_left_eq : splitChild? row19941Orientation.signs box19941_14_gram190_left 0 0 1 11 (67499614214712) false = box19941_14_gram191_left := by decide +kernel

private def box19941_14_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram190_left 0 0 1 11 (67499614214712) true).map Grid.toRows)
private def box19941_14_gram191_right : Option (Grid 12) := box19941_14_gram191_rightRows.map Grid.ofRows
private theorem box19941_14_gram191_right_eq : splitChild? row19941Orientation.signs box19941_14_gram190_left 0 0 1 11 (67499614214712) true = box19941_14_gram191_right := by decide +kernel

private theorem box19941_14_gram192_run : box19941_14_gram191_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram191_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram191_left

private def box19941_14_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram191_left 0 0 1 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram192_left : Option (Grid 12) := box19941_14_gram192_leftRows.map Grid.ofRows
private theorem box19941_14_gram192_left_eq : splitChild? row19941Orientation.signs box19941_14_gram191_left 0 0 1 11 (44323107843746) false = box19941_14_gram192_left := by decide +kernel

private def box19941_14_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram191_left 0 0 1 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram192_right : Option (Grid 12) := box19941_14_gram192_rightRows.map Grid.ofRows
private theorem box19941_14_gram192_right_eq : splitChild? row19941Orientation.signs box19941_14_gram191_left 0 0 1 11 (44323107843746) true = box19941_14_gram192_right := by decide +kernel

private def box19941_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram192_left.bind (run row19941Orientation.signs 19 0x4321213043b542b532b554b3b45343b1532143212130b31043b542b532b5b05254b1b231b031))).map Grid.toRows)
private def box19941_14_gram193_run0 : Option (Grid 12) := box19941_14_gram193_run0Rows.map Grid.ofRows
private theorem box19941_14_gram193_run0_eq : (box19941_14_gram192_left.bind (run row19941Orientation.signs 19 0x4321213043b542b532b554b3b45343b1532143212130b31043b542b532b5b05254b1b231b031)) = box19941_14_gram193_run0 := by decide +kernel

private theorem box19941_14_gram193_run : box19941_14_gram192_left.bind (run row19941Orientation.signs 19 0x4321213043b542b532b554b3b45343b1532143212130b31043b542b532b5b05254b1b231b031) = box19941_14_gram193_run0 :=
  box19941_14_gram193_run0_eq

def box19941_14_gram193 : Tree 12 := .close 19 0x4321213043b542b532b554b3b45343b1532143212130b31043b542b532b5b05254b1b231b031
private theorem box19941_14_gram193_checked : box19941_14_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram192_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram193_run (by decide +kernel)

private def box19941_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram192_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_14_gram194_run0 : Option (Grid 12) := box19941_14_gram194_run0Rows.map Grid.ofRows
private theorem box19941_14_gram194_run0_eq : (box19941_14_gram192_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_14_gram194_run0 := by decide +kernel

private theorem box19941_14_gram194_run : box19941_14_gram192_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_14_gram194_run0 :=
  box19941_14_gram194_run0_eq

private def box19941_14_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram194_run0 0 0 3 11 (-90676120585679) false).map Grid.toRows)
private def box19941_14_gram194_left : Option (Grid 12) := box19941_14_gram194_leftRows.map Grid.ofRows
private theorem box19941_14_gram194_left_eq : splitChild? row19941Orientation.signs box19941_14_gram194_run0 0 0 3 11 (-90676120585679) false = box19941_14_gram194_left := by decide +kernel

private def box19941_14_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram194_run0 0 0 3 11 (-90676120585679) true).map Grid.toRows)
private def box19941_14_gram194_right : Option (Grid 12) := box19941_14_gram194_rightRows.map Grid.ofRows
private theorem box19941_14_gram194_right_eq : splitChild? row19941Orientation.signs box19941_14_gram194_run0 0 0 3 11 (-90676120585679) true = box19941_14_gram194_right := by decide +kernel

private theorem box19941_14_gram195_run : box19941_14_gram194_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram194_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram194_left

private def box19941_14_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram194_left 0 0 4 11 (137029133327610) false).map Grid.toRows)
private def box19941_14_gram195_left : Option (Grid 12) := box19941_14_gram195_leftRows.map Grid.ofRows
private theorem box19941_14_gram195_left_eq : splitChild? row19941Orientation.signs box19941_14_gram194_left 0 0 4 11 (137029133327610) false = box19941_14_gram195_left := by decide +kernel

private def box19941_14_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram194_left 0 0 4 11 (137029133327610) true).map Grid.toRows)
private def box19941_14_gram195_right : Option (Grid 12) := box19941_14_gram195_rightRows.map Grid.ofRows
private theorem box19941_14_gram195_right_eq : splitChild? row19941Orientation.signs box19941_14_gram194_left 0 0 4 11 (137029133327610) true = box19941_14_gram195_right := by decide +kernel

private def box19941_14_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram195_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_14_gram196_run0 : Option (Grid 12) := box19941_14_gram196_run0Rows.map Grid.ofRows
private theorem box19941_14_gram196_run0_eq : (box19941_14_gram195_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4)) = box19941_14_gram196_run0 := by decide +kernel

private theorem box19941_14_gram196_run : box19941_14_gram195_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4) = box19941_14_gram196_run0 :=
  box19941_14_gram196_run0_eq

def box19941_14_gram196 : Tree 12 := .close 5 0x10b3b07370b1b7a1a1b4
private theorem box19941_14_gram196_checked : box19941_14_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram195_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram196_run (by decide +kernel)

private def box19941_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram195_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_14_gram197_run0 : Option (Grid 12) := box19941_14_gram197_run0Rows.map Grid.ofRows
private theorem box19941_14_gram197_run0_eq : (box19941_14_gram195_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4)) = box19941_14_gram197_run0 := by decide +kernel

private theorem box19941_14_gram197_run : box19941_14_gram195_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4) = box19941_14_gram197_run0 :=
  box19941_14_gram197_run0_eq

def box19941_14_gram197 : Tree 12 := .close 5 0x10b3b07370b1b7a1a1b4
private theorem box19941_14_gram197_checked : box19941_14_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram195_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram197_run (by decide +kernel)

def box19941_14_gram195 : Tree 12 := .split 0 0x0 4 11 (137029133327610) box19941_14_gram196 box19941_14_gram197
private theorem box19941_14_gram195_checked : box19941_14_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram194_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram195_run box19941_14_gram195_left_eq box19941_14_gram195_right_eq box19941_14_gram196_checked box19941_14_gram197_checked

private def box19941_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram194_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram198_run0 : Option (Grid 12) := box19941_14_gram198_run0Rows.map Grid.ofRows
private theorem box19941_14_gram198_run0_eq : (box19941_14_gram194_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram198_run0 := by decide +kernel

private theorem box19941_14_gram198_run : box19941_14_gram194_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram198_run0 :=
  box19941_14_gram198_run0_eq

def box19941_14_gram198 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram198_checked : box19941_14_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram194_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram198_run (by decide +kernel)

def box19941_14_gram194 : Tree 12 := .split 1 0xb051 3 11 (-90676120585679) box19941_14_gram195 box19941_14_gram198
private theorem box19941_14_gram194_checked : box19941_14_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram192_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram194_run box19941_14_gram194_left_eq box19941_14_gram194_right_eq box19941_14_gram195_checked box19941_14_gram198_checked

def box19941_14_gram192 : Tree 12 := .split 0 0x0 1 11 (44323107843746) box19941_14_gram193 box19941_14_gram194
private theorem box19941_14_gram192_checked : box19941_14_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram191_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram192_run box19941_14_gram192_left_eq box19941_14_gram192_right_eq box19941_14_gram193_checked box19941_14_gram194_checked

private theorem box19941_14_gram199_run : box19941_14_gram191_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram191_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram191_right

private def box19941_14_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram191_right 0 0 1 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram199_left : Option (Grid 12) := box19941_14_gram199_leftRows.map Grid.ofRows
private theorem box19941_14_gram199_left_eq : splitChild? row19941Orientation.signs box19941_14_gram191_right 0 0 1 11 (90676120585678) false = box19941_14_gram199_left := by decide +kernel

private def box19941_14_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram191_right 0 0 1 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram199_right : Option (Grid 12) := box19941_14_gram199_rightRows.map Grid.ofRows
private theorem box19941_14_gram199_right_eq : splitChild? row19941Orientation.signs box19941_14_gram191_right 0 0 1 11 (90676120585678) true = box19941_14_gram199_right := by decide +kernel

private def box19941_14_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram199_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_14_gram200_run0 : Option (Grid 12) := box19941_14_gram200_run0Rows.map Grid.ofRows
private theorem box19941_14_gram200_run0_eq : (box19941_14_gram199_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_14_gram200_run0 := by decide +kernel

private theorem box19941_14_gram200_run : box19941_14_gram199_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_14_gram200_run0 :=
  box19941_14_gram200_run0_eq

private def box19941_14_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram200_run0 0 0 3 11 (-90676120585679) false).map Grid.toRows)
private def box19941_14_gram200_left : Option (Grid 12) := box19941_14_gram200_leftRows.map Grid.ofRows
private theorem box19941_14_gram200_left_eq : splitChild? row19941Orientation.signs box19941_14_gram200_run0 0 0 3 11 (-90676120585679) false = box19941_14_gram200_left := by decide +kernel

private def box19941_14_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram200_run0 0 0 3 11 (-90676120585679) true).map Grid.toRows)
private def box19941_14_gram200_right : Option (Grid 12) := box19941_14_gram200_rightRows.map Grid.ofRows
private theorem box19941_14_gram200_right_eq : splitChild? row19941Orientation.signs box19941_14_gram200_run0 0 0 3 11 (-90676120585679) true = box19941_14_gram200_right := by decide +kernel

private def box19941_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram200_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_14_gram201_run0 : Option (Grid 12) := box19941_14_gram201_run0Rows.map Grid.ofRows
private theorem box19941_14_gram201_run0_eq : (box19941_14_gram200_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_14_gram201_run0 := by decide +kernel

private theorem box19941_14_gram201_run : box19941_14_gram200_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_14_gram201_run0 :=
  box19941_14_gram201_run0_eq

def box19941_14_gram201 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_14_gram201_checked : box19941_14_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram200_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram201_run (by decide +kernel)

private def box19941_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram200_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_14_gram202_run0 : Option (Grid 12) := box19941_14_gram202_run0Rows.map Grid.ofRows
private theorem box19941_14_gram202_run0_eq : (box19941_14_gram200_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_14_gram202_run0 := by decide +kernel

private theorem box19941_14_gram202_run : box19941_14_gram200_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_14_gram202_run0 :=
  box19941_14_gram202_run0_eq

def box19941_14_gram202 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_14_gram202_checked : box19941_14_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram200_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram202_run (by decide +kernel)

def box19941_14_gram200 : Tree 12 := .split 1 0xa1b4 3 11 (-90676120585679) box19941_14_gram201 box19941_14_gram202
private theorem box19941_14_gram200_checked : box19941_14_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram199_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram200_run box19941_14_gram200_left_eq box19941_14_gram200_right_eq box19941_14_gram201_checked box19941_14_gram202_checked

private def box19941_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram199_right.bind (run row19941Orientation.signs 12 0x74b1b471b74174ba71bab7a1b74174bab74174baa1b4b731))).map Grid.toRows)
private def box19941_14_gram203_run0 : Option (Grid 12) := box19941_14_gram203_run0Rows.map Grid.ofRows
private theorem box19941_14_gram203_run0_eq : (box19941_14_gram199_right.bind (run row19941Orientation.signs 12 0x74b1b471b74174ba71bab7a1b74174bab74174baa1b4b731)) = box19941_14_gram203_run0 := by decide +kernel

private theorem box19941_14_gram203_run : box19941_14_gram199_right.bind (run row19941Orientation.signs 12 0x74b1b471b74174ba71bab7a1b74174bab74174baa1b4b731) = box19941_14_gram203_run0 :=
  box19941_14_gram203_run0_eq

def box19941_14_gram203 : Tree 12 := .close 12 0x74b1b471b74174ba71bab7a1b74174bab74174baa1b4b731
private theorem box19941_14_gram203_checked : box19941_14_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram199_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram203_run (by decide +kernel)

def box19941_14_gram199 : Tree 12 := .split 0 0x0 1 11 (90676120585678) box19941_14_gram200 box19941_14_gram203
private theorem box19941_14_gram199_checked : box19941_14_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram191_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram199_run box19941_14_gram199_left_eq box19941_14_gram199_right_eq box19941_14_gram200_checked box19941_14_gram203_checked

def box19941_14_gram191 : Tree 12 := .split 0 0x0 1 11 (67499614214712) box19941_14_gram192 box19941_14_gram199
private theorem box19941_14_gram191_checked : box19941_14_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram190_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram191_run box19941_14_gram191_left_eq box19941_14_gram191_right_eq box19941_14_gram192_checked box19941_14_gram199_checked

private def box19941_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram190_right.bind (run row19941Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box19941_14_gram204_run0 : Option (Grid 12) := box19941_14_gram204_run0Rows.map Grid.ofRows
private theorem box19941_14_gram204_run0_eq : (box19941_14_gram190_right.bind (run row19941Orientation.signs 1 0xb1a4)) = box19941_14_gram204_run0 := by decide +kernel

private theorem box19941_14_gram204_run : box19941_14_gram190_right.bind (run row19941Orientation.signs 1 0xb1a4) = box19941_14_gram204_run0 :=
  box19941_14_gram204_run0_eq

private def box19941_14_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram204_run0 0 0 1 11 (70921881100471) false).map Grid.toRows)
private def box19941_14_gram204_left : Option (Grid 12) := box19941_14_gram204_leftRows.map Grid.ofRows
private theorem box19941_14_gram204_left_eq : splitChild? row19941Orientation.signs box19941_14_gram204_run0 0 0 1 11 (70921881100471) false = box19941_14_gram204_left := by decide +kernel

private def box19941_14_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram204_run0 0 0 1 11 (70921881100471) true).map Grid.toRows)
private def box19941_14_gram204_right : Option (Grid 12) := box19941_14_gram204_rightRows.map Grid.ofRows
private theorem box19941_14_gram204_right_eq : splitChild? row19941Orientation.signs box19941_14_gram204_run0 0 0 1 11 (70921881100471) true = box19941_14_gram204_right := by decide +kernel

private def box19941_14_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram204_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_14_gram205_run0 : Option (Grid 12) := box19941_14_gram205_run0Rows.map Grid.ofRows
private theorem box19941_14_gram205_run0_eq : (box19941_14_gram204_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_14_gram205_run0 := by decide +kernel

private theorem box19941_14_gram205_run : box19941_14_gram204_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_14_gram205_run0 :=
  box19941_14_gram205_run0_eq

private def box19941_14_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram205_run0 0 0 4 11 (183382146069542) false).map Grid.toRows)
private def box19941_14_gram205_left : Option (Grid 12) := box19941_14_gram205_leftRows.map Grid.ofRows
private theorem box19941_14_gram205_left_eq : splitChild? row19941Orientation.signs box19941_14_gram205_run0 0 0 4 11 (183382146069542) false = box19941_14_gram205_left := by decide +kernel

private def box19941_14_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram205_run0 0 0 4 11 (183382146069542) true).map Grid.toRows)
private def box19941_14_gram205_right : Option (Grid 12) := box19941_14_gram205_rightRows.map Grid.ofRows
private theorem box19941_14_gram205_right_eq : splitChild? row19941Orientation.signs box19941_14_gram205_run0 0 0 4 11 (183382146069542) true = box19941_14_gram205_right := by decide +kernel

private def box19941_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram205_left.bind (run row19941Orientation.signs 14 0xb47575b4b7a4b74354b743b774b575b4745175ba74bab7a1a5b4a1b4))).map Grid.toRows)
private def box19941_14_gram206_run0 : Option (Grid 12) := box19941_14_gram206_run0Rows.map Grid.ofRows
private theorem box19941_14_gram206_run0_eq : (box19941_14_gram205_left.bind (run row19941Orientation.signs 14 0xb47575b4b7a4b74354b743b774b575b4745175ba74bab7a1a5b4a1b4)) = box19941_14_gram206_run0 := by decide +kernel

private theorem box19941_14_gram206_run : box19941_14_gram205_left.bind (run row19941Orientation.signs 14 0xb47575b4b7a4b74354b743b774b575b4745175ba74bab7a1a5b4a1b4) = box19941_14_gram206_run0 :=
  box19941_14_gram206_run0_eq

def box19941_14_gram206 : Tree 12 := .close 14 0xb47575b4b7a4b74354b743b774b575b4745175ba74bab7a1a5b4a1b4
private theorem box19941_14_gram206_checked : box19941_14_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram205_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram206_run (by decide +kernel)

private def box19941_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram205_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_14_gram207_run0 : Option (Grid 12) := box19941_14_gram207_run0Rows.map Grid.ofRows
private theorem box19941_14_gram207_run0_eq : (box19941_14_gram205_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_14_gram207_run0 := by decide +kernel

private theorem box19941_14_gram207_run : box19941_14_gram205_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_14_gram207_run0 :=
  box19941_14_gram207_run0_eq

def box19941_14_gram207 : Tree 12 := .close 1 0xb084
private theorem box19941_14_gram207_checked : box19941_14_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram207_run (by decide +kernel)

def box19941_14_gram205 : Tree 12 := .split 1 0x54b1 4 11 (183382146069542) box19941_14_gram206 box19941_14_gram207
private theorem box19941_14_gram205_checked : box19941_14_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram205_run box19941_14_gram205_left_eq box19941_14_gram205_right_eq box19941_14_gram206_checked box19941_14_gram207_checked

private def box19941_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram204_right.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_14_gram208_run0 : Option (Grid 12) := box19941_14_gram208_run0Rows.map Grid.ofRows
private theorem box19941_14_gram208_run0_eq : (box19941_14_gram204_right.bind (run row19941Orientation.signs 1 0xb251)) = box19941_14_gram208_run0 := by decide +kernel

private theorem box19941_14_gram208_run : box19941_14_gram204_right.bind (run row19941Orientation.signs 1 0xb251) = box19941_14_gram208_run0 :=
  box19941_14_gram208_run0_eq

private def box19941_14_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram208_run0 0 0 4 11 (183382146069542) false).map Grid.toRows)
private def box19941_14_gram208_left : Option (Grid 12) := box19941_14_gram208_leftRows.map Grid.ofRows
private theorem box19941_14_gram208_left_eq : splitChild? row19941Orientation.signs box19941_14_gram208_run0 0 0 4 11 (183382146069542) false = box19941_14_gram208_left := by decide +kernel

private def box19941_14_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram208_run0 0 0 4 11 (183382146069542) true).map Grid.toRows)
private def box19941_14_gram208_right : Option (Grid 12) := box19941_14_gram208_rightRows.map Grid.ofRows
private theorem box19941_14_gram208_right_eq : splitChild? row19941Orientation.signs box19941_14_gram208_run0 0 0 4 11 (183382146069542) true = box19941_14_gram208_right := by decide +kernel

private def box19941_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram208_left.bind (run row19941Orientation.signs 3 0xa9b4a1b491b4))).map Grid.toRows)
private def box19941_14_gram209_run0 : Option (Grid 12) := box19941_14_gram209_run0Rows.map Grid.ofRows
private theorem box19941_14_gram209_run0_eq : (box19941_14_gram208_left.bind (run row19941Orientation.signs 3 0xa9b4a1b491b4)) = box19941_14_gram209_run0 := by decide +kernel

private theorem box19941_14_gram209_run : box19941_14_gram208_left.bind (run row19941Orientation.signs 3 0xa9b4a1b491b4) = box19941_14_gram209_run0 :=
  box19941_14_gram209_run0_eq

private def box19941_14_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram209_run0 0 0 3 11 (-90676120585679) false).map Grid.toRows)
private def box19941_14_gram209_left : Option (Grid 12) := box19941_14_gram209_leftRows.map Grid.ofRows
private theorem box19941_14_gram209_left_eq : splitChild? row19941Orientation.signs box19941_14_gram209_run0 0 0 3 11 (-90676120585679) false = box19941_14_gram209_left := by decide +kernel

private def box19941_14_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram209_run0 0 0 3 11 (-90676120585679) true).map Grid.toRows)
private def box19941_14_gram209_right : Option (Grid 12) := box19941_14_gram209_rightRows.map Grid.ofRows
private theorem box19941_14_gram209_right_eq : splitChild? row19941Orientation.signs box19941_14_gram209_run0 0 0 3 11 (-90676120585679) true = box19941_14_gram209_right := by decide +kernel

private def box19941_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram209_left.bind (run row19941Orientation.signs 10 0xb1a7a19797b471b4b7a4a974b7a1b74174bab731))).map Grid.toRows)
private def box19941_14_gram210_run0 : Option (Grid 12) := box19941_14_gram210_run0Rows.map Grid.ofRows
private theorem box19941_14_gram210_run0_eq : (box19941_14_gram209_left.bind (run row19941Orientation.signs 10 0xb1a7a19797b471b4b7a4a974b7a1b74174bab731)) = box19941_14_gram210_run0 := by decide +kernel

private theorem box19941_14_gram210_run : box19941_14_gram209_left.bind (run row19941Orientation.signs 10 0xb1a7a19797b471b4b7a4a974b7a1b74174bab731) = box19941_14_gram210_run0 :=
  box19941_14_gram210_run0_eq

def box19941_14_gram210 : Tree 12 := .close 10 0xb1a7a19797b471b4b7a4a974b7a1b74174bab731
private theorem box19941_14_gram210_checked : box19941_14_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram209_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram210_run (by decide +kernel)

private def box19941_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram209_right.bind (run row19941Orientation.signs 8 0xb974b7a1b741974174bab72121b5b253))).map Grid.toRows)
private def box19941_14_gram211_run0 : Option (Grid 12) := box19941_14_gram211_run0Rows.map Grid.ofRows
private theorem box19941_14_gram211_run0_eq : (box19941_14_gram209_right.bind (run row19941Orientation.signs 8 0xb974b7a1b741974174bab72121b5b253)) = box19941_14_gram211_run0 := by decide +kernel

private theorem box19941_14_gram211_run : box19941_14_gram209_right.bind (run row19941Orientation.signs 8 0xb974b7a1b741974174bab72121b5b253) = box19941_14_gram211_run0 :=
  box19941_14_gram211_run0_eq

def box19941_14_gram211 : Tree 12 := .close 8 0xb974b7a1b741974174bab72121b5b253
private theorem box19941_14_gram211_checked : box19941_14_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram209_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram211_run (by decide +kernel)

def box19941_14_gram209 : Tree 12 := .split 3 0xa9b4a1b491b4 3 11 (-90676120585679) box19941_14_gram210 box19941_14_gram211
private theorem box19941_14_gram209_checked : box19941_14_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram208_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram209_run box19941_14_gram209_left_eq box19941_14_gram209_right_eq box19941_14_gram210_checked box19941_14_gram211_checked

private def box19941_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram208_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_14_gram212_run0 : Option (Grid 12) := box19941_14_gram212_run0Rows.map Grid.ofRows
private theorem box19941_14_gram212_run0_eq : (box19941_14_gram208_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_14_gram212_run0 := by decide +kernel

private theorem box19941_14_gram212_run : box19941_14_gram208_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_14_gram212_run0 :=
  box19941_14_gram212_run0_eq

def box19941_14_gram212 : Tree 12 := .close 1 0xb084
private theorem box19941_14_gram212_checked : box19941_14_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram208_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram212_run (by decide +kernel)

def box19941_14_gram208 : Tree 12 := .split 1 0xb251 4 11 (183382146069542) box19941_14_gram209 box19941_14_gram212
private theorem box19941_14_gram208_checked : box19941_14_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram204_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram208_run box19941_14_gram208_left_eq box19941_14_gram208_right_eq box19941_14_gram209_checked box19941_14_gram212_checked

def box19941_14_gram204 : Tree 12 := .split 1 0xb1a4 1 11 (70921881100471) box19941_14_gram205 box19941_14_gram208
private theorem box19941_14_gram204_checked : box19941_14_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram190_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram204_run box19941_14_gram204_left_eq box19941_14_gram204_right_eq box19941_14_gram205_checked box19941_14_gram208_checked

def box19941_14_gram190 : Tree 12 := .split 0 0x0 4 11 (160205639698576) box19941_14_gram191 box19941_14_gram204
private theorem box19941_14_gram190_checked : box19941_14_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram189_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram190_run box19941_14_gram190_left_eq box19941_14_gram190_right_eq box19941_14_gram191_checked box19941_14_gram204_checked

private def box19941_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram189_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_14_gram213_run0 : Option (Grid 12) := box19941_14_gram213_run0Rows.map Grid.ofRows
private theorem box19941_14_gram213_run0_eq : (box19941_14_gram189_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_14_gram213_run0 := by decide +kernel

private theorem box19941_14_gram213_run : box19941_14_gram189_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_14_gram213_run0 :=
  box19941_14_gram213_run0_eq

def box19941_14_gram213 : Tree 12 := .close 2 0xb253b231
private theorem box19941_14_gram213_checked : box19941_14_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram189_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram213_run (by decide +kernel)

def box19941_14_gram189 : Tree 12 := .split 0 0x0 3 11 (-67499614214713) box19941_14_gram190 box19941_14_gram213
private theorem box19941_14_gram189_checked : box19941_14_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram137_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram189_run box19941_14_gram189_left_eq box19941_14_gram189_right_eq box19941_14_gram190_checked box19941_14_gram213_checked

def box19941_14_gram137 : Tree 12 := .split 1 0xb083 4 11 (113852626956644) box19941_14_gram138 box19941_14_gram189
theorem box19941_14_gram137_checked : box19941_14_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram137_run box19941_14_gram137_left_eq box19941_14_gram137_right_eq box19941_14_gram138_checked box19941_14_gram189_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
