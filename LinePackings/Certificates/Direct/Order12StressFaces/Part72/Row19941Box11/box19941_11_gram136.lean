module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_11_gram136_run : box19941_11_gram135_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram135_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram135_left

private def box19941_11_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram135_left 0 0 1 11 (66143816184664) false).map Grid.toRows)
private def box19941_11_gram136_left : Option (Grid 12) := box19941_11_gram136_leftRows.map Grid.ofRows
private theorem box19941_11_gram136_left_eq : splitChild? row19941Orientation.signs box19941_11_gram135_left 0 0 1 11 (66143816184664) false = box19941_11_gram136_left := by decide +kernel

private def box19941_11_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram135_left 0 0 1 11 (66143816184664) true).map Grid.toRows)
private def box19941_11_gram136_right : Option (Grid 12) := box19941_11_gram136_rightRows.map Grid.ofRows
private theorem box19941_11_gram136_right_eq : splitChild? row19941Orientation.signs box19941_11_gram135_left 0 0 1 11 (66143816184664) true = box19941_11_gram136_right := by decide +kernel

private theorem box19941_11_gram137_run : box19941_11_gram136_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram136_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram136_left

private def box19941_11_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram136_left 0 0 4 11 (66143816184664) false).map Grid.toRows)
private def box19941_11_gram137_left : Option (Grid 12) := box19941_11_gram137_leftRows.map Grid.ofRows
private theorem box19941_11_gram137_left_eq : splitChild? row19941Orientation.signs box19941_11_gram136_left 0 0 4 11 (66143816184664) false = box19941_11_gram137_left := by decide +kernel

private def box19941_11_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram136_left 0 0 4 11 (66143816184664) true).map Grid.toRows)
private def box19941_11_gram137_right : Option (Grid 12) := box19941_11_gram137_rightRows.map Grid.ofRows
private theorem box19941_11_gram137_right_eq : splitChild? row19941Orientation.signs box19941_11_gram136_left 0 0 4 11 (66143816184664) true = box19941_11_gram137_right := by decide +kernel

private theorem box19941_11_gram138_run : box19941_11_gram137_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram137_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram137_left

private def box19941_11_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram137_left 0 0 3 11 (-78258760443913) false).map Grid.toRows)
private def box19941_11_gram138_left : Option (Grid 12) := box19941_11_gram138_leftRows.map Grid.ofRows
private theorem box19941_11_gram138_left_eq : splitChild? row19941Orientation.signs box19941_11_gram137_left 0 0 3 11 (-78258760443913) false = box19941_11_gram138_left := by decide +kernel

private def box19941_11_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram137_left 0 0 3 11 (-78258760443913) true).map Grid.toRows)
private def box19941_11_gram138_right : Option (Grid 12) := box19941_11_gram138_rightRows.map Grid.ofRows
private theorem box19941_11_gram138_right_eq : splitChild? row19941Orientation.signs box19941_11_gram137_left 0 0 3 11 (-78258760443913) true = box19941_11_gram138_right := by decide +kernel

private theorem box19941_11_gram139_run : box19941_11_gram138_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram138_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram138_left

private def box19941_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram138_left 0 0 1 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram139_left : Option (Grid 12) := box19941_11_gram139_leftRows.map Grid.ofRows
private theorem box19941_11_gram139_left_eq : splitChild? row19941Orientation.signs box19941_11_gram138_left 0 0 1 11 (42833702452090) false = box19941_11_gram139_left := by decide +kernel

private def box19941_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram138_left 0 0 1 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram139_right : Option (Grid 12) := box19941_11_gram139_rightRows.map Grid.ofRows
private theorem box19941_11_gram139_right_eq : splitChild? row19941Orientation.signs box19941_11_gram138_left 0 0 1 11 (42833702452090) true = box19941_11_gram139_right := by decide +kernel

private def box19941_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram139_left.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231))).map Grid.toRows)
private def box19941_11_gram140_run0 : Option (Grid 12) := box19941_11_gram140_run0Rows.map Grid.ofRows
private theorem box19941_11_gram140_run0_eq : (box19941_11_gram139_left.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231)) = box19941_11_gram140_run0 := by decide +kernel

private theorem box19941_11_gram140_run : box19941_11_gram139_left.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231) = box19941_11_gram140_run0 :=
  box19941_11_gram140_run0_eq

def box19941_11_gram140 : Tree 12 := .close 6 0xb3523251213032b5b253b231
private theorem box19941_11_gram140_checked : box19941_11_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram139_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram140_run (by decide +kernel)

private def box19941_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram139_right.bind (run row19941Orientation.signs 10 0xb253b251b23121303210215353b1b34143b554b1))).map Grid.toRows)
private def box19941_11_gram141_run0 : Option (Grid 12) := box19941_11_gram141_run0Rows.map Grid.ofRows
private theorem box19941_11_gram141_run0_eq : (box19941_11_gram139_right.bind (run row19941Orientation.signs 10 0xb253b251b23121303210215353b1b34143b554b1)) = box19941_11_gram141_run0 := by decide +kernel

private theorem box19941_11_gram141_run : box19941_11_gram139_right.bind (run row19941Orientation.signs 10 0xb253b251b23121303210215353b1b34143b554b1) = box19941_11_gram141_run0 :=
  box19941_11_gram141_run0_eq

def box19941_11_gram141 : Tree 12 := .close 10 0xb253b251b23121303210215353b1b34143b554b1
private theorem box19941_11_gram141_checked : box19941_11_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram139_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram141_run (by decide +kernel)

def box19941_11_gram139 : Tree 12 := .split 0 0x0 1 11 (42833702452090) box19941_11_gram140 box19941_11_gram141
private theorem box19941_11_gram139_checked : box19941_11_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram138_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram139_run box19941_11_gram139_left_eq box19941_11_gram139_right_eq box19941_11_gram140_checked box19941_11_gram141_checked

private def box19941_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram138_right.bind (run row19941Orientation.signs 4 0xb043b05243b1b231))).map Grid.toRows)
private def box19941_11_gram142_run0 : Option (Grid 12) := box19941_11_gram142_run0Rows.map Grid.ofRows
private theorem box19941_11_gram142_run0_eq : (box19941_11_gram138_right.bind (run row19941Orientation.signs 4 0xb043b05243b1b231)) = box19941_11_gram142_run0 := by decide +kernel

private theorem box19941_11_gram142_run : box19941_11_gram138_right.bind (run row19941Orientation.signs 4 0xb043b05243b1b231) = box19941_11_gram142_run0 :=
  box19941_11_gram142_run0_eq

def box19941_11_gram142 : Tree 12 := .close 4 0xb043b05243b1b231
private theorem box19941_11_gram142_checked : box19941_11_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram138_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram142_run (by decide +kernel)

def box19941_11_gram138 : Tree 12 := .split 0 0x0 3 11 (-78258760443913) box19941_11_gram139 box19941_11_gram142
private theorem box19941_11_gram138_checked : box19941_11_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram137_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram138_run box19941_11_gram138_left_eq box19941_11_gram138_right_eq box19941_11_gram139_checked box19941_11_gram142_checked

private theorem box19941_11_gram143_run : box19941_11_gram137_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram137_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram137_right

private def box19941_11_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram137_right 0 0 3 11 (-78258760443913) false).map Grid.toRows)
private def box19941_11_gram143_left : Option (Grid 12) := box19941_11_gram143_leftRows.map Grid.ofRows
private theorem box19941_11_gram143_left_eq : splitChild? row19941Orientation.signs box19941_11_gram137_right 0 0 3 11 (-78258760443913) false = box19941_11_gram143_left := by decide +kernel

private def box19941_11_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram137_right 0 0 3 11 (-78258760443913) true).map Grid.toRows)
private def box19941_11_gram143_right : Option (Grid 12) := box19941_11_gram143_rightRows.map Grid.ofRows
private theorem box19941_11_gram143_right_eq : splitChild? row19941Orientation.signs box19941_11_gram137_right 0 0 3 11 (-78258760443913) true = box19941_11_gram143_right := by decide +kernel

private theorem box19941_11_gram144_run : box19941_11_gram143_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram143_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram143_left

private def box19941_11_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram143_left 0 0 4 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram144_left : Option (Grid 12) := box19941_11_gram144_leftRows.map Grid.ofRows
private theorem box19941_11_gram144_left_eq : splitChild? row19941Orientation.signs box19941_11_gram143_left 0 0 4 11 (89453929917238) false = box19941_11_gram144_left := by decide +kernel

private def box19941_11_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram143_left 0 0 4 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram144_right : Option (Grid 12) := box19941_11_gram144_rightRows.map Grid.ofRows
private theorem box19941_11_gram144_right_eq : splitChild? row19941Orientation.signs box19941_11_gram143_left 0 0 4 11 (89453929917238) true = box19941_11_gram144_right := by decide +kernel

private theorem box19941_11_gram145_run : box19941_11_gram144_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram144_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram144_left

private def box19941_11_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram144_left 0 0 1 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram145_left : Option (Grid 12) := box19941_11_gram145_leftRows.map Grid.ofRows
private theorem box19941_11_gram145_left_eq : splitChild? row19941Orientation.signs box19941_11_gram144_left 0 0 1 11 (42833702452090) false = box19941_11_gram145_left := by decide +kernel

private def box19941_11_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram144_left 0 0 1 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram145_right : Option (Grid 12) := box19941_11_gram145_rightRows.map Grid.ofRows
private theorem box19941_11_gram145_right_eq : splitChild? row19941Orientation.signs box19941_11_gram144_left 0 0 1 11 (42833702452090) true = box19941_11_gram145_right := by decide +kernel

private def box19941_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram145_left.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231))).map Grid.toRows)
private def box19941_11_gram146_run0 : Option (Grid 12) := box19941_11_gram146_run0Rows.map Grid.ofRows
private theorem box19941_11_gram146_run0_eq : (box19941_11_gram145_left.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231)) = box19941_11_gram146_run0 := by decide +kernel

private theorem box19941_11_gram146_run : box19941_11_gram145_left.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231) = box19941_11_gram146_run0 :=
  box19941_11_gram146_run0_eq

def box19941_11_gram146 : Tree 12 := .close 6 0xb3523251213032b5b253b231
private theorem box19941_11_gram146_checked : box19941_11_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram146_run (by decide +kernel)

private def box19941_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram145_right.bind (run row19941Orientation.signs 5 0x704343b143b574b154b1))).map Grid.toRows)
private def box19941_11_gram147_run0 : Option (Grid 12) := box19941_11_gram147_run0Rows.map Grid.ofRows
private theorem box19941_11_gram147_run0_eq : (box19941_11_gram145_right.bind (run row19941Orientation.signs 5 0x704343b143b574b154b1)) = box19941_11_gram147_run0 := by decide +kernel

private theorem box19941_11_gram147_run : box19941_11_gram145_right.bind (run row19941Orientation.signs 5 0x704343b143b574b154b1) = box19941_11_gram147_run0 :=
  box19941_11_gram147_run0_eq

def box19941_11_gram147 : Tree 12 := .close 5 0x704343b143b574b154b1
private theorem box19941_11_gram147_checked : box19941_11_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram147_run (by decide +kernel)

def box19941_11_gram145 : Tree 12 := .split 0 0x0 1 11 (42833702452090) box19941_11_gram146 box19941_11_gram147
private theorem box19941_11_gram145_checked : box19941_11_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram145_run box19941_11_gram145_left_eq box19941_11_gram145_right_eq box19941_11_gram146_checked box19941_11_gram147_checked

private theorem box19941_11_gram148_run : box19941_11_gram144_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram144_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram144_right

private def box19941_11_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram144_right 0 0 1 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram148_left : Option (Grid 12) := box19941_11_gram148_leftRows.map Grid.ofRows
private theorem box19941_11_gram148_left_eq : splitChild? row19941Orientation.signs box19941_11_gram144_right 0 0 1 11 (42833702452090) false = box19941_11_gram148_left := by decide +kernel

private def box19941_11_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram144_right 0 0 1 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram148_right : Option (Grid 12) := box19941_11_gram148_rightRows.map Grid.ofRows
private theorem box19941_11_gram148_right_eq : splitChild? row19941Orientation.signs box19941_11_gram144_right 0 0 1 11 (42833702452090) true = box19941_11_gram148_right := by decide +kernel

private def box19941_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram148_left.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231))).map Grid.toRows)
private def box19941_11_gram149_run0 : Option (Grid 12) := box19941_11_gram149_run0Rows.map Grid.ofRows
private theorem box19941_11_gram149_run0_eq : (box19941_11_gram148_left.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231)) = box19941_11_gram149_run0 := by decide +kernel

private theorem box19941_11_gram149_run : box19941_11_gram148_left.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231) = box19941_11_gram149_run0 :=
  box19941_11_gram149_run0_eq

def box19941_11_gram149 : Tree 12 := .close 6 0xb3523251213032b5b253b231
private theorem box19941_11_gram149_checked : box19941_11_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram148_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram149_run (by decide +kernel)

private def box19941_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram148_right.bind (run row19941Orientation.signs 6 0x10b3b07370b1b7a1b051a1b4))).map Grid.toRows)
private def box19941_11_gram150_run0 : Option (Grid 12) := box19941_11_gram150_run0Rows.map Grid.ofRows
private theorem box19941_11_gram150_run0_eq : (box19941_11_gram148_right.bind (run row19941Orientation.signs 6 0x10b3b07370b1b7a1b051a1b4)) = box19941_11_gram150_run0 := by decide +kernel

private theorem box19941_11_gram150_run : box19941_11_gram148_right.bind (run row19941Orientation.signs 6 0x10b3b07370b1b7a1b051a1b4) = box19941_11_gram150_run0 :=
  box19941_11_gram150_run0_eq

def box19941_11_gram150 : Tree 12 := .close 6 0x10b3b07370b1b7a1b051a1b4
private theorem box19941_11_gram150_checked : box19941_11_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram148_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram150_run (by decide +kernel)

def box19941_11_gram148 : Tree 12 := .split 0 0x0 1 11 (42833702452090) box19941_11_gram149 box19941_11_gram150
private theorem box19941_11_gram148_checked : box19941_11_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram144_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram148_run box19941_11_gram148_left_eq box19941_11_gram148_right_eq box19941_11_gram149_checked box19941_11_gram150_checked

def box19941_11_gram144 : Tree 12 := .split 0 0x0 4 11 (89453929917238) box19941_11_gram145 box19941_11_gram148
private theorem box19941_11_gram144_checked : box19941_11_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram143_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram144_run box19941_11_gram144_left_eq box19941_11_gram144_right_eq box19941_11_gram145_checked box19941_11_gram148_checked

private def box19941_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram143_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_11_gram151_run0 : Option (Grid 12) := box19941_11_gram151_run0Rows.map Grid.ofRows
private theorem box19941_11_gram151_run0_eq : (box19941_11_gram143_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_11_gram151_run0 := by decide +kernel

private theorem box19941_11_gram151_run : box19941_11_gram143_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_11_gram151_run0 :=
  box19941_11_gram151_run0_eq

def box19941_11_gram151 : Tree 12 := .close 2 0xb253b231
private theorem box19941_11_gram151_checked : box19941_11_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram143_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram151_run (by decide +kernel)

def box19941_11_gram143 : Tree 12 := .split 0 0x0 3 11 (-78258760443913) box19941_11_gram144 box19941_11_gram151
private theorem box19941_11_gram143_checked : box19941_11_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram137_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram143_run box19941_11_gram143_left_eq box19941_11_gram143_right_eq box19941_11_gram144_checked box19941_11_gram151_checked

def box19941_11_gram137 : Tree 12 := .split 0 0x0 4 11 (66143816184664) box19941_11_gram138 box19941_11_gram143
private theorem box19941_11_gram137_checked : box19941_11_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram136_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram137_run box19941_11_gram137_left_eq box19941_11_gram137_right_eq box19941_11_gram138_checked box19941_11_gram143_checked

private theorem box19941_11_gram152_run : box19941_11_gram136_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram136_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram136_right

private def box19941_11_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram136_right 0 0 3 11 (-66143816184665) false).map Grid.toRows)
private def box19941_11_gram152_left : Option (Grid 12) := box19941_11_gram152_leftRows.map Grid.ofRows
private theorem box19941_11_gram152_left_eq : splitChild? row19941Orientation.signs box19941_11_gram136_right 0 0 3 11 (-66143816184665) false = box19941_11_gram152_left := by decide +kernel

private def box19941_11_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram136_right 0 0 3 11 (-66143816184665) true).map Grid.toRows)
private def box19941_11_gram152_right : Option (Grid 12) := box19941_11_gram152_rightRows.map Grid.ofRows
private theorem box19941_11_gram152_right_eq : splitChild? row19941Orientation.signs box19941_11_gram136_right 0 0 3 11 (-66143816184665) true = box19941_11_gram152_right := by decide +kernel

private theorem box19941_11_gram153_run : box19941_11_gram152_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram152_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram152_left

private def box19941_11_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram152_left 0 0 4 11 (66143816184664) false).map Grid.toRows)
private def box19941_11_gram153_left : Option (Grid 12) := box19941_11_gram153_leftRows.map Grid.ofRows
private theorem box19941_11_gram153_left_eq : splitChild? row19941Orientation.signs box19941_11_gram152_left 0 0 4 11 (66143816184664) false = box19941_11_gram153_left := by decide +kernel

private def box19941_11_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram152_left 0 0 4 11 (66143816184664) true).map Grid.toRows)
private def box19941_11_gram153_right : Option (Grid 12) := box19941_11_gram153_rightRows.map Grid.ofRows
private theorem box19941_11_gram153_right_eq : splitChild? row19941Orientation.signs box19941_11_gram152_left 0 0 4 11 (66143816184664) true = box19941_11_gram153_right := by decide +kernel

private theorem box19941_11_gram154_run : box19941_11_gram153_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram153_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram153_left

private def box19941_11_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram153_left 0 0 1 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram154_left : Option (Grid 12) := box19941_11_gram154_leftRows.map Grid.ofRows
private theorem box19941_11_gram154_left_eq : splitChild? row19941Orientation.signs box19941_11_gram153_left 0 0 1 11 (89453929917238) false = box19941_11_gram154_left := by decide +kernel

private def box19941_11_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram153_left 0 0 1 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram154_right : Option (Grid 12) := box19941_11_gram154_rightRows.map Grid.ofRows
private theorem box19941_11_gram154_right_eq : splitChild? row19941Orientation.signs box19941_11_gram153_left 0 0 1 11 (89453929917238) true = box19941_11_gram154_right := by decide +kernel

private def box19941_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram154_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_11_gram155_run0 : Option (Grid 12) := box19941_11_gram155_run0Rows.map Grid.ofRows
private theorem box19941_11_gram155_run0_eq : (box19941_11_gram154_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_11_gram155_run0 := by decide +kernel

private theorem box19941_11_gram155_run : box19941_11_gram154_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_11_gram155_run0 :=
  box19941_11_gram155_run0_eq

private def box19941_11_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram155_run0 0 0 4 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram155_left : Option (Grid 12) := box19941_11_gram155_leftRows.map Grid.ofRows
private theorem box19941_11_gram155_left_eq : splitChild? row19941Orientation.signs box19941_11_gram155_run0 0 0 4 11 (42833702452090) false = box19941_11_gram155_left := by decide +kernel

private def box19941_11_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram155_run0 0 0 4 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram155_right : Option (Grid 12) := box19941_11_gram155_rightRows.map Grid.ofRows
private theorem box19941_11_gram155_right_eq : splitChild? row19941Orientation.signs box19941_11_gram155_run0 0 0 4 11 (42833702452090) true = box19941_11_gram155_right := by decide +kernel

private def box19941_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram155_left.bind (run row19941Orientation.signs 5 0xb041403143ba43b554b1))).map Grid.toRows)
private def box19941_11_gram156_run0 : Option (Grid 12) := box19941_11_gram156_run0Rows.map Grid.ofRows
private theorem box19941_11_gram156_run0_eq : (box19941_11_gram155_left.bind (run row19941Orientation.signs 5 0xb041403143ba43b554b1)) = box19941_11_gram156_run0 := by decide +kernel

private theorem box19941_11_gram156_run : box19941_11_gram155_left.bind (run row19941Orientation.signs 5 0xb041403143ba43b554b1) = box19941_11_gram156_run0 :=
  box19941_11_gram156_run0_eq

private def box19941_11_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram156_run0 0 0 3 11 (-96792175899031) false).map Grid.toRows)
private def box19941_11_gram156_left : Option (Grid 12) := box19941_11_gram156_leftRows.map Grid.ofRows
private theorem box19941_11_gram156_left_eq : splitChild? row19941Orientation.signs box19941_11_gram156_run0 0 0 3 11 (-96792175899031) false = box19941_11_gram156_left := by decide +kernel

private def box19941_11_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram156_run0 0 0 3 11 (-96792175899031) true).map Grid.toRows)
private def box19941_11_gram156_right : Option (Grid 12) := box19941_11_gram156_rightRows.map Grid.ofRows
private theorem box19941_11_gram156_right_eq : splitChild? row19941Orientation.signs box19941_11_gram156_run0 0 0 3 11 (-96792175899031) true = box19941_11_gram156_right := by decide +kernel

private def box19941_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram156_left.bind (run row19941Orientation.signs 8 0xb07370b4b073743070b44031743043ba))).map Grid.toRows)
private def box19941_11_gram157_run0 : Option (Grid 12) := box19941_11_gram157_run0Rows.map Grid.ofRows
private theorem box19941_11_gram157_run0_eq : (box19941_11_gram156_left.bind (run row19941Orientation.signs 8 0xb07370b4b073743070b44031743043ba)) = box19941_11_gram157_run0 := by decide +kernel

private theorem box19941_11_gram157_run : box19941_11_gram156_left.bind (run row19941Orientation.signs 8 0xb07370b4b073743070b44031743043ba) = box19941_11_gram157_run0 :=
  box19941_11_gram157_run0_eq

private def box19941_11_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram157_run0 0 0 1 11 (77798873050951) false).map Grid.toRows)
private def box19941_11_gram157_left : Option (Grid 12) := box19941_11_gram157_leftRows.map Grid.ofRows
private theorem box19941_11_gram157_left_eq : splitChild? row19941Orientation.signs box19941_11_gram157_run0 0 0 1 11 (77798873050951) false = box19941_11_gram157_left := by decide +kernel

private def box19941_11_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram157_run0 0 0 1 11 (77798873050951) true).map Grid.toRows)
private def box19941_11_gram157_right : Option (Grid 12) := box19941_11_gram157_rightRows.map Grid.ofRows
private theorem box19941_11_gram157_right_eq : splitChild? row19941Orientation.signs box19941_11_gram157_run0 0 0 1 11 (77798873050951) true = box19941_11_gram157_right := by decide +kernel

private def box19941_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram157_left.bind (run row19941Orientation.signs 2 0xb051b031))).map Grid.toRows)
private def box19941_11_gram158_run0 : Option (Grid 12) := box19941_11_gram158_run0Rows.map Grid.ofRows
private theorem box19941_11_gram158_run0_eq : (box19941_11_gram157_left.bind (run row19941Orientation.signs 2 0xb051b031)) = box19941_11_gram158_run0 := by decide +kernel

private theorem box19941_11_gram158_run : box19941_11_gram157_left.bind (run row19941Orientation.signs 2 0xb051b031) = box19941_11_gram158_run0 :=
  box19941_11_gram158_run0_eq

def box19941_11_gram158 : Tree 12 := .close 2 0xb051b031
private theorem box19941_11_gram158_checked : box19941_11_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram157_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram158_run (by decide +kernel)

private def box19941_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram157_right.bind (run row19941Orientation.signs 23 0xb543536243b1b4a143a14351321054baa1b521b5a5b3b25353626532a3412130321021b5a5b4a1b4b25354b1b251))).map Grid.toRows)
private def box19941_11_gram159_run0 : Option (Grid 12) := box19941_11_gram159_run0Rows.map Grid.ofRows
private theorem box19941_11_gram159_run0_eq : (box19941_11_gram157_right.bind (run row19941Orientation.signs 23 0xb543536243b1b4a143a14351321054baa1b521b5a5b3b25353626532a3412130321021b5a5b4a1b4b25354b1b251)) = box19941_11_gram159_run0 := by decide +kernel

private theorem box19941_11_gram159_run : box19941_11_gram157_right.bind (run row19941Orientation.signs 23 0xb543536243b1b4a143a14351321054baa1b521b5a5b3b25353626532a3412130321021b5a5b4a1b4b25354b1b251) = box19941_11_gram159_run0 :=
  box19941_11_gram159_run0_eq

def box19941_11_gram159 : Tree 12 := .close 23 0xb543536243b1b4a143a14351321054baa1b521b5a5b3b25353626532a3412130321021b5a5b4a1b4b25354b1b251
private theorem box19941_11_gram159_checked : box19941_11_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram157_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram159_run (by decide +kernel)

def box19941_11_gram157 : Tree 12 := .split 8 0xb07370b4b073743070b44031743043ba 1 11 (77798873050951) box19941_11_gram158 box19941_11_gram159
private theorem box19941_11_gram157_checked : box19941_11_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram156_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram157_run box19941_11_gram157_left_eq box19941_11_gram157_right_eq box19941_11_gram158_checked box19941_11_gram159_checked

private def box19941_11_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram156_right.bind (run row19941Orientation.signs 6 0x30b1b041b431b031403143b0))).map Grid.toRows)
private def box19941_11_gram160_run0 : Option (Grid 12) := box19941_11_gram160_run0Rows.map Grid.ofRows
private theorem box19941_11_gram160_run0_eq : (box19941_11_gram156_right.bind (run row19941Orientation.signs 6 0x30b1b041b431b031403143b0)) = box19941_11_gram160_run0 := by decide +kernel

private theorem box19941_11_gram160_run : box19941_11_gram156_right.bind (run row19941Orientation.signs 6 0x30b1b041b431b031403143b0) = box19941_11_gram160_run0 :=
  box19941_11_gram160_run0_eq

def box19941_11_gram160 : Tree 12 := .close 6 0x30b1b041b431b031403143b0
private theorem box19941_11_gram160_checked : box19941_11_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram156_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram160_run (by decide +kernel)

def box19941_11_gram156 : Tree 12 := .split 5 0xb041403143ba43b554b1 3 11 (-96792175899031) box19941_11_gram157 box19941_11_gram160
private theorem box19941_11_gram156_checked : box19941_11_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram155_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram156_run box19941_11_gram156_left_eq box19941_11_gram156_right_eq box19941_11_gram157_checked box19941_11_gram160_checked

private def box19941_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram155_right.bind (run row19941Orientation.signs 6 0xb3414351a251a5b4a1b454b1))).map Grid.toRows)
private def box19941_11_gram161_run0 : Option (Grid 12) := box19941_11_gram161_run0Rows.map Grid.ofRows
private theorem box19941_11_gram161_run0_eq : (box19941_11_gram155_right.bind (run row19941Orientation.signs 6 0xb3414351a251a5b4a1b454b1)) = box19941_11_gram161_run0 := by decide +kernel

private theorem box19941_11_gram161_run : box19941_11_gram155_right.bind (run row19941Orientation.signs 6 0xb3414351a251a5b4a1b454b1) = box19941_11_gram161_run0 :=
  box19941_11_gram161_run0_eq

private def box19941_11_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram161_run0 0 0 3 11 (-98099695259290) false).map Grid.toRows)
private def box19941_11_gram161_left : Option (Grid 12) := box19941_11_gram161_leftRows.map Grid.ofRows
private theorem box19941_11_gram161_left_eq : splitChild? row19941Orientation.signs box19941_11_gram161_run0 0 0 3 11 (-98099695259290) false = box19941_11_gram161_left := by decide +kernel

private def box19941_11_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram161_run0 0 0 3 11 (-98099695259290) true).map Grid.toRows)
private def box19941_11_gram161_right : Option (Grid 12) := box19941_11_gram161_rightRows.map Grid.ofRows
private theorem box19941_11_gram161_right_eq : splitChild? row19941Orientation.signs box19941_11_gram161_run0 0 0 3 11 (-98099695259290) true = box19941_11_gram161_right := by decide +kernel

private def box19941_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram161_left.bind (run row19941Orientation.signs 8 0x7430a3b4b073708175ba87b381b3b731))).map Grid.toRows)
private def box19941_11_gram162_run0 : Option (Grid 12) := box19941_11_gram162_run0Rows.map Grid.ofRows
private theorem box19941_11_gram162_run0_eq : (box19941_11_gram161_left.bind (run row19941Orientation.signs 8 0x7430a3b4b073708175ba87b381b3b731)) = box19941_11_gram162_run0 := by decide +kernel

private theorem box19941_11_gram162_run : box19941_11_gram161_left.bind (run row19941Orientation.signs 8 0x7430a3b4b073708175ba87b381b3b731) = box19941_11_gram162_run0 :=
  box19941_11_gram162_run0_eq

private def box19941_11_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram162_run0 0 0 1 11 (77798873050951) false).map Grid.toRows)
private def box19941_11_gram162_left : Option (Grid 12) := box19941_11_gram162_leftRows.map Grid.ofRows
private theorem box19941_11_gram162_left_eq : splitChild? row19941Orientation.signs box19941_11_gram162_run0 0 0 1 11 (77798873050951) false = box19941_11_gram162_left := by decide +kernel

private def box19941_11_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram162_run0 0 0 1 11 (77798873050951) true).map Grid.toRows)
private def box19941_11_gram162_right : Option (Grid 12) := box19941_11_gram162_rightRows.map Grid.ofRows
private theorem box19941_11_gram162_right_eq : splitChild? row19941Orientation.signs box19941_11_gram162_run0 0 0 1 11 (77798873050951) true = box19941_11_gram162_right := by decide +kernel

private def box19941_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram162_left.bind (run row19941Orientation.signs 2 0xb051b031))).map Grid.toRows)
private def box19941_11_gram163_run0 : Option (Grid 12) := box19941_11_gram163_run0Rows.map Grid.ofRows
private theorem box19941_11_gram163_run0_eq : (box19941_11_gram162_left.bind (run row19941Orientation.signs 2 0xb051b031)) = box19941_11_gram163_run0 := by decide +kernel

private theorem box19941_11_gram163_run : box19941_11_gram162_left.bind (run row19941Orientation.signs 2 0xb051b031) = box19941_11_gram163_run0 :=
  box19941_11_gram163_run0_eq

def box19941_11_gram163 : Tree 12 := .close 2 0xb051b031
private theorem box19941_11_gram163_checked : box19941_11_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram162_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram163_run (by decide +kernel)

private def box19941_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram162_right.bind (run row19941Orientation.signs 32 0xa36263b0b62063203210b6a7a27621b5b754a2b372b3b073a653b2535362605265326032b2517051502121306320321075baa3b521b574a5a5b4a5b3b253a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_11_gram164_run0 : Option (Grid 12) := box19941_11_gram164_run0Rows.map Grid.ofRows
private theorem box19941_11_gram164_run0_eq : (box19941_11_gram162_right.bind (run row19941Orientation.signs 32 0xa36263b0b62063203210b6a7a27621b5b754a2b372b3b073a653b2535362605265326032b2517051502121306320321075baa3b521b574a5a5b4a5b3b253a5b154b1b251b051b731)) = box19941_11_gram164_run0 := by decide +kernel

private def box19941_11_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram164_run0.bind (run row19941Orientation.signs 4 0xa36263b0b6206320))).map Grid.toRows)
private def box19941_11_gram164_run32 : Option (Grid 12) := box19941_11_gram164_run32Rows.map Grid.ofRows
private theorem box19941_11_gram164_run32_eq : (box19941_11_gram164_run0.bind (run row19941Orientation.signs 4 0xa36263b0b6206320)) = box19941_11_gram164_run32 := by decide +kernel

private theorem box19941_11_gram164_run : box19941_11_gram162_right.bind (run row19941Orientation.signs 36 0xa36263b0b62063203210b6a7a27621b5b754a2b372b3b073a653b2535362605265326032b2517051502121306320321075baa3b521b574a5a5b4a5b3b253a5b154b1b251b051b731) = box19941_11_gram164_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xa36263b0b62063203210b6a7a27621b5b754a2b372b3b073a653b2535362605265326032b2517051502121306320321075baa3b521b574a5a5b4a5b3b253a5b154b1b251b051b731 box19941_11_gram164_run0_eq (box19941_11_gram164_run32_eq)

def box19941_11_gram164 : Tree 12 := .close 36 0xa36263b0b62063203210b6a7a27621b5b754a2b372b3b073a653b2535362605265326032b2517051502121306320321075baa3b521b574a5a5b4a5b3b253a5b154b1b251b051b731
private theorem box19941_11_gram164_checked : box19941_11_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram164_run (by decide +kernel)

def box19941_11_gram162 : Tree 12 := .split 8 0x7430a3b4b073708175ba87b381b3b731 1 11 (77798873050951) box19941_11_gram163 box19941_11_gram164
private theorem box19941_11_gram162_checked : box19941_11_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram161_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram162_run box19941_11_gram162_left_eq box19941_11_gram162_right_eq box19941_11_gram163_checked box19941_11_gram164_checked

private def box19941_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram161_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_11_gram165_run0 : Option (Grid 12) := box19941_11_gram165_run0Rows.map Grid.ofRows
private theorem box19941_11_gram165_run0_eq : (box19941_11_gram161_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_11_gram165_run0 := by decide +kernel

private theorem box19941_11_gram165_run : box19941_11_gram161_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_11_gram165_run0 :=
  box19941_11_gram165_run0_eq

def box19941_11_gram165 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_11_gram165_checked : box19941_11_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram161_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram165_run (by decide +kernel)

def box19941_11_gram161 : Tree 12 := .split 6 0xb3414351a251a5b4a1b454b1 3 11 (-98099695259290) box19941_11_gram162 box19941_11_gram165
private theorem box19941_11_gram161_checked : box19941_11_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram155_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram161_run box19941_11_gram161_left_eq box19941_11_gram161_right_eq box19941_11_gram162_checked box19941_11_gram165_checked

def box19941_11_gram155 : Tree 12 := .split 1 0xb051 4 11 (42833702452090) box19941_11_gram156 box19941_11_gram161
private theorem box19941_11_gram155_checked : box19941_11_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram154_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram155_run box19941_11_gram155_left_eq box19941_11_gram155_right_eq box19941_11_gram156_checked box19941_11_gram161_checked

private def box19941_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram154_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_11_gram166_run0 : Option (Grid 12) := box19941_11_gram166_run0Rows.map Grid.ofRows
private theorem box19941_11_gram166_run0_eq : (box19941_11_gram154_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051)) = box19941_11_gram166_run0 := by decide +kernel

private theorem box19941_11_gram166_run : box19941_11_gram154_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051) = box19941_11_gram166_run0 :=
  box19941_11_gram166_run0_eq

private def box19941_11_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram166_run0 0 0 3 11 (-89453929917239) false).map Grid.toRows)
private def box19941_11_gram166_left : Option (Grid 12) := box19941_11_gram166_leftRows.map Grid.ofRows
private theorem box19941_11_gram166_left_eq : splitChild? row19941Orientation.signs box19941_11_gram166_run0 0 0 3 11 (-89453929917239) false = box19941_11_gram166_left := by decide +kernel

private def box19941_11_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram166_run0 0 0 3 11 (-89453929917239) true).map Grid.toRows)
private def box19941_11_gram166_right : Option (Grid 12) := box19941_11_gram166_rightRows.map Grid.ofRows
private theorem box19941_11_gram166_right_eq : splitChild? row19941Orientation.signs box19941_11_gram166_run0 0 0 3 11 (-89453929917239) true = box19941_11_gram166_right := by decide +kernel

private def box19941_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram166_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_11_gram167_run0 : Option (Grid 12) := box19941_11_gram167_run0Rows.map Grid.ofRows
private theorem box19941_11_gram167_run0_eq : (box19941_11_gram166_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_11_gram167_run0 := by decide +kernel

private theorem box19941_11_gram167_run : box19941_11_gram166_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_11_gram167_run0 :=
  box19941_11_gram167_run0_eq

private def box19941_11_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram167_run0 0 0 4 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram167_left : Option (Grid 12) := box19941_11_gram167_leftRows.map Grid.ofRows
private theorem box19941_11_gram167_left_eq : splitChild? row19941Orientation.signs box19941_11_gram167_run0 0 0 4 11 (42833702452090) false = box19941_11_gram167_left := by decide +kernel

private def box19941_11_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram167_run0 0 0 4 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram167_right : Option (Grid 12) := box19941_11_gram167_rightRows.map Grid.ofRows
private theorem box19941_11_gram167_right_eq : splitChild? row19941Orientation.signs box19941_11_gram167_run0 0 0 4 11 (42833702452090) true = box19941_11_gram167_right := by decide +kernel

private def box19941_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram167_left.bind (run row19941Orientation.signs 32 0xa263a253a36263b0321021b560b4b2a3a26364b0b6a7a67563756052a6326532637550b4b754a2536532632075baa5b360526532a341b041504140316520b7547453605243515041403175ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_11_gram168_run0 : Option (Grid 12) := box19941_11_gram168_run0Rows.map Grid.ofRows
private theorem box19941_11_gram168_run0_eq : (box19941_11_gram167_left.bind (run row19941Orientation.signs 32 0xa263a253a36263b0321021b560b4b2a3a26364b0b6a7a67563756052a6326532637550b4b754a2536532632075baa5b360526532a341b041504140316520b7547453605243515041403175ba43baa5b4a1b454b1)) = box19941_11_gram168_run0 := by decide +kernel

private def box19941_11_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram168_run0.bind (run row19941Orientation.signs 10 0xa263a253a36263b0321021b560b4b2a3a26364b0))).map Grid.toRows)
private def box19941_11_gram168_run32 : Option (Grid 12) := box19941_11_gram168_run32Rows.map Grid.ofRows
private theorem box19941_11_gram168_run32_eq : (box19941_11_gram168_run0.bind (run row19941Orientation.signs 10 0xa263a253a36263b0321021b560b4b2a3a26364b0)) = box19941_11_gram168_run32 := by decide +kernel

private theorem box19941_11_gram168_run : box19941_11_gram167_left.bind (run row19941Orientation.signs 42 0xa263a253a36263b0321021b560b4b2a3a26364b0b6a7a67563756052a6326532637550b4b754a2536532632075baa5b360526532a341b041504140316520b7547453605243515041403175ba43baa5b4a1b454b1) = box19941_11_gram168_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xa263a253a36263b0321021b560b4b2a3a26364b0b6a7a67563756052a6326532637550b4b754a2536532632075baa5b360526532a341b041504140316520b7547453605243515041403175ba43baa5b4a1b454b1 box19941_11_gram168_run0_eq (box19941_11_gram168_run32_eq)

def box19941_11_gram168 : Tree 12 := .close 42 0xa263a253a36263b0321021b560b4b2a3a26364b0b6a7a67563756052a6326532637550b4b754a2536532632075baa5b360526532a341b041504140316520b7547453605243515041403175ba43baa5b4a1b454b1
private theorem box19941_11_gram168_checked : box19941_11_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram167_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram168_run (by decide +kernel)

private def box19941_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram167_right.bind (run row19941Orientation.signs 31 0xb07370b4b0736532632074bab73070b4b073605274ba50b1b73070b4b07374ba70b4b754b07375ba74ba70b4b75475ba74bab754a5b375ba74baa5b454b1))).map Grid.toRows)
private def box19941_11_gram169_run0 : Option (Grid 12) := box19941_11_gram169_run0Rows.map Grid.ofRows
private theorem box19941_11_gram169_run0_eq : (box19941_11_gram167_right.bind (run row19941Orientation.signs 31 0xb07370b4b0736532632074bab73070b4b073605274ba50b1b73070b4b07374ba70b4b754b07375ba74ba70b4b75475ba74bab754a5b375ba74baa5b454b1)) = box19941_11_gram169_run0 := by decide +kernel

private theorem box19941_11_gram169_run : box19941_11_gram167_right.bind (run row19941Orientation.signs 31 0xb07370b4b0736532632074bab73070b4b073605274ba50b1b73070b4b07374ba70b4b754b07375ba74ba70b4b75475ba74bab754a5b375ba74baa5b454b1) = box19941_11_gram169_run0 :=
  box19941_11_gram169_run0_eq

private def box19941_11_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram169_run0 0 0 1 11 (101108986783525) false).map Grid.toRows)
private def box19941_11_gram169_left : Option (Grid 12) := box19941_11_gram169_leftRows.map Grid.ofRows
private theorem box19941_11_gram169_left_eq : splitChild? row19941Orientation.signs box19941_11_gram169_run0 0 0 1 11 (101108986783525) false = box19941_11_gram169_left := by decide +kernel

private def box19941_11_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram169_run0 0 0 1 11 (101108986783525) true).map Grid.toRows)
private def box19941_11_gram169_right : Option (Grid 12) := box19941_11_gram169_rightRows.map Grid.ofRows
private theorem box19941_11_gram169_right_eq : splitChild? row19941Orientation.signs box19941_11_gram169_run0 0 0 1 11 (101108986783525) true = box19941_11_gram169_right := by decide +kernel

private def box19941_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram169_left.bind (run row19941Orientation.signs 32 0x206560b450b465b3b6a3b0a3a073a362653263b03210a2b360b3b253b632b68021308694a34164b063203210b6a7a27621b572b3a653b253725365324351b251a05184b0b73021306320321021b5a1b4605254b150b1b051))).map Grid.toRows)
private def box19941_11_gram170_run0 : Option (Grid 12) := box19941_11_gram170_run0Rows.map Grid.ofRows
private theorem box19941_11_gram170_run0_eq : (box19941_11_gram169_left.bind (run row19941Orientation.signs 32 0x206560b450b465b3b6a3b0a3a073a362653263b03210a2b360b3b253b632b68021308694a34164b063203210b6a7a27621b572b3a653b253725365324351b251a05184b0b73021306320321021b5a1b4605254b150b1b051)) = box19941_11_gram170_run0 := by decide +kernel

private def box19941_11_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram170_run0.bind (run row19941Orientation.signs 12 0x206560b450b465b3b6a3b0a3a073a362653263b03210a2b3))).map Grid.toRows)
private def box19941_11_gram170_run32 : Option (Grid 12) := box19941_11_gram170_run32Rows.map Grid.ofRows
private theorem box19941_11_gram170_run32_eq : (box19941_11_gram170_run0.bind (run row19941Orientation.signs 12 0x206560b450b465b3b6a3b0a3a073a362653263b03210a2b3)) = box19941_11_gram170_run32 := by decide +kernel

private theorem box19941_11_gram170_run : box19941_11_gram169_left.bind (run row19941Orientation.signs 44 0x206560b450b465b3b6a3b0a3a073a362653263b03210a2b360b3b253b632b68021308694a34164b063203210b6a7a27621b572b3a653b253725365324351b251a05184b0b73021306320321021b5a1b4605254b150b1b051) = box19941_11_gram170_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x206560b450b465b3b6a3b0a3a073a362653263b03210a2b360b3b253b632b68021308694a34164b063203210b6a7a27621b572b3a653b253725365324351b251a05184b0b73021306320321021b5a1b4605254b150b1b051 box19941_11_gram170_run0_eq (box19941_11_gram170_run32_eq)

def box19941_11_gram170 : Tree 12 := .close 44 0x206560b450b465b3b6a3b0a3a073a362653263b03210a2b360b3b253b632b68021308694a34164b063203210b6a7a27621b572b3a653b253725365324351b251a05184b0b73021306320321021b5a1b4605254b150b1b051
private theorem box19941_11_gram170_checked : box19941_11_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram169_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram170_run (by decide +kernel)

private def box19941_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram169_right.bind (run row19941Orientation.signs 32 0xa16565b461a4a154b6a3a563a6536152653264b063b0b630b632b6a76375b754a653653263756532637575b4a34174ba65324351b7306320a1b470b3605254b150b1b051))).map Grid.toRows)
private def box19941_11_gram171_run0 : Option (Grid 12) := box19941_11_gram171_run0Rows.map Grid.ofRows
private theorem box19941_11_gram171_run0_eq : (box19941_11_gram169_right.bind (run row19941Orientation.signs 32 0xa16565b461a4a154b6a3a563a6536152653264b063b0b630b632b6a76375b754a653653263756532637575b4a34174ba65324351b7306320a1b470b3605254b150b1b051)) = box19941_11_gram171_run0 := by decide +kernel

private def box19941_11_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram171_run0.bind (run row19941Orientation.signs 2 0xa16565b4))).map Grid.toRows)
private def box19941_11_gram171_run32 : Option (Grid 12) := box19941_11_gram171_run32Rows.map Grid.ofRows
private theorem box19941_11_gram171_run32_eq : (box19941_11_gram171_run0.bind (run row19941Orientation.signs 2 0xa16565b4)) = box19941_11_gram171_run32 := by decide +kernel

private theorem box19941_11_gram171_run : box19941_11_gram169_right.bind (run row19941Orientation.signs 34 0xa16565b461a4a154b6a3a563a6536152653264b063b0b630b632b6a76375b754a653653263756532637575b4a34174ba65324351b7306320a1b470b3605254b150b1b051) = box19941_11_gram171_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xa16565b461a4a154b6a3a563a6536152653264b063b0b630b632b6a76375b754a653653263756532637575b4a34174ba65324351b7306320a1b470b3605254b150b1b051 box19941_11_gram171_run0_eq (box19941_11_gram171_run32_eq)

def box19941_11_gram171 : Tree 12 := .close 34 0xa16565b461a4a154b6a3a563a6536152653264b063b0b630b632b6a76375b754a653653263756532637575b4a34174ba65324351b7306320a1b470b3605254b150b1b051
private theorem box19941_11_gram171_checked : box19941_11_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram169_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram171_run (by decide +kernel)

def box19941_11_gram169 : Tree 12 := .split 31 0xb07370b4b0736532632074bab73070b4b073605274ba50b1b73070b4b07374ba70b4b754b07375ba74ba70b4b75475ba74bab754a5b375ba74baa5b454b1 1 11 (101108986783525) box19941_11_gram170 box19941_11_gram171
private theorem box19941_11_gram169_checked : box19941_11_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram167_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram169_run box19941_11_gram169_left_eq box19941_11_gram169_right_eq box19941_11_gram170_checked box19941_11_gram171_checked

def box19941_11_gram167 : Tree 12 := .split 1 0xb731 4 11 (42833702452090) box19941_11_gram168 box19941_11_gram169
private theorem box19941_11_gram167_checked : box19941_11_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram166_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram167_run box19941_11_gram167_left_eq box19941_11_gram167_right_eq box19941_11_gram168_checked box19941_11_gram169_checked

private def box19941_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram166_right.bind (run row19941Orientation.signs 18 0x312032baa27672b3a653b2535362a5326532a341723121306320321043b521b5a2b3b253))).map Grid.toRows)
private def box19941_11_gram172_run0 : Option (Grid 12) := box19941_11_gram172_run0Rows.map Grid.ofRows
private theorem box19941_11_gram172_run0_eq : (box19941_11_gram166_right.bind (run row19941Orientation.signs 18 0x312032baa27672b3a653b2535362a5326532a341723121306320321043b521b5a2b3b253)) = box19941_11_gram172_run0 := by decide +kernel

private theorem box19941_11_gram172_run : box19941_11_gram166_right.bind (run row19941Orientation.signs 18 0x312032baa27672b3a653b2535362a5326532a341723121306320321043b521b5a2b3b253) = box19941_11_gram172_run0 :=
  box19941_11_gram172_run0_eq

def box19941_11_gram172 : Tree 12 := .close 18 0x312032baa27672b3a653b2535362a5326532a341723121306320321043b521b5a2b3b253
private theorem box19941_11_gram172_checked : box19941_11_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram166_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram172_run (by decide +kernel)

def box19941_11_gram166 : Tree 12 := .split 8 0xa3414351a2b5a1b4b25354b1b251b051 3 11 (-89453929917239) box19941_11_gram167 box19941_11_gram172
private theorem box19941_11_gram166_checked : box19941_11_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram154_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram166_run box19941_11_gram166_left_eq box19941_11_gram166_right_eq box19941_11_gram167_checked box19941_11_gram172_checked

def box19941_11_gram154 : Tree 12 := .split 0 0x0 1 11 (89453929917238) box19941_11_gram155 box19941_11_gram166
private theorem box19941_11_gram154_checked : box19941_11_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram153_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram154_run box19941_11_gram154_left_eq box19941_11_gram154_right_eq box19941_11_gram155_checked box19941_11_gram166_checked

private theorem box19941_11_gram173_run : box19941_11_gram153_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram153_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram153_right

private def box19941_11_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram153_right 0 0 1 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram173_left : Option (Grid 12) := box19941_11_gram173_leftRows.map Grid.ofRows
private theorem box19941_11_gram173_left_eq : splitChild? row19941Orientation.signs box19941_11_gram153_right 0 0 1 11 (89453929917238) false = box19941_11_gram173_left := by decide +kernel

private def box19941_11_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram153_right 0 0 1 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram173_right : Option (Grid 12) := box19941_11_gram173_rightRows.map Grid.ofRows
private theorem box19941_11_gram173_right_eq : splitChild? row19941Orientation.signs box19941_11_gram153_right 0 0 1 11 (89453929917238) true = box19941_11_gram173_right := by decide +kernel

private def box19941_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram173_left.bind (run row19941Orientation.signs 3 0x7430435154b1))).map Grid.toRows)
private def box19941_11_gram174_run0 : Option (Grid 12) := box19941_11_gram174_run0Rows.map Grid.ofRows
private theorem box19941_11_gram174_run0_eq : (box19941_11_gram173_left.bind (run row19941Orientation.signs 3 0x7430435154b1)) = box19941_11_gram174_run0 := by decide +kernel

private theorem box19941_11_gram174_run : box19941_11_gram173_left.bind (run row19941Orientation.signs 3 0x7430435154b1) = box19941_11_gram174_run0 :=
  box19941_11_gram174_run0_eq

private def box19941_11_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram174_run0 0 0 4 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram174_left : Option (Grid 12) := box19941_11_gram174_leftRows.map Grid.ofRows
private theorem box19941_11_gram174_left_eq : splitChild? row19941Orientation.signs box19941_11_gram174_run0 0 0 4 11 (89453929917238) false = box19941_11_gram174_left := by decide +kernel

private def box19941_11_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram174_run0 0 0 4 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram174_right : Option (Grid 12) := box19941_11_gram174_rightRows.map Grid.ofRows
private theorem box19941_11_gram174_right_eq : splitChild? row19941Orientation.signs box19941_11_gram174_run0 0 0 4 11 (89453929917238) true = box19941_11_gram174_right := by decide +kernel

private def box19941_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram174_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1))).map Grid.toRows)
private def box19941_11_gram175_run0 : Option (Grid 12) := box19941_11_gram175_run0Rows.map Grid.ofRows
private theorem box19941_11_gram175_run0_eq : (box19941_11_gram174_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1)) = box19941_11_gram175_run0 := by decide +kernel

private theorem box19941_11_gram175_run : box19941_11_gram174_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1) = box19941_11_gram175_run0 :=
  box19941_11_gram175_run0_eq

private def box19941_11_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram175_run0 0 0 3 11 (-89453929917239) false).map Grid.toRows)
private def box19941_11_gram175_left : Option (Grid 12) := box19941_11_gram175_leftRows.map Grid.ofRows
private theorem box19941_11_gram175_left_eq : splitChild? row19941Orientation.signs box19941_11_gram175_run0 0 0 3 11 (-89453929917239) false = box19941_11_gram175_left := by decide +kernel

private def box19941_11_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram175_run0 0 0 3 11 (-89453929917239) true).map Grid.toRows)
private def box19941_11_gram175_right : Option (Grid 12) := box19941_11_gram175_rightRows.map Grid.ofRows
private theorem box19941_11_gram175_right_eq : splitChild? row19941Orientation.signs box19941_11_gram175_run0 0 0 3 11 (-89453929917239) true = box19941_11_gram175_right := by decide +kernel

private def box19941_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram175_left.bind (run row19941Orientation.signs 19 0xba71b74174bab7a1b74174ba71bab74174bab75474bab75475ba74bab75475ba74ba74b1b731))).map Grid.toRows)
private def box19941_11_gram176_run0 : Option (Grid 12) := box19941_11_gram176_run0Rows.map Grid.ofRows
private theorem box19941_11_gram176_run0_eq : (box19941_11_gram175_left.bind (run row19941Orientation.signs 19 0xba71b74174bab7a1b74174ba71bab74174bab75474bab75475ba74bab75475ba74ba74b1b731)) = box19941_11_gram176_run0 := by decide +kernel

private theorem box19941_11_gram176_run : box19941_11_gram175_left.bind (run row19941Orientation.signs 19 0xba71b74174bab7a1b74174ba71bab74174bab75474bab75475ba74bab75475ba74ba74b1b731) = box19941_11_gram176_run0 :=
  box19941_11_gram176_run0_eq

def box19941_11_gram176 : Tree 12 := .close 19 0xba71b74174bab7a1b74174ba71bab74174bab75474bab75475ba74bab75475ba74ba74b1b731
private theorem box19941_11_gram176_checked : box19941_11_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram175_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram176_run (by decide +kernel)

private def box19941_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram175_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_11_gram177_run0 : Option (Grid 12) := box19941_11_gram177_run0Rows.map Grid.ofRows
private theorem box19941_11_gram177_run0_eq : (box19941_11_gram175_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_11_gram177_run0 := by decide +kernel

private theorem box19941_11_gram177_run : box19941_11_gram175_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_11_gram177_run0 :=
  box19941_11_gram177_run0_eq

def box19941_11_gram177 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_11_gram177_checked : box19941_11_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram175_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram177_run (by decide +kernel)

def box19941_11_gram175 : Tree 12 := .split 3 0xa5b4a1b454b1 3 11 (-89453929917239) box19941_11_gram176 box19941_11_gram177
private theorem box19941_11_gram175_checked : box19941_11_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram174_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram175_run box19941_11_gram175_left_eq box19941_11_gram175_right_eq box19941_11_gram176_checked box19941_11_gram177_checked

private def box19941_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram174_right.bind (run row19941Orientation.signs 3 0xa5b1a1b454b1))).map Grid.toRows)
private def box19941_11_gram178_run0 : Option (Grid 12) := box19941_11_gram178_run0Rows.map Grid.ofRows
private theorem box19941_11_gram178_run0_eq : (box19941_11_gram174_right.bind (run row19941Orientation.signs 3 0xa5b1a1b454b1)) = box19941_11_gram178_run0 := by decide +kernel

private theorem box19941_11_gram178_run : box19941_11_gram174_right.bind (run row19941Orientation.signs 3 0xa5b1a1b454b1) = box19941_11_gram178_run0 :=
  box19941_11_gram178_run0_eq

private def box19941_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram178_run0 0 0 3 11 (-89453929917239) false).map Grid.toRows)
private def box19941_11_gram178_left : Option (Grid 12) := box19941_11_gram178_leftRows.map Grid.ofRows
private theorem box19941_11_gram178_left_eq : splitChild? row19941Orientation.signs box19941_11_gram178_run0 0 0 3 11 (-89453929917239) false = box19941_11_gram178_left := by decide +kernel

private def box19941_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram178_run0 0 0 3 11 (-89453929917239) true).map Grid.toRows)
private def box19941_11_gram178_right : Option (Grid 12) := box19941_11_gram178_rightRows.map Grid.ofRows
private theorem box19941_11_gram178_right_eq : splitChild? row19941Orientation.signs box19941_11_gram178_run0 0 0 3 11 (-89453929917239) true = box19941_11_gram178_right := by decide +kernel

private def box19941_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram178_left.bind (run row19941Orientation.signs 11 0xba71b74174ba71bab1a7b7a4b75474ba75a474b1b731))).map Grid.toRows)
private def box19941_11_gram179_run0 : Option (Grid 12) := box19941_11_gram179_run0Rows.map Grid.ofRows
private theorem box19941_11_gram179_run0_eq : (box19941_11_gram178_left.bind (run row19941Orientation.signs 11 0xba71b74174ba71bab1a7b7a4b75474ba75a474b1b731)) = box19941_11_gram179_run0 := by decide +kernel

private theorem box19941_11_gram179_run : box19941_11_gram178_left.bind (run row19941Orientation.signs 11 0xba71b74174ba71bab1a7b7a4b75474ba75a474b1b731) = box19941_11_gram179_run0 :=
  box19941_11_gram179_run0_eq

def box19941_11_gram179 : Tree 12 := .close 11 0xba71b74174ba71bab1a7b7a4b75474ba75a474b1b731
private theorem box19941_11_gram179_checked : box19941_11_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram178_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram179_run (by decide +kernel)

private def box19941_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram178_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_11_gram180_run0 : Option (Grid 12) := box19941_11_gram180_run0Rows.map Grid.ofRows
private theorem box19941_11_gram180_run0_eq : (box19941_11_gram178_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_11_gram180_run0 := by decide +kernel

private theorem box19941_11_gram180_run : box19941_11_gram178_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_11_gram180_run0 :=
  box19941_11_gram180_run0_eq

def box19941_11_gram180 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_11_gram180_checked : box19941_11_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram178_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram180_run (by decide +kernel)

def box19941_11_gram178 : Tree 12 := .split 3 0xa5b1a1b454b1 3 11 (-89453929917239) box19941_11_gram179 box19941_11_gram180
private theorem box19941_11_gram178_checked : box19941_11_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram174_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram178_run box19941_11_gram178_left_eq box19941_11_gram178_right_eq box19941_11_gram179_checked box19941_11_gram180_checked

def box19941_11_gram174 : Tree 12 := .split 3 0x7430435154b1 4 11 (89453929917238) box19941_11_gram175 box19941_11_gram178
private theorem box19941_11_gram174_checked : box19941_11_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram173_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram174_run box19941_11_gram174_left_eq box19941_11_gram174_right_eq box19941_11_gram175_checked box19941_11_gram178_checked

private def box19941_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram173_right.bind (run row19941Orientation.signs 7 0x4351b721a2b5b25354b1b251b051))).map Grid.toRows)
private def box19941_11_gram181_run0 : Option (Grid 12) := box19941_11_gram181_run0Rows.map Grid.ofRows
private theorem box19941_11_gram181_run0_eq : (box19941_11_gram173_right.bind (run row19941Orientation.signs 7 0x4351b721a2b5b25354b1b251b051)) = box19941_11_gram181_run0 := by decide +kernel

private theorem box19941_11_gram181_run : box19941_11_gram173_right.bind (run row19941Orientation.signs 7 0x4351b721a2b5b25354b1b251b051) = box19941_11_gram181_run0 :=
  box19941_11_gram181_run0_eq

private def box19941_11_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram181_run0 0 0 4 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram181_left : Option (Grid 12) := box19941_11_gram181_leftRows.map Grid.ofRows
private theorem box19941_11_gram181_left_eq : splitChild? row19941Orientation.signs box19941_11_gram181_run0 0 0 4 11 (89453929917238) false = box19941_11_gram181_left := by decide +kernel

private def box19941_11_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram181_run0 0 0 4 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram181_right : Option (Grid 12) := box19941_11_gram181_rightRows.map Grid.ofRows
private theorem box19941_11_gram181_right_eq : splitChild? row19941Orientation.signs box19941_11_gram181_run0 0 0 4 11 (89453929917238) true = box19941_11_gram181_right := by decide +kernel

private def box19941_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram181_left.bind (run row19941Orientation.signs 32 0x74ba4296219664b561b5637561b460b4b9749174b653b632653264b1b671937192719761b74174bab6a7637575b461b4b674a674917472536152653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab6a76375617575b4a67464b1b671b74174ba617575b4b74174bab6a7a65365326571b74174ba71baa37575b4b75474ba75b4b75475ba74bab75475ba74bab754a3417430435175baa5b4a1b454b1))).map Grid.toRows)
private def box19941_11_gram182_run0 : Option (Grid 12) := box19941_11_gram182_run0Rows.map Grid.ofRows
private theorem box19941_11_gram182_run0_eq : (box19941_11_gram181_left.bind (run row19941Orientation.signs 32 0x74ba4296219664b561b5637561b460b4b9749174b653b632653264b1b671937192719761b74174bab6a7637575b461b4b674a674917472536152653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab6a76375617575b4a67464b1b671b74174ba617575b4b74174bab6a7a65365326571b74174ba71baa37575b4b75474ba75b4b75475ba74bab75475ba74bab754a3417430435175baa5b4a1b454b1)) = box19941_11_gram182_run0 := by decide +kernel

private def box19941_11_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram182_run0.bind (run row19941Orientation.signs 32 0x74ba4296219664b561b5637561b460b4b9749174b653b632653264b1b671937192719761b74174bab6a7637575b461b4b674a674917472536152653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab6a76375617575b4a67464b1b671))).map Grid.toRows)
private def box19941_11_gram182_run32 : Option (Grid 12) := box19941_11_gram182_run32Rows.map Grid.ofRows
private theorem box19941_11_gram182_run32_eq : (box19941_11_gram182_run0.bind (run row19941Orientation.signs 32 0x74ba4296219664b561b5637561b460b4b9749174b653b632653264b1b671937192719761b74174bab6a7637575b461b4b674a674917472536152653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab6a76375617575b4a67464b1b671)) = box19941_11_gram182_run32 := by decide +kernel

private def box19941_11_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram182_run32.bind (run row19941Orientation.signs 23 0x74ba4296219664b561b5637561b460b4b9749174b653b632653264b1b671937192719761b74174bab6a7637575b4))).map Grid.toRows)
private def box19941_11_gram182_run64 : Option (Grid 12) := box19941_11_gram182_run64Rows.map Grid.ofRows
private theorem box19941_11_gram182_run64_eq : (box19941_11_gram182_run32.bind (run row19941Orientation.signs 23 0x74ba4296219664b561b5637561b460b4b9749174b653b632653264b1b671937192719761b74174bab6a7637575b4)) = box19941_11_gram182_run64 := by decide +kernel

private theorem box19941_11_gram182_run : box19941_11_gram181_left.bind (run row19941Orientation.signs 87 0x74ba4296219664b561b5637561b460b4b9749174b653b632653264b1b671937192719761b74174bab6a7637575b461b4b674a674917472536152653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab6a76375617575b4a67464b1b671b74174ba617575b4b74174bab6a7a65365326571b74174ba71baa37575b4b75474ba75b4b75475ba74bab75475ba74bab754a3417430435175baa5b4a1b454b1) = box19941_11_gram182_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0x74ba4296219664b561b5637561b460b4b9749174b653b632653264b1b671937192719761b74174bab6a7637575b461b4b674a674917472536152653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab6a76375617575b4a67464b1b671b74174ba617575b4b74174bab6a7a65365326571b74174ba71baa37575b4b75474ba75b4b75475ba74bab75475ba74bab754a3417430435175baa5b4a1b454b1 box19941_11_gram182_run0_eq (run_from_eq row19941Orientation.signs 32 23 0x74ba4296219664b561b5637561b460b4b9749174b653b632653264b1b671937192719761b74174bab6a7637575b461b4b674a674917472536152653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab6a76375617575b4a67464b1b671 box19941_11_gram182_run32_eq (box19941_11_gram182_run64_eq))

private def box19941_11_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram182_run64 0 0 3 11 (-89453929917239) false).map Grid.toRows)
private def box19941_11_gram182_left : Option (Grid 12) := box19941_11_gram182_leftRows.map Grid.ofRows
private theorem box19941_11_gram182_left_eq : splitChild? row19941Orientation.signs box19941_11_gram182_run64 0 0 3 11 (-89453929917239) false = box19941_11_gram182_left := by decide +kernel

private def box19941_11_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram182_run64 0 0 3 11 (-89453929917239) true).map Grid.toRows)
private def box19941_11_gram182_right : Option (Grid 12) := box19941_11_gram182_rightRows.map Grid.ofRows
private theorem box19941_11_gram182_right_eq : splitChild? row19941Orientation.signs box19941_11_gram182_run64 0 0 3 11 (-89453929917239) true = box19941_11_gram182_right := by decide +kernel

private def box19941_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram182_left.bind (run row19941Orientation.signs 13 0x91729742714242b1b29172919761926172619231213061203210))).map Grid.toRows)
private def box19941_11_gram183_run0 : Option (Grid 12) := box19941_11_gram183_run0Rows.map Grid.ofRows
private theorem box19941_11_gram183_run0_eq : (box19941_11_gram182_left.bind (run row19941Orientation.signs 13 0x91729742714242b1b29172919761926172619231213061203210)) = box19941_11_gram183_run0 := by decide +kernel

private theorem box19941_11_gram183_run : box19941_11_gram182_left.bind (run row19941Orientation.signs 13 0x91729742714242b1b29172919761926172619231213061203210) = box19941_11_gram183_run0 :=
  box19941_11_gram183_run0_eq

def box19941_11_gram183 : Tree 12 := .close 13 0x91729742714242b1b29172919761926172619231213061203210
private theorem box19941_11_gram183_checked : box19941_11_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram182_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram183_run (by decide +kernel)

private def box19941_11_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram182_right.bind (run row19941Orientation.signs 7 0x916261526532923163b021303210))).map Grid.toRows)
private def box19941_11_gram184_run0 : Option (Grid 12) := box19941_11_gram184_run0Rows.map Grid.ofRows
private theorem box19941_11_gram184_run0_eq : (box19941_11_gram182_right.bind (run row19941Orientation.signs 7 0x916261526532923163b021303210)) = box19941_11_gram184_run0 := by decide +kernel

private theorem box19941_11_gram184_run : box19941_11_gram182_right.bind (run row19941Orientation.signs 7 0x916261526532923163b021303210) = box19941_11_gram184_run0 :=
  box19941_11_gram184_run0_eq

def box19941_11_gram184 : Tree 12 := .close 7 0x916261526532923163b021303210
private theorem box19941_11_gram184_checked : box19941_11_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram182_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram184_run (by decide +kernel)

def box19941_11_gram182 : Tree 12 := .split 87 0x74ba4296219664b561b5637561b460b4b9749174b653b632653264b1b671937192719761b74174bab6a7637575b461b4b674a674917472536152653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab6a76375617575b4a67464b1b671b74174ba617575b4b74174bab6a7a65365326571b74174ba71baa37575b4b75474ba75b4b75475ba74bab75475ba74bab754a3417430435175baa5b4a1b454b1 3 11 (-89453929917239) box19941_11_gram183 box19941_11_gram184
private theorem box19941_11_gram182_checked : box19941_11_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram181_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram182_run box19941_11_gram182_left_eq box19941_11_gram182_right_eq box19941_11_gram183_checked box19941_11_gram184_checked

private def box19941_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram181_right.bind (run row19941Orientation.signs 2 0xa5b4a1b4))).map Grid.toRows)
private def box19941_11_gram185_run0 : Option (Grid 12) := box19941_11_gram185_run0Rows.map Grid.ofRows
private theorem box19941_11_gram185_run0_eq : (box19941_11_gram181_right.bind (run row19941Orientation.signs 2 0xa5b4a1b4)) = box19941_11_gram185_run0 := by decide +kernel

private theorem box19941_11_gram185_run : box19941_11_gram181_right.bind (run row19941Orientation.signs 2 0xa5b4a1b4) = box19941_11_gram185_run0 :=
  box19941_11_gram185_run0_eq

private def box19941_11_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram185_run0 0 0 3 11 (-89453929917239) false).map Grid.toRows)
private def box19941_11_gram185_left : Option (Grid 12) := box19941_11_gram185_leftRows.map Grid.ofRows
private theorem box19941_11_gram185_left_eq : splitChild? row19941Orientation.signs box19941_11_gram185_run0 0 0 3 11 (-89453929917239) false = box19941_11_gram185_left := by decide +kernel

private def box19941_11_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram185_run0 0 0 3 11 (-89453929917239) true).map Grid.toRows)
private def box19941_11_gram185_right : Option (Grid 12) := box19941_11_gram185_rightRows.map Grid.ofRows
private theorem box19941_11_gram185_right_eq : splitChild? row19941Orientation.signs box19941_11_gram185_run0 0 0 3 11 (-89453929917239) true = box19941_11_gram185_right := by decide +kernel

private def box19941_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram185_left.bind (run row19941Orientation.signs 27 0xb6a1b671a67161b961b7b6a761a7a1b491b491a4b974a974a67464b1b671b471b74174ba71ba617575b4b7a1b741754174ba71bab731))).map Grid.toRows)
private def box19941_11_gram186_run0 : Option (Grid 12) := box19941_11_gram186_run0Rows.map Grid.ofRows
private theorem box19941_11_gram186_run0_eq : (box19941_11_gram185_left.bind (run row19941Orientation.signs 27 0xb6a1b671a67161b961b7b6a761a7a1b491b491a4b974a974a67464b1b671b471b74174ba71ba617575b4b7a1b741754174ba71bab731)) = box19941_11_gram186_run0 := by decide +kernel

private theorem box19941_11_gram186_run : box19941_11_gram185_left.bind (run row19941Orientation.signs 27 0xb6a1b671a67161b961b7b6a761a7a1b491b491a4b974a974a67464b1b671b471b74174ba71ba617575b4b7a1b741754174ba71bab731) = box19941_11_gram186_run0 :=
  box19941_11_gram186_run0_eq

def box19941_11_gram186 : Tree 12 := .close 27 0xb6a1b671a67161b961b7b6a761a7a1b491b491a4b974a974a67464b1b671b471b74174ba71ba617575b4b7a1b741754174ba71bab731
private theorem box19941_11_gram186_checked : box19941_11_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram185_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram186_run (by decide +kernel)

private def box19941_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram185_right.bind (run row19941Orientation.signs 25 0xa372a362a632a2b1a341723163203210a27643b521b572b3a653b2535362605265327231502121306320321021b5a354b253))).map Grid.toRows)
private def box19941_11_gram187_run0 : Option (Grid 12) := box19941_11_gram187_run0Rows.map Grid.ofRows
private theorem box19941_11_gram187_run0_eq : (box19941_11_gram185_right.bind (run row19941Orientation.signs 25 0xa372a362a632a2b1a341723163203210a27643b521b572b3a653b2535362605265327231502121306320321021b5a354b253)) = box19941_11_gram187_run0 := by decide +kernel

private theorem box19941_11_gram187_run : box19941_11_gram185_right.bind (run row19941Orientation.signs 25 0xa372a362a632a2b1a341723163203210a27643b521b572b3a653b2535362605265327231502121306320321021b5a354b253) = box19941_11_gram187_run0 :=
  box19941_11_gram187_run0_eq

def box19941_11_gram187 : Tree 12 := .close 25 0xa372a362a632a2b1a341723163203210a27643b521b572b3a653b2535362605265327231502121306320321021b5a354b253
private theorem box19941_11_gram187_checked : box19941_11_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram185_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram187_run (by decide +kernel)

def box19941_11_gram185 : Tree 12 := .split 2 0xa5b4a1b4 3 11 (-89453929917239) box19941_11_gram186 box19941_11_gram187
private theorem box19941_11_gram185_checked : box19941_11_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram181_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram185_run box19941_11_gram185_left_eq box19941_11_gram185_right_eq box19941_11_gram186_checked box19941_11_gram187_checked

def box19941_11_gram181 : Tree 12 := .split 7 0x4351b721a2b5b25354b1b251b051 4 11 (89453929917238) box19941_11_gram182 box19941_11_gram185
private theorem box19941_11_gram181_checked : box19941_11_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram173_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram181_run box19941_11_gram181_left_eq box19941_11_gram181_right_eq box19941_11_gram182_checked box19941_11_gram185_checked

def box19941_11_gram173 : Tree 12 := .split 0 0x0 1 11 (89453929917238) box19941_11_gram174 box19941_11_gram181
private theorem box19941_11_gram173_checked : box19941_11_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram153_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram173_run box19941_11_gram173_left_eq box19941_11_gram173_right_eq box19941_11_gram174_checked box19941_11_gram181_checked

def box19941_11_gram153 : Tree 12 := .split 0 0x0 4 11 (66143816184664) box19941_11_gram154 box19941_11_gram173
private theorem box19941_11_gram153_checked : box19941_11_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram152_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram153_run box19941_11_gram153_left_eq box19941_11_gram153_right_eq box19941_11_gram154_checked box19941_11_gram173_checked

private def box19941_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram152_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_11_gram188_run0 : Option (Grid 12) := box19941_11_gram188_run0Rows.map Grid.ofRows
private theorem box19941_11_gram188_run0_eq : (box19941_11_gram152_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_11_gram188_run0 := by decide +kernel

private theorem box19941_11_gram188_run : box19941_11_gram152_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_11_gram188_run0 :=
  box19941_11_gram188_run0_eq

def box19941_11_gram188 : Tree 12 := .close 2 0xb253b231
private theorem box19941_11_gram188_checked : box19941_11_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram152_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram188_run (by decide +kernel)

def box19941_11_gram152 : Tree 12 := .split 0 0x0 3 11 (-66143816184665) box19941_11_gram153 box19941_11_gram188
private theorem box19941_11_gram152_checked : box19941_11_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram136_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram152_run box19941_11_gram152_left_eq box19941_11_gram152_right_eq box19941_11_gram153_checked box19941_11_gram188_checked

def box19941_11_gram136 : Tree 12 := .split 0 0x0 1 11 (66143816184664) box19941_11_gram137 box19941_11_gram152
theorem box19941_11_gram136_checked : box19941_11_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram135_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram136_run box19941_11_gram136_left_eq box19941_11_gram136_right_eq box19941_11_gram137_checked box19941_11_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
