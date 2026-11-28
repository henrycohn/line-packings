module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

/-! # Gram checks for row 19941 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_10_gram141_run : box19941_10_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram1_right

private def box19941_10_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram1_right 0 0 4 11 (112401667432164) false).map Grid.toRows)
private def box19941_10_gram141_left : Option (Grid 12) := box19941_10_gram141_leftRows.map Grid.ofRows
private theorem box19941_10_gram141_left_eq : splitChild? row19941Orientation.signs box19941_10_gram1_right 0 0 4 11 (112401667432164) false = box19941_10_gram141_left := by decide +kernel

private def box19941_10_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram1_right 0 0 4 11 (112401667432164) true).map Grid.toRows)
private def box19941_10_gram141_right : Option (Grid 12) := box19941_10_gram141_rightRows.map Grid.ofRows
private theorem box19941_10_gram141_right_eq : splitChild? row19941Orientation.signs box19941_10_gram1_right 0 0 4 11 (112401667432164) true = box19941_10_gram141_right := by decide +kernel

private theorem box19941_10_gram142_run : box19941_10_gram141_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram141_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram141_left

private def box19941_10_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram141_left 0 0 3 11 (-65692610834926) false).map Grid.toRows)
private def box19941_10_gram142_left : Option (Grid 12) := box19941_10_gram142_leftRows.map Grid.ofRows
private theorem box19941_10_gram142_left_eq : splitChild? row19941Orientation.signs box19941_10_gram141_left 0 0 3 11 (-65692610834926) false = box19941_10_gram142_left := by decide +kernel

private def box19941_10_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram141_left 0 0 3 11 (-65692610834926) true).map Grid.toRows)
private def box19941_10_gram142_right : Option (Grid 12) := box19941_10_gram142_rightRows.map Grid.ofRows
private theorem box19941_10_gram142_right_eq : splitChild? row19941Orientation.signs box19941_10_gram141_left 0 0 3 11 (-65692610834926) true = box19941_10_gram142_right := by decide +kernel

private theorem box19941_10_gram143_run : box19941_10_gram142_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram142_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram142_left

private def box19941_10_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram142_left 0 0 1 11 (65692610834925) false).map Grid.toRows)
private def box19941_10_gram143_left : Option (Grid 12) := box19941_10_gram143_leftRows.map Grid.ofRows
private theorem box19941_10_gram143_left_eq : splitChild? row19941Orientation.signs box19941_10_gram142_left 0 0 1 11 (65692610834925) false = box19941_10_gram143_left := by decide +kernel

private def box19941_10_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram142_left 0 0 1 11 (65692610834925) true).map Grid.toRows)
private def box19941_10_gram143_right : Option (Grid 12) := box19941_10_gram143_rightRows.map Grid.ofRows
private theorem box19941_10_gram143_right_eq : splitChild? row19941Orientation.signs box19941_10_gram142_left 0 0 1 11 (65692610834925) true = box19941_10_gram143_right := by decide +kernel

private theorem box19941_10_gram144_run : box19941_10_gram143_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram143_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram143_left

private def box19941_10_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram143_left 0 0 4 11 (65692610834925) false).map Grid.toRows)
private def box19941_10_gram144_left : Option (Grid 12) := box19941_10_gram144_leftRows.map Grid.ofRows
private theorem box19941_10_gram144_left_eq : splitChild? row19941Orientation.signs box19941_10_gram143_left 0 0 4 11 (65692610834925) false = box19941_10_gram144_left := by decide +kernel

private def box19941_10_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram143_left 0 0 4 11 (65692610834925) true).map Grid.toRows)
private def box19941_10_gram144_right : Option (Grid 12) := box19941_10_gram144_rightRows.map Grid.ofRows
private theorem box19941_10_gram144_right_eq : splitChild? row19941Orientation.signs box19941_10_gram143_left 0 0 4 11 (65692610834925) true = box19941_10_gram144_right := by decide +kernel

private theorem box19941_10_gram145_run : box19941_10_gram144_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram144_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram144_left

private def box19941_10_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram144_left 0 0 1 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram145_left : Option (Grid 12) := box19941_10_gram145_leftRows.map Grid.ofRows
private theorem box19941_10_gram145_left_eq : splitChild? row19941Orientation.signs box19941_10_gram144_left 0 0 1 11 (42338082536305) false = box19941_10_gram145_left := by decide +kernel

private def box19941_10_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram144_left 0 0 1 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram145_right : Option (Grid 12) := box19941_10_gram145_rightRows.map Grid.ofRows
private theorem box19941_10_gram145_right_eq : splitChild? row19941Orientation.signs box19941_10_gram144_left 0 0 1 11 (42338082536305) true = box19941_10_gram145_right := by decide +kernel

private def box19941_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram145_left.bind (run row19941Orientation.signs 5 0x52315321213032b5b231))).map Grid.toRows)
private def box19941_10_gram146_run0 : Option (Grid 12) := box19941_10_gram146_run0Rows.map Grid.ofRows
private theorem box19941_10_gram146_run0_eq : (box19941_10_gram145_left.bind (run row19941Orientation.signs 5 0x52315321213032b5b231)) = box19941_10_gram146_run0 := by decide +kernel

private theorem box19941_10_gram146_run : box19941_10_gram145_left.bind (run row19941Orientation.signs 5 0x52315321213032b5b231) = box19941_10_gram146_run0 :=
  box19941_10_gram146_run0_eq

def box19941_10_gram146 : Tree 12 := .close 5 0x52315321213032b5b231
private theorem box19941_10_gram146_checked : box19941_10_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram146_run (by decide +kernel)

private def box19941_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram145_right.bind (run row19941Orientation.signs 12 0xb051b0315031b02121303210215353b1b34143b554b1b231))).map Grid.toRows)
private def box19941_10_gram147_run0 : Option (Grid 12) := box19941_10_gram147_run0Rows.map Grid.ofRows
private theorem box19941_10_gram147_run0_eq : (box19941_10_gram145_right.bind (run row19941Orientation.signs 12 0xb051b0315031b02121303210215353b1b34143b554b1b231)) = box19941_10_gram147_run0 := by decide +kernel

private theorem box19941_10_gram147_run : box19941_10_gram145_right.bind (run row19941Orientation.signs 12 0xb051b0315031b02121303210215353b1b34143b554b1b231) = box19941_10_gram147_run0 :=
  box19941_10_gram147_run0_eq

def box19941_10_gram147 : Tree 12 := .close 12 0xb051b0315031b02121303210215353b1b34143b554b1b231
private theorem box19941_10_gram147_checked : box19941_10_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram147_run (by decide +kernel)

def box19941_10_gram145 : Tree 12 := .split 0 0x0 1 11 (42338082536305) box19941_10_gram146 box19941_10_gram147
private theorem box19941_10_gram145_checked : box19941_10_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram145_run box19941_10_gram145_left_eq box19941_10_gram145_right_eq box19941_10_gram146_checked box19941_10_gram147_checked

private theorem box19941_10_gram148_run : box19941_10_gram144_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram144_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram144_right

private def box19941_10_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram144_right 0 0 1 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram148_left : Option (Grid 12) := box19941_10_gram148_leftRows.map Grid.ofRows
private theorem box19941_10_gram148_left_eq : splitChild? row19941Orientation.signs box19941_10_gram144_right 0 0 1 11 (42338082536305) false = box19941_10_gram148_left := by decide +kernel

private def box19941_10_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram144_right 0 0 1 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram148_right : Option (Grid 12) := box19941_10_gram148_rightRows.map Grid.ofRows
private theorem box19941_10_gram148_right_eq : splitChild? row19941Orientation.signs box19941_10_gram144_right 0 0 1 11 (42338082536305) true = box19941_10_gram148_right := by decide +kernel

private def box19941_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram148_left.bind (run row19941Orientation.signs 5 0x52315321213032b5b231))).map Grid.toRows)
private def box19941_10_gram149_run0 : Option (Grid 12) := box19941_10_gram149_run0Rows.map Grid.ofRows
private theorem box19941_10_gram149_run0_eq : (box19941_10_gram148_left.bind (run row19941Orientation.signs 5 0x52315321213032b5b231)) = box19941_10_gram149_run0 := by decide +kernel

private theorem box19941_10_gram149_run : box19941_10_gram148_left.bind (run row19941Orientation.signs 5 0x52315321213032b5b231) = box19941_10_gram149_run0 :=
  box19941_10_gram149_run0_eq

def box19941_10_gram149 : Tree 12 := .close 5 0x52315321213032b5b231
private theorem box19941_10_gram149_checked : box19941_10_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram148_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram149_run (by decide +kernel)

private def box19941_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram148_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_10_gram150_run0 : Option (Grid 12) := box19941_10_gram150_run0Rows.map Grid.ofRows
private theorem box19941_10_gram150_run0_eq : (box19941_10_gram148_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_10_gram150_run0 := by decide +kernel

private theorem box19941_10_gram150_run : box19941_10_gram148_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_10_gram150_run0 :=
  box19941_10_gram150_run0_eq

private def box19941_10_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram150_run0 0 0 3 11 (-89047139133546) false).map Grid.toRows)
private def box19941_10_gram150_left : Option (Grid 12) := box19941_10_gram150_leftRows.map Grid.ofRows
private theorem box19941_10_gram150_left_eq : splitChild? row19941Orientation.signs box19941_10_gram150_run0 0 0 3 11 (-89047139133546) false = box19941_10_gram150_left := by decide +kernel

private def box19941_10_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram150_run0 0 0 3 11 (-89047139133546) true).map Grid.toRows)
private def box19941_10_gram150_right : Option (Grid 12) := box19941_10_gram150_rightRows.map Grid.ofRows
private theorem box19941_10_gram150_right_eq : splitChild? row19941Orientation.signs box19941_10_gram150_run0 0 0 3 11 (-89047139133546) true = box19941_10_gram150_right := by decide +kernel

private def box19941_10_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram150_left.bind (run row19941Orientation.signs 6 0x52b3b253b2313210215353b1))).map Grid.toRows)
private def box19941_10_gram151_run0 : Option (Grid 12) := box19941_10_gram151_run0Rows.map Grid.ofRows
private theorem box19941_10_gram151_run0_eq : (box19941_10_gram150_left.bind (run row19941Orientation.signs 6 0x52b3b253b2313210215353b1)) = box19941_10_gram151_run0 := by decide +kernel

private theorem box19941_10_gram151_run : box19941_10_gram150_left.bind (run row19941Orientation.signs 6 0x52b3b253b2313210215353b1) = box19941_10_gram151_run0 :=
  box19941_10_gram151_run0_eq

def box19941_10_gram151 : Tree 12 := .close 6 0x52b3b253b2313210215353b1
private theorem box19941_10_gram151_checked : box19941_10_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram150_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram151_run (by decide +kernel)

private def box19941_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram150_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram152_run0 : Option (Grid 12) := box19941_10_gram152_run0Rows.map Grid.ofRows
private theorem box19941_10_gram152_run0_eq : (box19941_10_gram150_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram152_run0 := by decide +kernel

private theorem box19941_10_gram152_run : box19941_10_gram150_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram152_run0 :=
  box19941_10_gram152_run0_eq

def box19941_10_gram152 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram152_checked : box19941_10_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram150_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram152_run (by decide +kernel)

def box19941_10_gram150 : Tree 12 := .split 1 0xb051 3 11 (-89047139133546) box19941_10_gram151 box19941_10_gram152
private theorem box19941_10_gram150_checked : box19941_10_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram148_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram150_run box19941_10_gram150_left_eq box19941_10_gram150_right_eq box19941_10_gram151_checked box19941_10_gram152_checked

def box19941_10_gram148 : Tree 12 := .split 0 0x0 1 11 (42338082536305) box19941_10_gram149 box19941_10_gram150
private theorem box19941_10_gram148_checked : box19941_10_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram144_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram148_run box19941_10_gram148_left_eq box19941_10_gram148_right_eq box19941_10_gram149_checked box19941_10_gram150_checked

def box19941_10_gram144 : Tree 12 := .split 0 0x0 4 11 (65692610834925) box19941_10_gram145 box19941_10_gram148
private theorem box19941_10_gram144_checked : box19941_10_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram143_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram144_run box19941_10_gram144_left_eq box19941_10_gram144_right_eq box19941_10_gram145_checked box19941_10_gram148_checked

private theorem box19941_10_gram153_run : box19941_10_gram143_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram143_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram143_right

private def box19941_10_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram143_right 0 0 4 11 (65692610834925) false).map Grid.toRows)
private def box19941_10_gram153_left : Option (Grid 12) := box19941_10_gram153_leftRows.map Grid.ofRows
private theorem box19941_10_gram153_left_eq : splitChild? row19941Orientation.signs box19941_10_gram143_right 0 0 4 11 (65692610834925) false = box19941_10_gram153_left := by decide +kernel

private def box19941_10_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram143_right 0 0 4 11 (65692610834925) true).map Grid.toRows)
private def box19941_10_gram153_right : Option (Grid 12) := box19941_10_gram153_rightRows.map Grid.ofRows
private theorem box19941_10_gram153_right_eq : splitChild? row19941Orientation.signs box19941_10_gram143_right 0 0 4 11 (65692610834925) true = box19941_10_gram153_right := by decide +kernel

private theorem box19941_10_gram154_run : box19941_10_gram153_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram153_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram153_left

private def box19941_10_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram153_left 0 0 1 11 (89047139133544) false).map Grid.toRows)
private def box19941_10_gram154_left : Option (Grid 12) := box19941_10_gram154_leftRows.map Grid.ofRows
private theorem box19941_10_gram154_left_eq : splitChild? row19941Orientation.signs box19941_10_gram153_left 0 0 1 11 (89047139133544) false = box19941_10_gram154_left := by decide +kernel

private def box19941_10_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram153_left 0 0 1 11 (89047139133544) true).map Grid.toRows)
private def box19941_10_gram154_right : Option (Grid 12) := box19941_10_gram154_rightRows.map Grid.ofRows
private theorem box19941_10_gram154_right_eq : splitChild? row19941Orientation.signs box19941_10_gram153_left 0 0 1 11 (89047139133544) true = box19941_10_gram154_right := by decide +kernel

private def box19941_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram154_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_10_gram155_run0 : Option (Grid 12) := box19941_10_gram155_run0Rows.map Grid.ofRows
private theorem box19941_10_gram155_run0_eq : (box19941_10_gram154_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_10_gram155_run0 := by decide +kernel

private theorem box19941_10_gram155_run : box19941_10_gram154_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_10_gram155_run0 :=
  box19941_10_gram155_run0_eq

private def box19941_10_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram155_run0 0 0 4 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram155_left : Option (Grid 12) := box19941_10_gram155_leftRows.map Grid.ofRows
private theorem box19941_10_gram155_left_eq : splitChild? row19941Orientation.signs box19941_10_gram155_run0 0 0 4 11 (42338082536305) false = box19941_10_gram155_left := by decide +kernel

private def box19941_10_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram155_run0 0 0 4 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram155_right : Option (Grid 12) := box19941_10_gram155_rightRows.map Grid.ofRows
private theorem box19941_10_gram155_right_eq : splitChild? row19941Orientation.signs box19941_10_gram155_run0 0 0 4 11 (42338082536305) true = box19941_10_gram155_right := by decide +kernel

private def box19941_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram155_left.bind (run row19941Orientation.signs 18 0xb07370b4b073743070b4b754b0414031743043ba70b47541b3414031743043ba43b554b1))).map Grid.toRows)
private def box19941_10_gram156_run0 : Option (Grid 12) := box19941_10_gram156_run0Rows.map Grid.ofRows
private theorem box19941_10_gram156_run0_eq : (box19941_10_gram155_left.bind (run row19941Orientation.signs 18 0xb07370b4b073743070b4b754b0414031743043ba70b47541b3414031743043ba43b554b1)) = box19941_10_gram156_run0 := by decide +kernel

private theorem box19941_10_gram156_run : box19941_10_gram155_left.bind (run row19941Orientation.signs 18 0xb07370b4b073743070b4b754b0414031743043ba70b47541b3414031743043ba43b554b1) = box19941_10_gram156_run0 :=
  box19941_10_gram156_run0_eq

private def box19941_10_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram156_run0 0 0 3 11 (-98151423604598) false).map Grid.toRows)
private def box19941_10_gram156_left : Option (Grid 12) := box19941_10_gram156_leftRows.map Grid.ofRows
private theorem box19941_10_gram156_left_eq : splitChild? row19941Orientation.signs box19941_10_gram156_run0 0 0 3 11 (-98151423604598) false = box19941_10_gram156_left := by decide +kernel

private def box19941_10_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram156_run0 0 0 3 11 (-98151423604598) true).map Grid.toRows)
private def box19941_10_gram156_right : Option (Grid 12) := box19941_10_gram156_rightRows.map Grid.ofRows
private theorem box19941_10_gram156_right_eq : splitChild? row19941Orientation.signs box19941_10_gram156_run0 0 0 3 11 (-98151423604598) true = box19941_10_gram156_right := by decide +kernel

private theorem box19941_10_gram157_run : box19941_10_gram156_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram156_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram156_left

private def box19941_10_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram156_left 0 0 1 11 (77369874984234) false).map Grid.toRows)
private def box19941_10_gram157_left : Option (Grid 12) := box19941_10_gram157_leftRows.map Grid.ofRows
private theorem box19941_10_gram157_left_eq : splitChild? row19941Orientation.signs box19941_10_gram156_left 0 0 1 11 (77369874984234) false = box19941_10_gram157_left := by decide +kernel

private def box19941_10_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram156_left 0 0 1 11 (77369874984234) true).map Grid.toRows)
private def box19941_10_gram157_right : Option (Grid 12) := box19941_10_gram157_rightRows.map Grid.ofRows
private theorem box19941_10_gram157_right_eq : splitChild? row19941Orientation.signs box19941_10_gram156_left 0 0 1 11 (77369874984234) true = box19941_10_gram157_right := by decide +kernel

private def box19941_10_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram157_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram158_run0 : Option (Grid 12) := box19941_10_gram158_run0Rows.map Grid.ofRows
private theorem box19941_10_gram158_run0_eq : (box19941_10_gram157_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram158_run0 := by decide +kernel

private theorem box19941_10_gram158_run : box19941_10_gram157_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram158_run0 :=
  box19941_10_gram158_run0_eq

def box19941_10_gram158 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram158_checked : box19941_10_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram157_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram158_run (by decide +kernel)

private def box19941_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram157_right.bind (run row19941Orientation.signs 18 0x30b1b031b0212130321021b5b073b25353626532321021b570b4b754b25354b1b251b051))).map Grid.toRows)
private def box19941_10_gram159_run0 : Option (Grid 12) := box19941_10_gram159_run0Rows.map Grid.ofRows
private theorem box19941_10_gram159_run0_eq : (box19941_10_gram157_right.bind (run row19941Orientation.signs 18 0x30b1b031b0212130321021b5b073b25353626532321021b570b4b754b25354b1b251b051)) = box19941_10_gram159_run0 := by decide +kernel

private theorem box19941_10_gram159_run : box19941_10_gram157_right.bind (run row19941Orientation.signs 18 0x30b1b031b0212130321021b5b073b25353626532321021b570b4b754b25354b1b251b051) = box19941_10_gram159_run0 :=
  box19941_10_gram159_run0_eq

def box19941_10_gram159 : Tree 12 := .close 18 0x30b1b031b0212130321021b5b073b25353626532321021b570b4b754b25354b1b251b051
private theorem box19941_10_gram159_checked : box19941_10_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram157_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram159_run (by decide +kernel)

def box19941_10_gram157 : Tree 12 := .split 0 0x0 1 11 (77369874984234) box19941_10_gram158 box19941_10_gram159
private theorem box19941_10_gram157_checked : box19941_10_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram156_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram157_run box19941_10_gram157_left_eq box19941_10_gram157_right_eq box19941_10_gram158_checked box19941_10_gram159_checked

private def box19941_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram156_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram160_run0 : Option (Grid 12) := box19941_10_gram160_run0Rows.map Grid.ofRows
private theorem box19941_10_gram160_run0_eq : (box19941_10_gram156_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram160_run0 := by decide +kernel

private theorem box19941_10_gram160_run : box19941_10_gram156_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram160_run0 :=
  box19941_10_gram160_run0_eq

def box19941_10_gram160 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram160_checked : box19941_10_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram156_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram160_run (by decide +kernel)

def box19941_10_gram156 : Tree 12 := .split 18 0xb07370b4b073743070b4b754b0414031743043ba70b47541b3414031743043ba43b554b1 3 11 (-98151423604598) box19941_10_gram157 box19941_10_gram160
private theorem box19941_10_gram156_checked : box19941_10_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram155_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram156_run box19941_10_gram156_left_eq box19941_10_gram156_right_eq box19941_10_gram157_checked box19941_10_gram160_checked

private def box19941_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram155_right.bind (run row19941Orientation.signs 13 0x75bab75475bab75475bab731b341a341743043b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_10_gram161_run0 : Option (Grid 12) := box19941_10_gram161_run0Rows.map Grid.ofRows
private theorem box19941_10_gram161_run0_eq : (box19941_10_gram155_right.bind (run row19941Orientation.signs 13 0x75bab75475bab75475bab731b341a341743043b5a5b4a1b454b1)) = box19941_10_gram161_run0 := by decide +kernel

private theorem box19941_10_gram161_run : box19941_10_gram155_right.bind (run row19941Orientation.signs 13 0x75bab75475bab75475bab731b341a341743043b5a5b4a1b454b1) = box19941_10_gram161_run0 :=
  box19941_10_gram161_run0_eq

private def box19941_10_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram161_run0 0 0 3 11 (-98498315233020) false).map Grid.toRows)
private def box19941_10_gram161_left : Option (Grid 12) := box19941_10_gram161_leftRows.map Grid.ofRows
private theorem box19941_10_gram161_left_eq : splitChild? row19941Orientation.signs box19941_10_gram161_run0 0 0 3 11 (-98498315233020) false = box19941_10_gram161_left := by decide +kernel

private def box19941_10_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram161_run0 0 0 3 11 (-98498315233020) true).map Grid.toRows)
private def box19941_10_gram161_right : Option (Grid 12) := box19941_10_gram161_rightRows.map Grid.ofRows
private theorem box19941_10_gram161_right_eq : splitChild? row19941Orientation.signs box19941_10_gram161_run0 0 0 3 11 (-98498315233020) true = box19941_10_gram161_right := by decide +kernel

private def box19941_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram161_left.bind (run row19941Orientation.signs 32 0xb640b6306320b6a760b4a65360526532b67164b061b0b7306320b6a7a6536052653250b140b1b671b031b730632070b3b073605250b165717051b730612075ba70b4b754b073605250b140b1705175ba74a5b754b0737051743075baa3b5a5b37051b731))).map Grid.toRows)
private def box19941_10_gram162_run0 : Option (Grid 12) := box19941_10_gram162_run0Rows.map Grid.ofRows
private theorem box19941_10_gram162_run0_eq : (box19941_10_gram161_left.bind (run row19941Orientation.signs 32 0xb640b6306320b6a760b4a65360526532b67164b061b0b7306320b6a7a6536052653250b140b1b671b031b730632070b3b073605250b165717051b730612075ba70b4b754b073605250b140b1705175ba74a5b754b0737051743075baa3b5a5b37051b731)) = box19941_10_gram162_run0 := by decide +kernel

private def box19941_10_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram162_run0.bind (run row19941Orientation.signs 18 0xb640b6306320b6a760b4a65360526532b67164b061b0b7306320b6a7a6536052653250b1))).map Grid.toRows)
private def box19941_10_gram162_run32 : Option (Grid 12) := box19941_10_gram162_run32Rows.map Grid.ofRows
private theorem box19941_10_gram162_run32_eq : (box19941_10_gram162_run0.bind (run row19941Orientation.signs 18 0xb640b6306320b6a760b4a65360526532b67164b061b0b7306320b6a7a6536052653250b1)) = box19941_10_gram162_run32 := by decide +kernel

private theorem box19941_10_gram162_run : box19941_10_gram161_left.bind (run row19941Orientation.signs 50 0xb640b6306320b6a760b4a65360526532b67164b061b0b7306320b6a7a6536052653250b140b1b671b031b730632070b3b073605250b165717051b730612075ba70b4b754b073605250b140b1705175ba74a5b754b0737051743075baa3b5a5b37051b731) = box19941_10_gram162_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0xb640b6306320b6a760b4a65360526532b67164b061b0b7306320b6a7a6536052653250b140b1b671b031b730632070b3b073605250b165717051b730612075ba70b4b754b073605250b140b1705175ba74a5b754b0737051743075baa3b5a5b37051b731 box19941_10_gram162_run0_eq (box19941_10_gram162_run32_eq)

def box19941_10_gram162 : Tree 12 := .close 50 0xb640b6306320b6a760b4a65360526532b67164b061b0b7306320b6a7a6536052653250b140b1b671b031b730632070b3b073605250b165717051b730612075ba70b4b754b073605250b140b1705175ba74a5b754b0737051743075baa3b5a5b37051b731
private theorem box19941_10_gram162_checked : box19941_10_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram161_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram162_run (by decide +kernel)

private def box19941_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram161_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_10_gram163_run0 : Option (Grid 12) := box19941_10_gram163_run0Rows.map Grid.ofRows
private theorem box19941_10_gram163_run0_eq : (box19941_10_gram161_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_10_gram163_run0 := by decide +kernel

private theorem box19941_10_gram163_run : box19941_10_gram161_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_10_gram163_run0 :=
  box19941_10_gram163_run0_eq

def box19941_10_gram163 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_10_gram163_checked : box19941_10_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram161_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram163_run (by decide +kernel)

def box19941_10_gram161 : Tree 12 := .split 13 0x75bab75475bab75475bab731b341a341743043b5a5b4a1b454b1 3 11 (-98498315233020) box19941_10_gram162 box19941_10_gram163
private theorem box19941_10_gram161_checked : box19941_10_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram155_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram161_run box19941_10_gram161_left_eq box19941_10_gram161_right_eq box19941_10_gram162_checked box19941_10_gram163_checked

def box19941_10_gram155 : Tree 12 := .split 1 0xb051 4 11 (42338082536305) box19941_10_gram156 box19941_10_gram161
private theorem box19941_10_gram155_checked : box19941_10_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram154_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram155_run box19941_10_gram155_left_eq box19941_10_gram155_right_eq box19941_10_gram156_checked box19941_10_gram161_checked

private def box19941_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram154_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_10_gram164_run0 : Option (Grid 12) := box19941_10_gram164_run0Rows.map Grid.ofRows
private theorem box19941_10_gram164_run0_eq : (box19941_10_gram154_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051)) = box19941_10_gram164_run0 := by decide +kernel

private theorem box19941_10_gram164_run : box19941_10_gram154_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051) = box19941_10_gram164_run0 :=
  box19941_10_gram164_run0_eq

private def box19941_10_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram164_run0 0 0 3 11 (-89047139133546) false).map Grid.toRows)
private def box19941_10_gram164_left : Option (Grid 12) := box19941_10_gram164_leftRows.map Grid.ofRows
private theorem box19941_10_gram164_left_eq : splitChild? row19941Orientation.signs box19941_10_gram164_run0 0 0 3 11 (-89047139133546) false = box19941_10_gram164_left := by decide +kernel

private def box19941_10_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram164_run0 0 0 3 11 (-89047139133546) true).map Grid.toRows)
private def box19941_10_gram164_right : Option (Grid 12) := box19941_10_gram164_rightRows.map Grid.ofRows
private theorem box19941_10_gram164_right_eq : splitChild? row19941Orientation.signs box19941_10_gram164_run0 0 0 3 11 (-89047139133546) true = box19941_10_gram164_right := by decide +kernel

private def box19941_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram164_left.bind (run row19941Orientation.signs 2 0xb253b731))).map Grid.toRows)
private def box19941_10_gram165_run0 : Option (Grid 12) := box19941_10_gram165_run0Rows.map Grid.ofRows
private theorem box19941_10_gram165_run0_eq : (box19941_10_gram164_left.bind (run row19941Orientation.signs 2 0xb253b731)) = box19941_10_gram165_run0 := by decide +kernel

private theorem box19941_10_gram165_run : box19941_10_gram164_left.bind (run row19941Orientation.signs 2 0xb253b731) = box19941_10_gram165_run0 :=
  box19941_10_gram165_run0_eq

private def box19941_10_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram165_run0 0 0 4 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram165_left : Option (Grid 12) := box19941_10_gram165_leftRows.map Grid.ofRows
private theorem box19941_10_gram165_left_eq : splitChild? row19941Orientation.signs box19941_10_gram165_run0 0 0 4 11 (42338082536305) false = box19941_10_gram165_left := by decide +kernel

private def box19941_10_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram165_run0 0 0 4 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram165_right : Option (Grid 12) := box19941_10_gram165_rightRows.map Grid.ofRows
private theorem box19941_10_gram165_right_eq : splitChild? row19941Orientation.signs box19941_10_gram165_run0 0 0 4 11 (42338082536305) true = box19941_10_gram165_right := by decide +kernel

private def box19941_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram165_left.bind (run row19941Orientation.signs 32 0xa36263b0b6a7a675637560b4b6a3a2636052a632653264b0b6a7637550b4b754b0737453a2536532b6717051632075baa5b3a65360526532a341632050b4b754745360524351b0415041403175ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_10_gram166_run0 : Option (Grid 12) := box19941_10_gram166_run0Rows.map Grid.ofRows
private theorem box19941_10_gram166_run0_eq : (box19941_10_gram165_left.bind (run row19941Orientation.signs 32 0xa36263b0b6a7a675637560b4b6a3a2636052a632653264b0b6a7637550b4b754b0737453a2536532b6717051632075baa5b3a65360526532a341632050b4b754745360524351b0415041403175ba43baa5b4a1b454b1)) = box19941_10_gram166_run0 := by decide +kernel

private def box19941_10_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram166_run0.bind (run row19941Orientation.signs 11 0xa36263b0b6a7a675637560b4b6a3a2636052a6326532))).map Grid.toRows)
private def box19941_10_gram166_run32 : Option (Grid 12) := box19941_10_gram166_run32Rows.map Grid.ofRows
private theorem box19941_10_gram166_run32_eq : (box19941_10_gram166_run0.bind (run row19941Orientation.signs 11 0xa36263b0b6a7a675637560b4b6a3a2636052a6326532)) = box19941_10_gram166_run32 := by decide +kernel

private theorem box19941_10_gram166_run : box19941_10_gram165_left.bind (run row19941Orientation.signs 43 0xa36263b0b6a7a675637560b4b6a3a2636052a632653264b0b6a7637550b4b754b0737453a2536532b6717051632075baa5b3a65360526532a341632050b4b754745360524351b0415041403175ba43baa5b4a1b454b1) = box19941_10_gram166_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0xa36263b0b6a7a675637560b4b6a3a2636052a632653264b0b6a7637550b4b754b0737453a2536532b6717051632075baa5b3a65360526532a341632050b4b754745360524351b0415041403175ba43baa5b4a1b454b1 box19941_10_gram166_run0_eq (box19941_10_gram166_run32_eq)

def box19941_10_gram166 : Tree 12 := .close 43 0xa36263b0b6a7a675637560b4b6a3a2636052a632653264b0b6a7637550b4b754b0737453a2536532b6717051632075baa5b3a65360526532a341632050b4b754745360524351b0415041403175ba43baa5b4a1b454b1
private theorem box19941_10_gram166_checked : box19941_10_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram166_run (by decide +kernel)

private def box19941_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram165_right.bind (run row19941Orientation.signs 32 0x74ba75b4b0736532b730632074ba70b4b073605250b1b73074ba70b4b073b73074ba70b4b754b07374ba70b4b754b07375ba74ba70b4b754a5b3a051a34175ba74baa5b4a1b454b1))).map Grid.toRows)
private def box19941_10_gram167_run0 : Option (Grid 12) := box19941_10_gram167_run0Rows.map Grid.ofRows
private theorem box19941_10_gram167_run0_eq : (box19941_10_gram165_right.bind (run row19941Orientation.signs 32 0x74ba75b4b0736532b730632074ba70b4b073605250b1b73074ba70b4b073b73074ba70b4b754b07374ba70b4b754b07375ba74ba70b4b754a5b3a051a34175ba74baa5b4a1b454b1)) = box19941_10_gram167_run0 := by decide +kernel

private def box19941_10_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram167_run0.bind (run row19941Orientation.signs 4 0x74ba75b4b0736532))).map Grid.toRows)
private def box19941_10_gram167_run32 : Option (Grid 12) := box19941_10_gram167_run32Rows.map Grid.ofRows
private theorem box19941_10_gram167_run32_eq : (box19941_10_gram167_run0.bind (run row19941Orientation.signs 4 0x74ba75b4b0736532)) = box19941_10_gram167_run32 := by decide +kernel

private theorem box19941_10_gram167_run : box19941_10_gram165_right.bind (run row19941Orientation.signs 36 0x74ba75b4b0736532b730632074ba70b4b073605250b1b73074ba70b4b073b73074ba70b4b754b07374ba70b4b754b07375ba74ba70b4b754a5b3a051a34175ba74baa5b4a1b454b1) = box19941_10_gram167_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x74ba75b4b0736532b730632074ba70b4b073605250b1b73074ba70b4b073b73074ba70b4b754b07374ba70b4b754b07375ba74ba70b4b754a5b3a051a34175ba74baa5b4a1b454b1 box19941_10_gram167_run0_eq (box19941_10_gram167_run32_eq)

private def box19941_10_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram167_run32 0 0 1 11 (100724403282854) false).map Grid.toRows)
private def box19941_10_gram167_left : Option (Grid 12) := box19941_10_gram167_leftRows.map Grid.ofRows
private theorem box19941_10_gram167_left_eq : splitChild? row19941Orientation.signs box19941_10_gram167_run32 0 0 1 11 (100724403282854) false = box19941_10_gram167_left := by decide +kernel

private def box19941_10_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram167_run32 0 0 1 11 (100724403282854) true).map Grid.toRows)
private def box19941_10_gram167_right : Option (Grid 12) := box19941_10_gram167_rightRows.map Grid.ofRows
private theorem box19941_10_gram167_right_eq : splitChild? row19941Orientation.signs box19941_10_gram167_run32 0 0 1 11 (100724403282854) true = box19941_10_gram167_right := by decide +kernel

private def box19941_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram167_left.bind (run row19941Orientation.signs 31 0xb0a3a073a36263b0b630a2b3b2535362b632b251a34163203210b6a7a27621b5a653b25365324351b73021306320321021b5a0b370b3605254b150b1b051))).map Grid.toRows)
private def box19941_10_gram168_run0 : Option (Grid 12) := box19941_10_gram168_run0Rows.map Grid.ofRows
private theorem box19941_10_gram168_run0_eq : (box19941_10_gram167_left.bind (run row19941Orientation.signs 31 0xb0a3a073a36263b0b630a2b3b2535362b632b251a34163203210b6a7a27621b5a653b25365324351b73021306320321021b5a0b370b3605254b150b1b051)) = box19941_10_gram168_run0 := by decide +kernel

private theorem box19941_10_gram168_run : box19941_10_gram167_left.bind (run row19941Orientation.signs 31 0xb0a3a073a36263b0b630a2b3b2535362b632b251a34163203210b6a7a27621b5a653b25365324351b73021306320321021b5a0b370b3605254b150b1b051) = box19941_10_gram168_run0 :=
  box19941_10_gram168_run0_eq

def box19941_10_gram168 : Tree 12 := .close 31 0xb0a3a073a36263b0b630a2b3b2535362b632b251a34163203210b6a7a27621b5a653b25365324351b73021306320321021b5a0b370b3605254b150b1b051
private theorem box19941_10_gram168_checked : box19941_10_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram167_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram168_run (by decide +kernel)

private def box19941_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram167_right.bind (run row19941Orientation.signs 32 0xb6a3b653a362653263b0b6a7a276a6756375b75460b372536532b6a7637575b4a653a2536532a34174ba637575b465324351b730632074baa1b4b75470b3605254b150b1b051))).map Grid.toRows)
private def box19941_10_gram169_run0 : Option (Grid 12) := box19941_10_gram169_run0Rows.map Grid.ofRows
private theorem box19941_10_gram169_run0_eq : (box19941_10_gram167_right.bind (run row19941Orientation.signs 32 0xb6a3b653a362653263b0b6a7a276a6756375b75460b372536532b6a7637575b4a653a2536532a34174ba637575b465324351b730632074baa1b4b75470b3605254b150b1b051)) = box19941_10_gram169_run0 := by decide +kernel

private def box19941_10_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram169_run0.bind (run row19941Orientation.signs 3 0xb6a3b653a362))).map Grid.toRows)
private def box19941_10_gram169_run32 : Option (Grid 12) := box19941_10_gram169_run32Rows.map Grid.ofRows
private theorem box19941_10_gram169_run32_eq : (box19941_10_gram169_run0.bind (run row19941Orientation.signs 3 0xb6a3b653a362)) = box19941_10_gram169_run32 := by decide +kernel

private theorem box19941_10_gram169_run : box19941_10_gram167_right.bind (run row19941Orientation.signs 35 0xb6a3b653a362653263b0b6a7a276a6756375b75460b372536532b6a7637575b4a653a2536532a34174ba637575b465324351b730632074baa1b4b75470b3605254b150b1b051) = box19941_10_gram169_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xb6a3b653a362653263b0b6a7a276a6756375b75460b372536532b6a7637575b4a653a2536532a34174ba637575b465324351b730632074baa1b4b75470b3605254b150b1b051 box19941_10_gram169_run0_eq (box19941_10_gram169_run32_eq)

def box19941_10_gram169 : Tree 12 := .close 35 0xb6a3b653a362653263b0b6a7a276a6756375b75460b372536532b6a7637575b4a653a2536532a34174ba637575b465324351b730632074baa1b4b75470b3605254b150b1b051
private theorem box19941_10_gram169_checked : box19941_10_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram167_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram169_run (by decide +kernel)

def box19941_10_gram167 : Tree 12 := .split 36 0x74ba75b4b0736532b730632074ba70b4b073605250b1b73074ba70b4b073b73074ba70b4b754b07374ba70b4b754b07375ba74ba70b4b754a5b3a051a34175ba74baa5b4a1b454b1 1 11 (100724403282854) box19941_10_gram168 box19941_10_gram169
private theorem box19941_10_gram167_checked : box19941_10_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram165_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram167_run box19941_10_gram167_left_eq box19941_10_gram167_right_eq box19941_10_gram168_checked box19941_10_gram169_checked

def box19941_10_gram165 : Tree 12 := .split 2 0xb253b731 4 11 (42338082536305) box19941_10_gram166 box19941_10_gram167
private theorem box19941_10_gram165_checked : box19941_10_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram164_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram165_run box19941_10_gram165_left_eq box19941_10_gram165_right_eq box19941_10_gram166_checked box19941_10_gram167_checked

private def box19941_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram164_right.bind (run row19941Orientation.signs 17 0x32baa276a2b372b3a653b2535362a5326532a34172316320321043b521b5a2b3b253))).map Grid.toRows)
private def box19941_10_gram170_run0 : Option (Grid 12) := box19941_10_gram170_run0Rows.map Grid.ofRows
private theorem box19941_10_gram170_run0_eq : (box19941_10_gram164_right.bind (run row19941Orientation.signs 17 0x32baa276a2b372b3a653b2535362a5326532a34172316320321043b521b5a2b3b253)) = box19941_10_gram170_run0 := by decide +kernel

private theorem box19941_10_gram170_run : box19941_10_gram164_right.bind (run row19941Orientation.signs 17 0x32baa276a2b372b3a653b2535362a5326532a34172316320321043b521b5a2b3b253) = box19941_10_gram170_run0 :=
  box19941_10_gram170_run0_eq

def box19941_10_gram170 : Tree 12 := .close 17 0x32baa276a2b372b3a653b2535362a5326532a34172316320321043b521b5a2b3b253
private theorem box19941_10_gram170_checked : box19941_10_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram164_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram170_run (by decide +kernel)

def box19941_10_gram164 : Tree 12 := .split 8 0xa3414351a2b5a1b4b25354b1b251b051 3 11 (-89047139133546) box19941_10_gram165 box19941_10_gram170
private theorem box19941_10_gram164_checked : box19941_10_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram154_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram164_run box19941_10_gram164_left_eq box19941_10_gram164_right_eq box19941_10_gram165_checked box19941_10_gram170_checked

def box19941_10_gram154 : Tree 12 := .split 0 0x0 1 11 (89047139133544) box19941_10_gram155 box19941_10_gram164
private theorem box19941_10_gram154_checked : box19941_10_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram153_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram154_run box19941_10_gram154_left_eq box19941_10_gram154_right_eq box19941_10_gram155_checked box19941_10_gram164_checked

private theorem box19941_10_gram171_run : box19941_10_gram153_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram153_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram153_right

private def box19941_10_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram153_right 0 0 1 11 (89047139133544) false).map Grid.toRows)
private def box19941_10_gram171_left : Option (Grid 12) := box19941_10_gram171_leftRows.map Grid.ofRows
private theorem box19941_10_gram171_left_eq : splitChild? row19941Orientation.signs box19941_10_gram153_right 0 0 1 11 (89047139133544) false = box19941_10_gram171_left := by decide +kernel

private def box19941_10_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram153_right 0 0 1 11 (89047139133544) true).map Grid.toRows)
private def box19941_10_gram171_right : Option (Grid 12) := box19941_10_gram171_rightRows.map Grid.ofRows
private theorem box19941_10_gram171_right_eq : splitChild? row19941Orientation.signs box19941_10_gram153_right 0 0 1 11 (89047139133544) true = box19941_10_gram171_right := by decide +kernel

private def box19941_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram171_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_10_gram172_run0 : Option (Grid 12) := box19941_10_gram172_run0Rows.map Grid.ofRows
private theorem box19941_10_gram172_run0_eq : (box19941_10_gram171_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_10_gram172_run0 := by decide +kernel

private theorem box19941_10_gram172_run : box19941_10_gram171_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_10_gram172_run0 :=
  box19941_10_gram172_run0_eq

private def box19941_10_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram172_run0 0 0 3 11 (-89047139133546) false).map Grid.toRows)
private def box19941_10_gram172_left : Option (Grid 12) := box19941_10_gram172_leftRows.map Grid.ofRows
private theorem box19941_10_gram172_left_eq : splitChild? row19941Orientation.signs box19941_10_gram172_run0 0 0 3 11 (-89047139133546) false = box19941_10_gram172_left := by decide +kernel

private def box19941_10_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram172_run0 0 0 3 11 (-89047139133546) true).map Grid.toRows)
private def box19941_10_gram172_right : Option (Grid 12) := box19941_10_gram172_rightRows.map Grid.ofRows
private theorem box19941_10_gram172_right_eq : splitChild? row19941Orientation.signs box19941_10_gram172_run0 0 0 3 11 (-89047139133546) true = box19941_10_gram172_right := by decide +kernel

private def box19941_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram172_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_10_gram173_run0 : Option (Grid 12) := box19941_10_gram173_run0Rows.map Grid.ofRows
private theorem box19941_10_gram173_run0_eq : (box19941_10_gram172_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_10_gram173_run0 := by decide +kernel

private theorem box19941_10_gram173_run : box19941_10_gram172_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_10_gram173_run0 :=
  box19941_10_gram173_run0_eq

private def box19941_10_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram173_run0 0 0 4 11 (89047139133544) false).map Grid.toRows)
private def box19941_10_gram173_left : Option (Grid 12) := box19941_10_gram173_leftRows.map Grid.ofRows
private theorem box19941_10_gram173_left_eq : splitChild? row19941Orientation.signs box19941_10_gram173_run0 0 0 4 11 (89047139133544) false = box19941_10_gram173_left := by decide +kernel

private def box19941_10_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram173_run0 0 0 4 11 (89047139133544) true).map Grid.toRows)
private def box19941_10_gram173_right : Option (Grid 12) := box19941_10_gram173_rightRows.map Grid.ofRows
private theorem box19941_10_gram173_right_eq : splitChild? row19941Orientation.signs box19941_10_gram173_run0 0 0 4 11 (89047139133544) true = box19941_10_gram173_right := by decide +kernel

private def box19941_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram173_left.bind (run row19941Orientation.signs 22 0xb1a7a1b4b7a474b171bab1a7b7a4b74174ba71bab75475ba74bab75475ba74bab75475baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_10_gram174_run0 : Option (Grid 12) := box19941_10_gram174_run0Rows.map Grid.ofRows
private theorem box19941_10_gram174_run0_eq : (box19941_10_gram173_left.bind (run row19941Orientation.signs 22 0xb1a7a1b4b7a474b171bab1a7b7a4b74174ba71bab75475ba74bab75475ba74bab75475baa5b4a1b474b154b1)) = box19941_10_gram174_run0 := by decide +kernel

private theorem box19941_10_gram174_run : box19941_10_gram173_left.bind (run row19941Orientation.signs 22 0xb1a7a1b4b7a474b171bab1a7b7a4b74174ba71bab75475ba74bab75475ba74bab75475baa5b4a1b474b154b1) = box19941_10_gram174_run0 :=
  box19941_10_gram174_run0_eq

def box19941_10_gram174 : Tree 12 := .close 22 0xb1a7a1b4b7a474b171bab1a7b7a4b74174ba71bab75475ba74bab75475ba74bab75475baa5b4a1b474b154b1
private theorem box19941_10_gram174_checked : box19941_10_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram173_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram174_run (by decide +kernel)

private def box19941_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram173_right.bind (run row19941Orientation.signs 14 0xba71b74174ba71bab7a4b75474b175ba74baa5b4a1b4b7a474b154b1))).map Grid.toRows)
private def box19941_10_gram175_run0 : Option (Grid 12) := box19941_10_gram175_run0Rows.map Grid.ofRows
private theorem box19941_10_gram175_run0_eq : (box19941_10_gram173_right.bind (run row19941Orientation.signs 14 0xba71b74174ba71bab7a4b75474b175ba74baa5b4a1b4b7a474b154b1)) = box19941_10_gram175_run0 := by decide +kernel

private theorem box19941_10_gram175_run : box19941_10_gram173_right.bind (run row19941Orientation.signs 14 0xba71b74174ba71bab7a4b75474b175ba74baa5b4a1b4b7a474b154b1) = box19941_10_gram175_run0 :=
  box19941_10_gram175_run0_eq

def box19941_10_gram175 : Tree 12 := .close 14 0xba71b74174ba71bab7a4b75474b175ba74baa5b4a1b4b7a474b154b1
private theorem box19941_10_gram175_checked : box19941_10_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram173_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram175_run (by decide +kernel)

def box19941_10_gram173 : Tree 12 := .split 2 0x74bab731 4 11 (89047139133544) box19941_10_gram174 box19941_10_gram175
private theorem box19941_10_gram173_checked : box19941_10_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram172_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram173_run box19941_10_gram173_left_eq box19941_10_gram173_right_eq box19941_10_gram174_checked box19941_10_gram175_checked

private def box19941_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram172_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_10_gram176_run0 : Option (Grid 12) := box19941_10_gram176_run0Rows.map Grid.ofRows
private theorem box19941_10_gram176_run0_eq : (box19941_10_gram172_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_10_gram176_run0 := by decide +kernel

private theorem box19941_10_gram176_run : box19941_10_gram172_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_10_gram176_run0 :=
  box19941_10_gram176_run0_eq

def box19941_10_gram176 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_10_gram176_checked : box19941_10_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram172_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram176_run (by decide +kernel)

def box19941_10_gram172 : Tree 12 := .split 1 0xb051 3 11 (-89047139133546) box19941_10_gram173 box19941_10_gram176
private theorem box19941_10_gram172_checked : box19941_10_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram171_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram172_run box19941_10_gram172_left_eq box19941_10_gram172_right_eq box19941_10_gram173_checked box19941_10_gram176_checked

private def box19941_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram171_right.bind (run row19941Orientation.signs 6 0xa5b1a2b5a1b4b253b251b051))).map Grid.toRows)
private def box19941_10_gram177_run0 : Option (Grid 12) := box19941_10_gram177_run0Rows.map Grid.ofRows
private theorem box19941_10_gram177_run0_eq : (box19941_10_gram171_right.bind (run row19941Orientation.signs 6 0xa5b1a2b5a1b4b253b251b051)) = box19941_10_gram177_run0 := by decide +kernel

private theorem box19941_10_gram177_run : box19941_10_gram171_right.bind (run row19941Orientation.signs 6 0xa5b1a2b5a1b4b253b251b051) = box19941_10_gram177_run0 :=
  box19941_10_gram177_run0_eq

private def box19941_10_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram177_run0 0 0 3 11 (-89047139133546) false).map Grid.toRows)
private def box19941_10_gram177_left : Option (Grid 12) := box19941_10_gram177_leftRows.map Grid.ofRows
private theorem box19941_10_gram177_left_eq : splitChild? row19941Orientation.signs box19941_10_gram177_run0 0 0 3 11 (-89047139133546) false = box19941_10_gram177_left := by decide +kernel

private def box19941_10_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram177_run0 0 0 3 11 (-89047139133546) true).map Grid.toRows)
private def box19941_10_gram177_right : Option (Grid 12) := box19941_10_gram177_rightRows.map Grid.ofRows
private theorem box19941_10_gram177_right_eq : splitChild? row19941Orientation.signs box19941_10_gram177_run0 0 0 3 11 (-89047139133546) true = box19941_10_gram177_right := by decide +kernel

private def box19941_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram177_left.bind (run row19941Orientation.signs 32 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab671b74174bab6a7a653615361526052653250b1b741632074bab74174baa3b7b073605250b1b74174ba70b4b073b73074ba70b4b0737081b74174ba87b381b3b731))).map Grid.toRows)
private def box19941_10_gram178_run0 : Option (Grid 12) := box19941_10_gram178_run0Rows.map Grid.ofRows
private theorem box19941_10_gram178_run0_eq : (box19941_10_gram177_left.bind (run row19941Orientation.signs 32 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab671b74174bab6a7a653615361526052653250b1b741632074bab74174baa3b7b073605250b1b74174ba70b4b073b73074ba70b4b0737081b74174ba87b381b3b731)) = box19941_10_gram178_run0 := by decide +kernel

private def box19941_10_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram178_run0.bind (run row19941Orientation.signs 12 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab671))).map Grid.toRows)
private def box19941_10_gram178_run32 : Option (Grid 12) := box19941_10_gram178_run32Rows.map Grid.ofRows
private theorem box19941_10_gram178_run32_eq : (box19941_10_gram178_run0.bind (run row19941Orientation.signs 12 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab671)) = box19941_10_gram178_run32 := by decide +kernel

private theorem box19941_10_gram178_run : box19941_10_gram177_left.bind (run row19941Orientation.signs 44 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab671b74174bab6a7a653615361526052653250b1b741632074bab74174baa3b7b073605250b1b74174ba70b4b073b73074ba70b4b0737081b74174ba87b381b3b731) = box19941_10_gram178_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab671b74174bab6a7a653615361526052653250b1b741632074bab74174baa3b7b073605250b1b74174ba70b4b073b73074ba70b4b0737081b74174ba87b381b3b731 box19941_10_gram178_run0_eq (box19941_10_gram178_run32_eq)

private def box19941_10_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram178_run32 0 0 4 11 (89047139133544) false).map Grid.toRows)
private def box19941_10_gram178_left : Option (Grid 12) := box19941_10_gram178_leftRows.map Grid.ofRows
private theorem box19941_10_gram178_left_eq : splitChild? row19941Orientation.signs box19941_10_gram178_run32 0 0 4 11 (89047139133544) false = box19941_10_gram178_left := by decide +kernel

private def box19941_10_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram178_run32 0 0 4 11 (89047139133544) true).map Grid.toRows)
private def box19941_10_gram178_right : Option (Grid 12) := box19941_10_gram178_rightRows.map Grid.ofRows
private theorem box19941_10_gram178_right_eq : splitChild? row19941Orientation.signs box19941_10_gram178_run32 0 0 4 11 (89047139133544) true = box19941_10_gram178_right := by decide +kernel

private def box19941_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram178_left.bind (run row19941Orientation.signs 26 0xb1a5a16561b4a154a563a65363b26152b632653264b063b0a3b7b6a760b4b632b74174bab6a76375a5b475b4a67454b1b74164b0))).map Grid.toRows)
private def box19941_10_gram179_run0 : Option (Grid 12) := box19941_10_gram179_run0Rows.map Grid.ofRows
private theorem box19941_10_gram179_run0_eq : (box19941_10_gram178_left.bind (run row19941Orientation.signs 26 0xb1a5a16561b4a154a563a65363b26152b632653264b063b0a3b7b6a760b4b632b74174bab6a76375a5b475b4a67454b1b74164b0)) = box19941_10_gram179_run0 := by decide +kernel

private theorem box19941_10_gram179_run : box19941_10_gram178_left.bind (run row19941Orientation.signs 26 0xb1a5a16561b4a154a563a65363b26152b632653264b063b0a3b7b6a760b4b632b74174bab6a76375a5b475b4a67454b1b74164b0) = box19941_10_gram179_run0 :=
  box19941_10_gram179_run0_eq

def box19941_10_gram179 : Tree 12 := .close 26 0xb1a5a16561b4a154a563a65363b26152b632653264b063b0a3b7b6a760b4b632b74174bab6a76375a5b475b4a67454b1b74164b0
private theorem box19941_10_gram179_checked : box19941_10_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram178_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram179_run (by decide +kernel)

private def box19941_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram178_right.bind (run row19941Orientation.signs 14 0xb6a1b671a671b74174ba71ba61a7a1b471b461b4b674a674b74164b0))).map Grid.toRows)
private def box19941_10_gram180_run0 : Option (Grid 12) := box19941_10_gram180_run0Rows.map Grid.ofRows
private theorem box19941_10_gram180_run0_eq : (box19941_10_gram178_right.bind (run row19941Orientation.signs 14 0xb6a1b671a671b74174ba71ba61a7a1b471b461b4b674a674b74164b0)) = box19941_10_gram180_run0 := by decide +kernel

private theorem box19941_10_gram180_run : box19941_10_gram178_right.bind (run row19941Orientation.signs 14 0xb6a1b671a671b74174ba71ba61a7a1b471b461b4b674a674b74164b0) = box19941_10_gram180_run0 :=
  box19941_10_gram180_run0_eq

def box19941_10_gram180 : Tree 12 := .close 14 0xb6a1b671a671b74174ba71ba61a7a1b471b461b4b674a674b74164b0
private theorem box19941_10_gram180_checked : box19941_10_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram178_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram180_run (by decide +kernel)

def box19941_10_gram178 : Tree 12 := .split 44 0x74bab6a7a674b74164b074bab6a7a674b74164b074bab671b74174bab6a7a653615361526052653250b1b741632074bab74174baa3b7b073605250b1b74174ba70b4b073b73074ba70b4b0737081b74174ba87b381b3b731 4 11 (89047139133544) box19941_10_gram179 box19941_10_gram180
private theorem box19941_10_gram178_checked : box19941_10_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram177_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram178_run box19941_10_gram178_left_eq box19941_10_gram178_right_eq box19941_10_gram179_checked box19941_10_gram180_checked

private def box19941_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram177_right.bind (run row19941Orientation.signs 21 0xa375a365a5b353627532653272b1a3216320321021b5b253536260526532a2b150212130321021b5b253))).map Grid.toRows)
private def box19941_10_gram181_run0 : Option (Grid 12) := box19941_10_gram181_run0Rows.map Grid.ofRows
private theorem box19941_10_gram181_run0_eq : (box19941_10_gram177_right.bind (run row19941Orientation.signs 21 0xa375a365a5b353627532653272b1a3216320321021b5b253536260526532a2b150212130321021b5b253)) = box19941_10_gram181_run0 := by decide +kernel

private theorem box19941_10_gram181_run : box19941_10_gram177_right.bind (run row19941Orientation.signs 21 0xa375a365a5b353627532653272b1a3216320321021b5b253536260526532a2b150212130321021b5b253) = box19941_10_gram181_run0 :=
  box19941_10_gram181_run0_eq

def box19941_10_gram181 : Tree 12 := .close 21 0xa375a365a5b353627532653272b1a3216320321021b5b253536260526532a2b150212130321021b5b253
private theorem box19941_10_gram181_checked : box19941_10_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram177_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram181_run (by decide +kernel)

def box19941_10_gram177 : Tree 12 := .split 6 0xa5b1a2b5a1b4b253b251b051 3 11 (-89047139133546) box19941_10_gram178 box19941_10_gram181
private theorem box19941_10_gram177_checked : box19941_10_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram171_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram177_run box19941_10_gram177_left_eq box19941_10_gram177_right_eq box19941_10_gram178_checked box19941_10_gram181_checked

def box19941_10_gram171 : Tree 12 := .split 0 0x0 1 11 (89047139133544) box19941_10_gram172 box19941_10_gram177
private theorem box19941_10_gram171_checked : box19941_10_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram153_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram171_run box19941_10_gram171_left_eq box19941_10_gram171_right_eq box19941_10_gram172_checked box19941_10_gram177_checked

def box19941_10_gram153 : Tree 12 := .split 0 0x0 4 11 (65692610834925) box19941_10_gram154 box19941_10_gram171
private theorem box19941_10_gram153_checked : box19941_10_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram143_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram153_run box19941_10_gram153_left_eq box19941_10_gram153_right_eq box19941_10_gram154_checked box19941_10_gram171_checked

def box19941_10_gram143 : Tree 12 := .split 0 0x0 1 11 (65692610834925) box19941_10_gram144 box19941_10_gram153
private theorem box19941_10_gram143_checked : box19941_10_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram142_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram143_run box19941_10_gram143_left_eq box19941_10_gram143_right_eq box19941_10_gram144_checked box19941_10_gram153_checked

private def box19941_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram142_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_10_gram182_run0 : Option (Grid 12) := box19941_10_gram182_run0Rows.map Grid.ofRows
private theorem box19941_10_gram182_run0_eq : (box19941_10_gram142_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_10_gram182_run0 := by decide +kernel

private theorem box19941_10_gram182_run : box19941_10_gram142_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_10_gram182_run0 :=
  box19941_10_gram182_run0_eq

def box19941_10_gram182 : Tree 12 := .close 2 0xb253b231
private theorem box19941_10_gram182_checked : box19941_10_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram142_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram182_run (by decide +kernel)

def box19941_10_gram142 : Tree 12 := .split 0 0x0 3 11 (-65692610834926) box19941_10_gram143 box19941_10_gram182
private theorem box19941_10_gram142_checked : box19941_10_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram141_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram142_run box19941_10_gram142_left_eq box19941_10_gram142_right_eq box19941_10_gram143_checked box19941_10_gram182_checked

private theorem box19941_10_gram183_run : box19941_10_gram141_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram141_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram141_right

private def box19941_10_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram141_right 0 0 3 11 (-65692610834926) false).map Grid.toRows)
private def box19941_10_gram183_left : Option (Grid 12) := box19941_10_gram183_leftRows.map Grid.ofRows
private theorem box19941_10_gram183_left_eq : splitChild? row19941Orientation.signs box19941_10_gram141_right 0 0 3 11 (-65692610834926) false = box19941_10_gram183_left := by decide +kernel

private def box19941_10_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram141_right 0 0 3 11 (-65692610834926) true).map Grid.toRows)
private def box19941_10_gram183_right : Option (Grid 12) := box19941_10_gram183_rightRows.map Grid.ofRows
private theorem box19941_10_gram183_right_eq : splitChild? row19941Orientation.signs box19941_10_gram141_right 0 0 3 11 (-65692610834926) true = box19941_10_gram183_right := by decide +kernel

private theorem box19941_10_gram184_run : box19941_10_gram183_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram183_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram183_left

private def box19941_10_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram183_left 0 0 4 11 (159110724029403) false).map Grid.toRows)
private def box19941_10_gram184_left : Option (Grid 12) := box19941_10_gram184_leftRows.map Grid.ofRows
private theorem box19941_10_gram184_left_eq : splitChild? row19941Orientation.signs box19941_10_gram183_left 0 0 4 11 (159110724029403) false = box19941_10_gram184_left := by decide +kernel

private def box19941_10_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram183_left 0 0 4 11 (159110724029403) true).map Grid.toRows)
private def box19941_10_gram184_right : Option (Grid 12) := box19941_10_gram184_rightRows.map Grid.ofRows
private theorem box19941_10_gram184_right_eq : splitChild? row19941Orientation.signs box19941_10_gram183_left 0 0 4 11 (159110724029403) true = box19941_10_gram184_right := by decide +kernel

private theorem box19941_10_gram185_run : box19941_10_gram184_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram184_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram184_left

private def box19941_10_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram184_left 0 0 1 11 (65692610834925) false).map Grid.toRows)
private def box19941_10_gram185_left : Option (Grid 12) := box19941_10_gram185_leftRows.map Grid.ofRows
private theorem box19941_10_gram185_left_eq : splitChild? row19941Orientation.signs box19941_10_gram184_left 0 0 1 11 (65692610834925) false = box19941_10_gram185_left := by decide +kernel

private def box19941_10_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram184_left 0 0 1 11 (65692610834925) true).map Grid.toRows)
private def box19941_10_gram185_right : Option (Grid 12) := box19941_10_gram185_rightRows.map Grid.ofRows
private theorem box19941_10_gram185_right_eq : splitChild? row19941Orientation.signs box19941_10_gram184_left 0 0 1 11 (65692610834925) true = box19941_10_gram185_right := by decide +kernel

private theorem box19941_10_gram186_run : box19941_10_gram185_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram185_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram185_left

private def box19941_10_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram185_left 0 0 1 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram186_left : Option (Grid 12) := box19941_10_gram186_leftRows.map Grid.ofRows
private theorem box19941_10_gram186_left_eq : splitChild? row19941Orientation.signs box19941_10_gram185_left 0 0 1 11 (42338082536305) false = box19941_10_gram186_left := by decide +kernel

private def box19941_10_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram185_left 0 0 1 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram186_right : Option (Grid 12) := box19941_10_gram186_rightRows.map Grid.ofRows
private theorem box19941_10_gram186_right_eq : splitChild? row19941Orientation.signs box19941_10_gram185_left 0 0 1 11 (42338082536305) true = box19941_10_gram186_right := by decide +kernel

private def box19941_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram186_left.bind (run row19941Orientation.signs 5 0x52315321213032b5b231))).map Grid.toRows)
private def box19941_10_gram187_run0 : Option (Grid 12) := box19941_10_gram187_run0Rows.map Grid.ofRows
private theorem box19941_10_gram187_run0_eq : (box19941_10_gram186_left.bind (run row19941Orientation.signs 5 0x52315321213032b5b231)) = box19941_10_gram187_run0 := by decide +kernel

private theorem box19941_10_gram187_run : box19941_10_gram186_left.bind (run row19941Orientation.signs 5 0x52315321213032b5b231) = box19941_10_gram187_run0 :=
  box19941_10_gram187_run0_eq

def box19941_10_gram187 : Tree 12 := .close 5 0x52315321213032b5b231
private theorem box19941_10_gram187_checked : box19941_10_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram186_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram187_run (by decide +kernel)

private def box19941_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram186_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_10_gram188_run0 : Option (Grid 12) := box19941_10_gram188_run0Rows.map Grid.ofRows
private theorem box19941_10_gram188_run0_eq : (box19941_10_gram186_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_10_gram188_run0 := by decide +kernel

private theorem box19941_10_gram188_run : box19941_10_gram186_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_10_gram188_run0 :=
  box19941_10_gram188_run0_eq

private def box19941_10_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram188_run0 0 0 3 11 (-89047139133546) false).map Grid.toRows)
private def box19941_10_gram188_left : Option (Grid 12) := box19941_10_gram188_leftRows.map Grid.ofRows
private theorem box19941_10_gram188_left_eq : splitChild? row19941Orientation.signs box19941_10_gram188_run0 0 0 3 11 (-89047139133546) false = box19941_10_gram188_left := by decide +kernel

private def box19941_10_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram188_run0 0 0 3 11 (-89047139133546) true).map Grid.toRows)
private def box19941_10_gram188_right : Option (Grid 12) := box19941_10_gram188_rightRows.map Grid.ofRows
private theorem box19941_10_gram188_right_eq : splitChild? row19941Orientation.signs box19941_10_gram188_run0 0 0 3 11 (-89047139133546) true = box19941_10_gram188_right := by decide +kernel

private def box19941_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram188_left.bind (run row19941Orientation.signs 6 0x52b3b253b2313210215353b1))).map Grid.toRows)
private def box19941_10_gram189_run0 : Option (Grid 12) := box19941_10_gram189_run0Rows.map Grid.ofRows
private theorem box19941_10_gram189_run0_eq : (box19941_10_gram188_left.bind (run row19941Orientation.signs 6 0x52b3b253b2313210215353b1)) = box19941_10_gram189_run0 := by decide +kernel

private theorem box19941_10_gram189_run : box19941_10_gram188_left.bind (run row19941Orientation.signs 6 0x52b3b253b2313210215353b1) = box19941_10_gram189_run0 :=
  box19941_10_gram189_run0_eq

def box19941_10_gram189 : Tree 12 := .close 6 0x52b3b253b2313210215353b1
private theorem box19941_10_gram189_checked : box19941_10_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram188_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram189_run (by decide +kernel)

private def box19941_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram188_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram190_run0 : Option (Grid 12) := box19941_10_gram190_run0Rows.map Grid.ofRows
private theorem box19941_10_gram190_run0_eq : (box19941_10_gram188_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram190_run0 := by decide +kernel

private theorem box19941_10_gram190_run : box19941_10_gram188_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram190_run0 :=
  box19941_10_gram190_run0_eq

def box19941_10_gram190 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram190_checked : box19941_10_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram188_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram190_run (by decide +kernel)

def box19941_10_gram188 : Tree 12 := .split 1 0xb051 3 11 (-89047139133546) box19941_10_gram189 box19941_10_gram190
private theorem box19941_10_gram188_checked : box19941_10_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram186_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram188_run box19941_10_gram188_left_eq box19941_10_gram188_right_eq box19941_10_gram189_checked box19941_10_gram190_checked

def box19941_10_gram186 : Tree 12 := .split 0 0x0 1 11 (42338082536305) box19941_10_gram187 box19941_10_gram188
private theorem box19941_10_gram186_checked : box19941_10_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram185_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram186_run box19941_10_gram186_left_eq box19941_10_gram186_right_eq box19941_10_gram187_checked box19941_10_gram188_checked

private theorem box19941_10_gram191_run : box19941_10_gram185_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram185_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram185_right

private def box19941_10_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram185_right 0 0 1 11 (89047139133544) false).map Grid.toRows)
private def box19941_10_gram191_left : Option (Grid 12) := box19941_10_gram191_leftRows.map Grid.ofRows
private theorem box19941_10_gram191_left_eq : splitChild? row19941Orientation.signs box19941_10_gram185_right 0 0 1 11 (89047139133544) false = box19941_10_gram191_left := by decide +kernel

private def box19941_10_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram185_right 0 0 1 11 (89047139133544) true).map Grid.toRows)
private def box19941_10_gram191_right : Option (Grid 12) := box19941_10_gram191_rightRows.map Grid.ofRows
private theorem box19941_10_gram191_right_eq : splitChild? row19941Orientation.signs box19941_10_gram185_right 0 0 1 11 (89047139133544) true = box19941_10_gram191_right := by decide +kernel

private def box19941_10_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram191_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_10_gram192_run0 : Option (Grid 12) := box19941_10_gram192_run0Rows.map Grid.ofRows
private theorem box19941_10_gram192_run0_eq : (box19941_10_gram191_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_10_gram192_run0 := by decide +kernel

private theorem box19941_10_gram192_run : box19941_10_gram191_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_10_gram192_run0 :=
  box19941_10_gram192_run0_eq

private def box19941_10_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram192_run0 0 0 3 11 (-89047139133546) false).map Grid.toRows)
private def box19941_10_gram192_left : Option (Grid 12) := box19941_10_gram192_leftRows.map Grid.ofRows
private theorem box19941_10_gram192_left_eq : splitChild? row19941Orientation.signs box19941_10_gram192_run0 0 0 3 11 (-89047139133546) false = box19941_10_gram192_left := by decide +kernel

private def box19941_10_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram192_run0 0 0 3 11 (-89047139133546) true).map Grid.toRows)
private def box19941_10_gram192_right : Option (Grid 12) := box19941_10_gram192_rightRows.map Grid.ofRows
private theorem box19941_10_gram192_right_eq : splitChild? row19941Orientation.signs box19941_10_gram192_run0 0 0 3 11 (-89047139133546) true = box19941_10_gram192_right := by decide +kernel

private def box19941_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram192_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_10_gram193_run0 : Option (Grid 12) := box19941_10_gram193_run0Rows.map Grid.ofRows
private theorem box19941_10_gram193_run0_eq : (box19941_10_gram192_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_10_gram193_run0 := by decide +kernel

private theorem box19941_10_gram193_run : box19941_10_gram192_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_10_gram193_run0 :=
  box19941_10_gram193_run0_eq

def box19941_10_gram193 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_10_gram193_checked : box19941_10_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram192_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram193_run (by decide +kernel)

private def box19941_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram192_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_10_gram194_run0 : Option (Grid 12) := box19941_10_gram194_run0Rows.map Grid.ofRows
private theorem box19941_10_gram194_run0_eq : (box19941_10_gram192_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_10_gram194_run0 := by decide +kernel

private theorem box19941_10_gram194_run : box19941_10_gram192_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_10_gram194_run0 :=
  box19941_10_gram194_run0_eq

def box19941_10_gram194 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_10_gram194_checked : box19941_10_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram192_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram194_run (by decide +kernel)

def box19941_10_gram192 : Tree 12 := .split 2 0xa1b4b051 3 11 (-89047139133546) box19941_10_gram193 box19941_10_gram194
private theorem box19941_10_gram192_checked : box19941_10_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram191_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram192_run box19941_10_gram192_left_eq box19941_10_gram192_right_eq box19941_10_gram193_checked box19941_10_gram194_checked

private def box19941_10_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram191_right.bind (run row19941Orientation.signs 9 0xb7a474b1b74174bab74174bab721b253b251))).map Grid.toRows)
private def box19941_10_gram195_run0 : Option (Grid 12) := box19941_10_gram195_run0Rows.map Grid.ofRows
private theorem box19941_10_gram195_run0_eq : (box19941_10_gram191_right.bind (run row19941Orientation.signs 9 0xb7a474b1b74174bab74174bab721b253b251)) = box19941_10_gram195_run0 := by decide +kernel

private theorem box19941_10_gram195_run : box19941_10_gram191_right.bind (run row19941Orientation.signs 9 0xb7a474b1b74174bab74174bab721b253b251) = box19941_10_gram195_run0 :=
  box19941_10_gram195_run0_eq

def box19941_10_gram195 : Tree 12 := .close 9 0xb7a474b1b74174bab74174bab721b253b251
private theorem box19941_10_gram195_checked : box19941_10_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram191_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram195_run (by decide +kernel)

def box19941_10_gram191 : Tree 12 := .split 0 0x0 1 11 (89047139133544) box19941_10_gram192 box19941_10_gram195
private theorem box19941_10_gram191_checked : box19941_10_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram185_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram191_run box19941_10_gram191_left_eq box19941_10_gram191_right_eq box19941_10_gram192_checked box19941_10_gram195_checked

def box19941_10_gram185 : Tree 12 := .split 0 0x0 1 11 (65692610834925) box19941_10_gram186 box19941_10_gram191
private theorem box19941_10_gram185_checked : box19941_10_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram185_run box19941_10_gram185_left_eq box19941_10_gram185_right_eq box19941_10_gram186_checked box19941_10_gram191_checked

private theorem box19941_10_gram196_run : box19941_10_gram184_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram184_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram184_right

private def box19941_10_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram184_right 0 0 1 11 (69346596266365) false).map Grid.toRows)
private def box19941_10_gram196_left : Option (Grid 12) := box19941_10_gram196_leftRows.map Grid.ofRows
private theorem box19941_10_gram196_left_eq : splitChild? row19941Orientation.signs box19941_10_gram184_right 0 0 1 11 (69346596266365) false = box19941_10_gram196_left := by decide +kernel

private def box19941_10_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram184_right 0 0 1 11 (69346596266365) true).map Grid.toRows)
private def box19941_10_gram196_right : Option (Grid 12) := box19941_10_gram196_rightRows.map Grid.ofRows
private theorem box19941_10_gram196_right_eq : splitChild? row19941Orientation.signs box19941_10_gram184_right 0 0 1 11 (69346596266365) true = box19941_10_gram196_right := by decide +kernel

private def box19941_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram196_left.bind (run row19941Orientation.signs 2 0x54b1b051))).map Grid.toRows)
private def box19941_10_gram197_run0 : Option (Grid 12) := box19941_10_gram197_run0Rows.map Grid.ofRows
private theorem box19941_10_gram197_run0_eq : (box19941_10_gram196_left.bind (run row19941Orientation.signs 2 0x54b1b051)) = box19941_10_gram197_run0 := by decide +kernel

private theorem box19941_10_gram197_run : box19941_10_gram196_left.bind (run row19941Orientation.signs 2 0x54b1b051) = box19941_10_gram197_run0 :=
  box19941_10_gram197_run0_eq

private def box19941_10_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram197_run0 0 0 4 11 (182465252328023) false).map Grid.toRows)
private def box19941_10_gram197_left : Option (Grid 12) := box19941_10_gram197_leftRows.map Grid.ofRows
private theorem box19941_10_gram197_left_eq : splitChild? row19941Orientation.signs box19941_10_gram197_run0 0 0 4 11 (182465252328023) false = box19941_10_gram197_left := by decide +kernel

private def box19941_10_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram197_run0 0 0 4 11 (182465252328023) true).map Grid.toRows)
private def box19941_10_gram197_right : Option (Grid 12) := box19941_10_gram197_rightRows.map Grid.ofRows
private theorem box19941_10_gram197_right_eq : splitChild? row19941Orientation.signs box19941_10_gram197_run0 0 0 4 11 (182465252328023) true = box19941_10_gram197_right := by decide +kernel

private def box19941_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram197_left.bind (run row19941Orientation.signs 15 0xb041b031b140b475b17575b4b7a4b0737451705175ba74bab7a1a5b4a1b4))).map Grid.toRows)
private def box19941_10_gram198_run0 : Option (Grid 12) := box19941_10_gram198_run0Rows.map Grid.ofRows
private theorem box19941_10_gram198_run0_eq : (box19941_10_gram197_left.bind (run row19941Orientation.signs 15 0xb041b031b140b475b17575b4b7a4b0737451705175ba74bab7a1a5b4a1b4)) = box19941_10_gram198_run0 := by decide +kernel

private theorem box19941_10_gram198_run : box19941_10_gram197_left.bind (run row19941Orientation.signs 15 0xb041b031b140b475b17575b4b7a4b0737451705175ba74bab7a1a5b4a1b4) = box19941_10_gram198_run0 :=
  box19941_10_gram198_run0_eq

def box19941_10_gram198 : Tree 12 := .close 15 0xb041b031b140b475b17575b4b7a4b0737451705175ba74bab7a1a5b4a1b4
private theorem box19941_10_gram198_checked : box19941_10_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram197_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram198_run (by decide +kernel)

private def box19941_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram197_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_10_gram199_run0 : Option (Grid 12) := box19941_10_gram199_run0Rows.map Grid.ofRows
private theorem box19941_10_gram199_run0_eq : (box19941_10_gram197_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_10_gram199_run0 := by decide +kernel

private theorem box19941_10_gram199_run : box19941_10_gram197_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_10_gram199_run0 :=
  box19941_10_gram199_run0_eq

def box19941_10_gram199 : Tree 12 := .close 1 0xb084
private theorem box19941_10_gram199_checked : box19941_10_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram197_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram199_run (by decide +kernel)

def box19941_10_gram197 : Tree 12 := .split 2 0x54b1b051 4 11 (182465252328023) box19941_10_gram198 box19941_10_gram199
private theorem box19941_10_gram197_checked : box19941_10_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram196_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram197_run box19941_10_gram197_left_eq box19941_10_gram197_right_eq box19941_10_gram198_checked box19941_10_gram199_checked

private def box19941_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram196_right.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_10_gram200_run0 : Option (Grid 12) := box19941_10_gram200_run0Rows.map Grid.ofRows
private theorem box19941_10_gram200_run0_eq : (box19941_10_gram196_right.bind (run row19941Orientation.signs 1 0xb251)) = box19941_10_gram200_run0 := by decide +kernel

private theorem box19941_10_gram200_run : box19941_10_gram196_right.bind (run row19941Orientation.signs 1 0xb251) = box19941_10_gram200_run0 :=
  box19941_10_gram200_run0_eq

private def box19941_10_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram200_run0 0 0 4 11 (182465252328023) false).map Grid.toRows)
private def box19941_10_gram200_left : Option (Grid 12) := box19941_10_gram200_leftRows.map Grid.ofRows
private theorem box19941_10_gram200_left_eq : splitChild? row19941Orientation.signs box19941_10_gram200_run0 0 0 4 11 (182465252328023) false = box19941_10_gram200_left := by decide +kernel

private def box19941_10_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram200_run0 0 0 4 11 (182465252328023) true).map Grid.toRows)
private def box19941_10_gram200_right : Option (Grid 12) := box19941_10_gram200_rightRows.map Grid.ofRows
private theorem box19941_10_gram200_right_eq : splitChild? row19941Orientation.signs box19941_10_gram200_run0 0 0 4 11 (182465252328023) true = box19941_10_gram200_right := by decide +kernel

private def box19941_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram200_left.bind (run row19941Orientation.signs 2 0xa1b491b4))).map Grid.toRows)
private def box19941_10_gram201_run0 : Option (Grid 12) := box19941_10_gram201_run0Rows.map Grid.ofRows
private theorem box19941_10_gram201_run0_eq : (box19941_10_gram200_left.bind (run row19941Orientation.signs 2 0xa1b491b4)) = box19941_10_gram201_run0 := by decide +kernel

private theorem box19941_10_gram201_run : box19941_10_gram200_left.bind (run row19941Orientation.signs 2 0xa1b491b4) = box19941_10_gram201_run0 :=
  box19941_10_gram201_run0_eq

private def box19941_10_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram201_run0 0 0 3 11 (-89047139133546) false).map Grid.toRows)
private def box19941_10_gram201_left : Option (Grid 12) := box19941_10_gram201_leftRows.map Grid.ofRows
private theorem box19941_10_gram201_left_eq : splitChild? row19941Orientation.signs box19941_10_gram201_run0 0 0 3 11 (-89047139133546) false = box19941_10_gram201_left := by decide +kernel

private def box19941_10_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram201_run0 0 0 3 11 (-89047139133546) true).map Grid.toRows)
private def box19941_10_gram201_right : Option (Grid 12) := box19941_10_gram201_rightRows.map Grid.ofRows
private theorem box19941_10_gram201_right_eq : splitChild? row19941Orientation.signs box19941_10_gram201_run0 0 0 3 11 (-89047139133546) true = box19941_10_gram201_right := by decide +kernel

private def box19941_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram201_left.bind (run row19941Orientation.signs 6 0xa1b7b7a4b7a1b74174bab731))).map Grid.toRows)
private def box19941_10_gram202_run0 : Option (Grid 12) := box19941_10_gram202_run0Rows.map Grid.ofRows
private theorem box19941_10_gram202_run0_eq : (box19941_10_gram201_left.bind (run row19941Orientation.signs 6 0xa1b7b7a4b7a1b74174bab731)) = box19941_10_gram202_run0 := by decide +kernel

private theorem box19941_10_gram202_run : box19941_10_gram201_left.bind (run row19941Orientation.signs 6 0xa1b7b7a4b7a1b74174bab731) = box19941_10_gram202_run0 :=
  box19941_10_gram202_run0_eq

def box19941_10_gram202 : Tree 12 := .close 6 0xa1b7b7a4b7a1b74174bab731
private theorem box19941_10_gram202_checked : box19941_10_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram201_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram202_run (by decide +kernel)

private def box19941_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram201_right.bind (run row19941Orientation.signs 25 0x907393b2b971b251b7419741b2312130321074ba71bab1a721b5a1b4b25353626532b132b72172302130321021b572b3b253))).map Grid.toRows)
private def box19941_10_gram203_run0 : Option (Grid 12) := box19941_10_gram203_run0Rows.map Grid.ofRows
private theorem box19941_10_gram203_run0_eq : (box19941_10_gram201_right.bind (run row19941Orientation.signs 25 0x907393b2b971b251b7419741b2312130321074ba71bab1a721b5a1b4b25353626532b132b72172302130321021b572b3b253)) = box19941_10_gram203_run0 := by decide +kernel

private theorem box19941_10_gram203_run : box19941_10_gram201_right.bind (run row19941Orientation.signs 25 0x907393b2b971b251b7419741b2312130321074ba71bab1a721b5a1b4b25353626532b132b72172302130321021b572b3b253) = box19941_10_gram203_run0 :=
  box19941_10_gram203_run0_eq

def box19941_10_gram203 : Tree 12 := .close 25 0x907393b2b971b251b7419741b2312130321074ba71bab1a721b5a1b4b25353626532b132b72172302130321021b572b3b253
private theorem box19941_10_gram203_checked : box19941_10_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram201_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram203_run (by decide +kernel)

def box19941_10_gram201 : Tree 12 := .split 2 0xa1b491b4 3 11 (-89047139133546) box19941_10_gram202 box19941_10_gram203
private theorem box19941_10_gram201_checked : box19941_10_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram200_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram201_run box19941_10_gram201_left_eq box19941_10_gram201_right_eq box19941_10_gram202_checked box19941_10_gram203_checked

private def box19941_10_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram200_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_10_gram204_run0 : Option (Grid 12) := box19941_10_gram204_run0Rows.map Grid.ofRows
private theorem box19941_10_gram204_run0_eq : (box19941_10_gram200_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_10_gram204_run0 := by decide +kernel

private theorem box19941_10_gram204_run : box19941_10_gram200_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_10_gram204_run0 :=
  box19941_10_gram204_run0_eq

def box19941_10_gram204 : Tree 12 := .close 1 0xb084
private theorem box19941_10_gram204_checked : box19941_10_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram200_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram204_run (by decide +kernel)

def box19941_10_gram200 : Tree 12 := .split 1 0xb251 4 11 (182465252328023) box19941_10_gram201 box19941_10_gram204
private theorem box19941_10_gram200_checked : box19941_10_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram196_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram200_run box19941_10_gram200_left_eq box19941_10_gram200_right_eq box19941_10_gram201_checked box19941_10_gram204_checked

def box19941_10_gram196 : Tree 12 := .split 0 0x0 1 11 (69346596266365) box19941_10_gram197 box19941_10_gram200
private theorem box19941_10_gram196_checked : box19941_10_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram184_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram196_run box19941_10_gram196_left_eq box19941_10_gram196_right_eq box19941_10_gram197_checked box19941_10_gram200_checked

def box19941_10_gram184 : Tree 12 := .split 0 0x0 4 11 (159110724029403) box19941_10_gram185 box19941_10_gram196
private theorem box19941_10_gram184_checked : box19941_10_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram183_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram184_run box19941_10_gram184_left_eq box19941_10_gram184_right_eq box19941_10_gram185_checked box19941_10_gram196_checked

private def box19941_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram183_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_10_gram205_run0 : Option (Grid 12) := box19941_10_gram205_run0Rows.map Grid.ofRows
private theorem box19941_10_gram205_run0_eq : (box19941_10_gram183_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_10_gram205_run0 := by decide +kernel

private theorem box19941_10_gram205_run : box19941_10_gram183_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_10_gram205_run0 :=
  box19941_10_gram205_run0_eq

def box19941_10_gram205 : Tree 12 := .close 2 0xb253b231
private theorem box19941_10_gram205_checked : box19941_10_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram183_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram205_run (by decide +kernel)

def box19941_10_gram183 : Tree 12 := .split 0 0x0 3 11 (-65692610834926) box19941_10_gram184 box19941_10_gram205
private theorem box19941_10_gram183_checked : box19941_10_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram141_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram183_run box19941_10_gram183_left_eq box19941_10_gram183_right_eq box19941_10_gram184_checked box19941_10_gram205_checked

def box19941_10_gram141 : Tree 12 := .split 0 0x0 4 11 (112401667432164) box19941_10_gram142 box19941_10_gram183
theorem box19941_10_gram141_checked : box19941_10_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram141_run box19941_10_gram141_left_eq box19941_10_gram141_right_eq box19941_10_gram142_checked box19941_10_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
