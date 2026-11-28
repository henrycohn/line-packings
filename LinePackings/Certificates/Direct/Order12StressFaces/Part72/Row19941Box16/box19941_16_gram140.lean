module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

/-! # Gram checks for row 19941 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_16_gram140_run : box19941_16_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram2_right

private def box19941_16_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram2_right 0 0 1 11 (68405297885429) false).map Grid.toRows)
private def box19941_16_gram140_left : Option (Grid 12) := box19941_16_gram140_leftRows.map Grid.ofRows
private theorem box19941_16_gram140_left_eq : splitChild? row19941Orientation.signs box19941_16_gram2_right 0 0 1 11 (68405297885429) false = box19941_16_gram140_left := by decide +kernel

private def box19941_16_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram2_right 0 0 1 11 (68405297885429) true).map Grid.toRows)
private def box19941_16_gram140_right : Option (Grid 12) := box19941_16_gram140_rightRows.map Grid.ofRows
private theorem box19941_16_gram140_right_eq : splitChild? row19941Orientation.signs box19941_16_gram2_right 0 0 1 11 (68405297885429) true = box19941_16_gram140_right := by decide +kernel

private def box19941_16_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram140_left.bind (run row19941Orientation.signs 2 0x54b1b731))).map Grid.toRows)
private def box19941_16_gram141_run0 : Option (Grid 12) := box19941_16_gram141_run0Rows.map Grid.ofRows
private theorem box19941_16_gram141_run0_eq : (box19941_16_gram140_left.bind (run row19941Orientation.signs 2 0x54b1b731)) = box19941_16_gram141_run0 := by decide +kernel

private theorem box19941_16_gram141_run : box19941_16_gram140_left.bind (run row19941Orientation.signs 2 0x54b1b731) = box19941_16_gram141_run0 :=
  box19941_16_gram141_run0_eq

private def box19941_16_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram141_run0 0 0 3 11 (-160753824860105) false).map Grid.toRows)
private def box19941_16_gram141_left : Option (Grid 12) := box19941_16_gram141_leftRows.map Grid.ofRows
private theorem box19941_16_gram141_left_eq : splitChild? row19941Orientation.signs box19941_16_gram141_run0 0 0 3 11 (-160753824860105) false = box19941_16_gram141_left := by decide +kernel

private def box19941_16_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram141_run0 0 0 3 11 (-160753824860105) true).map Grid.toRows)
private def box19941_16_gram141_right : Option (Grid 12) := box19941_16_gram141_rightRows.map Grid.ofRows
private theorem box19941_16_gram141_right_eq : splitChild? row19941Orientation.signs box19941_16_gram141_run0 0 0 3 11 (-160753824860105) true = box19941_16_gram141_right := by decide +kernel

private def box19941_16_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram141_left.bind (run row19941Orientation.signs 11 0x31202153536232102153536265716375754174bab731))).map Grid.toRows)
private def box19941_16_gram142_run0 : Option (Grid 12) := box19941_16_gram142_run0Rows.map Grid.ofRows
private theorem box19941_16_gram142_run0_eq : (box19941_16_gram141_left.bind (run row19941Orientation.signs 11 0x31202153536232102153536265716375754174bab731)) = box19941_16_gram142_run0 := by decide +kernel

private theorem box19941_16_gram142_run : box19941_16_gram141_left.bind (run row19941Orientation.signs 11 0x31202153536232102153536265716375754174bab731) = box19941_16_gram142_run0 :=
  box19941_16_gram142_run0_eq

def box19941_16_gram142 : Tree 12 := .close 11 0x31202153536232102153536265716375754174bab731
private theorem box19941_16_gram142_checked : box19941_16_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram142_run (by decide +kernel)

private theorem box19941_16_gram143_run : box19941_16_gram141_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram141_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram141_right

private def box19941_16_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram141_right 0 0 4 11 (160753824860104) false).map Grid.toRows)
private def box19941_16_gram143_left : Option (Grid 12) := box19941_16_gram143_leftRows.map Grid.ofRows
private theorem box19941_16_gram143_left_eq : splitChild? row19941Orientation.signs box19941_16_gram141_right 0 0 4 11 (160753824860104) false = box19941_16_gram143_left := by decide +kernel

private def box19941_16_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram141_right 0 0 4 11 (160753824860104) true).map Grid.toRows)
private def box19941_16_gram143_right : Option (Grid 12) := box19941_16_gram143_rightRows.map Grid.ofRows
private theorem box19941_16_gram143_right_eq : splitChild? row19941Orientation.signs box19941_16_gram141_right 0 0 4 11 (160753824860104) true = box19941_16_gram143_right := by decide +kernel

private def box19941_16_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram143_left.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_16_gram144_run0 : Option (Grid 12) := box19941_16_gram144_run0Rows.map Grid.ofRows
private theorem box19941_16_gram144_run0_eq : (box19941_16_gram143_left.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_16_gram144_run0 := by decide +kernel

private theorem box19941_16_gram144_run : box19941_16_gram143_left.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_16_gram144_run0 :=
  box19941_16_gram144_run0_eq

private def box19941_16_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram144_run0 0 0 3 11 (-137666693116436) false).map Grid.toRows)
private def box19941_16_gram144_left : Option (Grid 12) := box19941_16_gram144_leftRows.map Grid.ofRows
private theorem box19941_16_gram144_left_eq : splitChild? row19941Orientation.signs box19941_16_gram144_run0 0 0 3 11 (-137666693116436) false = box19941_16_gram144_left := by decide +kernel

private def box19941_16_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram144_run0 0 0 3 11 (-137666693116436) true).map Grid.toRows)
private def box19941_16_gram144_right : Option (Grid 12) := box19941_16_gram144_rightRows.map Grid.ofRows
private theorem box19941_16_gram144_right_eq : splitChild? row19941Orientation.signs box19941_16_gram144_run0 0 0 3 11 (-137666693116436) true = box19941_16_gram144_right := by decide +kernel

private def box19941_16_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram144_left.bind (run row19941Orientation.signs 5 0xb1a7b74174ba71bab731))).map Grid.toRows)
private def box19941_16_gram145_run0 : Option (Grid 12) := box19941_16_gram145_run0Rows.map Grid.ofRows
private theorem box19941_16_gram145_run0_eq : (box19941_16_gram144_left.bind (run row19941Orientation.signs 5 0xb1a7b74174ba71bab731)) = box19941_16_gram145_run0 := by decide +kernel

private theorem box19941_16_gram145_run : box19941_16_gram144_left.bind (run row19941Orientation.signs 5 0xb1a7b74174ba71bab731) = box19941_16_gram145_run0 :=
  box19941_16_gram145_run0_eq

def box19941_16_gram145 : Tree 12 := .close 5 0xb1a7b74174ba71bab731
private theorem box19941_16_gram145_checked : box19941_16_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram144_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram145_run (by decide +kernel)

private theorem box19941_16_gram146_run : box19941_16_gram144_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram144_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram144_right

private def box19941_16_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram144_right 0 0 1 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram146_left : Option (Grid 12) := box19941_16_gram146_leftRows.map Grid.ofRows
private theorem box19941_16_gram146_left_eq : splitChild? row19941Orientation.signs box19941_16_gram144_right 0 0 1 11 (45318166141760) false = box19941_16_gram146_left := by decide +kernel

private def box19941_16_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram144_right 0 0 1 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram146_right : Option (Grid 12) := box19941_16_gram146_rightRows.map Grid.ofRows
private theorem box19941_16_gram146_right_eq : splitChild? row19941Orientation.signs box19941_16_gram144_right 0 0 1 11 (45318166141760) true = box19941_16_gram146_right := by decide +kernel

private def box19941_16_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram146_left.bind (run row19941Orientation.signs 22 0x51745471754154b774b5b47575b471b3b7a1745175b4a1b4b47575b471b374b575b3b7a174baa1b454b1b731))).map Grid.toRows)
private def box19941_16_gram147_run0 : Option (Grid 12) := box19941_16_gram147_run0Rows.map Grid.ofRows
private theorem box19941_16_gram147_run0_eq : (box19941_16_gram146_left.bind (run row19941Orientation.signs 22 0x51745471754154b774b5b47575b471b3b7a1745175b4a1b4b47575b471b374b575b3b7a174baa1b454b1b731)) = box19941_16_gram147_run0 := by decide +kernel

private theorem box19941_16_gram147_run : box19941_16_gram146_left.bind (run row19941Orientation.signs 22 0x51745471754154b774b5b47575b471b3b7a1745175b4a1b4b47575b471b374b575b3b7a174baa1b454b1b731) = box19941_16_gram147_run0 :=
  box19941_16_gram147_run0_eq

def box19941_16_gram147 : Tree 12 := .close 22 0x51745471754154b774b5b47575b471b3b7a1745175b4a1b4b47575b471b374b575b3b7a174baa1b454b1b731
private theorem box19941_16_gram147_checked : box19941_16_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram146_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram147_run (by decide +kernel)

private def box19941_16_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram146_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_16_gram148_run0 : Option (Grid 12) := box19941_16_gram148_run0Rows.map Grid.ofRows
private theorem box19941_16_gram148_run0_eq : (box19941_16_gram146_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731)) = box19941_16_gram148_run0 := by decide +kernel

private theorem box19941_16_gram148_run : box19941_16_gram146_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731) = box19941_16_gram148_run0 :=
  box19941_16_gram148_run0_eq

def box19941_16_gram148 : Tree 12 := .close 8 0xba71b74174ba71baa1b4b7a474b1b731
private theorem box19941_16_gram148_checked : box19941_16_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram146_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram148_run (by decide +kernel)

def box19941_16_gram146 : Tree 12 := .split 0 0x0 1 11 (45318166141760) box19941_16_gram147 box19941_16_gram148
private theorem box19941_16_gram146_checked : box19941_16_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram144_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram146_run box19941_16_gram146_left_eq box19941_16_gram146_right_eq box19941_16_gram147_checked box19941_16_gram148_checked

def box19941_16_gram144 : Tree 12 := .split 2 0x74baa1b4 3 11 (-137666693116436) box19941_16_gram145 box19941_16_gram146
private theorem box19941_16_gram144_checked : box19941_16_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram143_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram144_run box19941_16_gram144_left_eq box19941_16_gram144_right_eq box19941_16_gram145_checked box19941_16_gram146_checked

private def box19941_16_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram143_right.bind (run row19941Orientation.signs 8 0x74ba54b1b051b941b731a1b491b4b1a4))).map Grid.toRows)
private def box19941_16_gram149_run0 : Option (Grid 12) := box19941_16_gram149_run0Rows.map Grid.ofRows
private theorem box19941_16_gram149_run0_eq : (box19941_16_gram143_right.bind (run row19941Orientation.signs 8 0x74ba54b1b051b941b731a1b491b4b1a4)) = box19941_16_gram149_run0 := by decide +kernel

private theorem box19941_16_gram149_run : box19941_16_gram143_right.bind (run row19941Orientation.signs 8 0x74ba54b1b051b941b731a1b491b4b1a4) = box19941_16_gram149_run0 :=
  box19941_16_gram149_run0_eq

private def box19941_16_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram149_run0 0 0 3 11 (-137666693116436) false).map Grid.toRows)
private def box19941_16_gram149_left : Option (Grid 12) := box19941_16_gram149_leftRows.map Grid.ofRows
private theorem box19941_16_gram149_left_eq : splitChild? row19941Orientation.signs box19941_16_gram149_run0 0 0 3 11 (-137666693116436) false = box19941_16_gram149_left := by decide +kernel

private def box19941_16_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram149_run0 0 0 3 11 (-137666693116436) true).map Grid.toRows)
private def box19941_16_gram149_right : Option (Grid 12) := box19941_16_gram149_rightRows.map Grid.ofRows
private theorem box19941_16_gram149_right_eq : splitChild? row19941Orientation.signs box19941_16_gram149_run0 0 0 3 11 (-137666693116436) true = box19941_16_gram149_right := by decide +kernel

private def box19941_16_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram149_left.bind (run row19941Orientation.signs 21 0x8174817381434372745242717251754184b0874074ba71ba43b993b893b487b3425343b1b731b03184b0))).map Grid.toRows)
private def box19941_16_gram150_run0 : Option (Grid 12) := box19941_16_gram150_run0Rows.map Grid.ofRows
private theorem box19941_16_gram150_run0_eq : (box19941_16_gram149_left.bind (run row19941Orientation.signs 21 0x8174817381434372745242717251754184b0874074ba71ba43b993b893b487b3425343b1b731b03184b0)) = box19941_16_gram150_run0 := by decide +kernel

private theorem box19941_16_gram150_run : box19941_16_gram149_left.bind (run row19941Orientation.signs 21 0x8174817381434372745242717251754184b0874074ba71ba43b993b893b487b3425343b1b731b03184b0) = box19941_16_gram150_run0 :=
  box19941_16_gram150_run0_eq

def box19941_16_gram150 : Tree 12 := .close 21 0x8174817381434372745242717251754184b0874074ba71ba43b993b893b487b3425343b1b731b03184b0
private theorem box19941_16_gram150_checked : box19941_16_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram149_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram150_run (by decide +kernel)

private def box19941_16_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram149_right.bind (run row19941Orientation.signs 5 0x84b0b073708487b384b0))).map Grid.toRows)
private def box19941_16_gram151_run0 : Option (Grid 12) := box19941_16_gram151_run0Rows.map Grid.ofRows
private theorem box19941_16_gram151_run0_eq : (box19941_16_gram149_right.bind (run row19941Orientation.signs 5 0x84b0b073708487b384b0)) = box19941_16_gram151_run0 := by decide +kernel

private theorem box19941_16_gram151_run : box19941_16_gram149_right.bind (run row19941Orientation.signs 5 0x84b0b073708487b384b0) = box19941_16_gram151_run0 :=
  box19941_16_gram151_run0_eq

private def box19941_16_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram151_run0 0 0 4 11 (183840956603773) false).map Grid.toRows)
private def box19941_16_gram151_left : Option (Grid 12) := box19941_16_gram151_leftRows.map Grid.ofRows
private theorem box19941_16_gram151_left_eq : splitChild? row19941Orientation.signs box19941_16_gram151_run0 0 0 4 11 (183840956603773) false = box19941_16_gram151_left := by decide +kernel

private def box19941_16_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram151_run0 0 0 4 11 (183840956603773) true).map Grid.toRows)
private def box19941_16_gram151_right : Option (Grid 12) := box19941_16_gram151_rightRows.map Grid.ofRows
private theorem box19941_16_gram151_right_eq : splitChild? row19941Orientation.signs box19941_16_gram151_run0 0 0 4 11 (183840956603773) true = box19941_16_gram151_right := by decide +kernel

private def box19941_16_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram151_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4))).map Grid.toRows)
private def box19941_16_gram152_run0 : Option (Grid 12) := box19941_16_gram152_run0Rows.map Grid.ofRows
private theorem box19941_16_gram152_run0_eq : (box19941_16_gram151_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4)) = box19941_16_gram152_run0 := by decide +kernel

private theorem box19941_16_gram152_run : box19941_16_gram151_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4) = box19941_16_gram152_run0 :=
  box19941_16_gram152_run0_eq

def box19941_16_gram152 : Tree 12 := .close 5 0xb783b7a1874074baa1b4
private theorem box19941_16_gram152_checked : box19941_16_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram151_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram152_run (by decide +kernel)

private def box19941_16_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram151_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_16_gram153_run0 : Option (Grid 12) := box19941_16_gram153_run0Rows.map Grid.ofRows
private theorem box19941_16_gram153_run0_eq : (box19941_16_gram151_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_16_gram153_run0 := by decide +kernel

private theorem box19941_16_gram153_run : box19941_16_gram151_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_16_gram153_run0 :=
  box19941_16_gram153_run0_eq

def box19941_16_gram153 : Tree 12 := .close 1 0xb084
private theorem box19941_16_gram153_checked : box19941_16_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram151_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram153_run (by decide +kernel)

def box19941_16_gram151 : Tree 12 := .split 5 0x84b0b073708487b384b0 4 11 (183840956603773) box19941_16_gram152 box19941_16_gram153
private theorem box19941_16_gram151_checked : box19941_16_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram149_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram151_run box19941_16_gram151_left_eq box19941_16_gram151_right_eq box19941_16_gram152_checked box19941_16_gram153_checked

def box19941_16_gram149 : Tree 12 := .split 8 0x74ba54b1b051b941b731a1b491b4b1a4 3 11 (-137666693116436) box19941_16_gram150 box19941_16_gram151
private theorem box19941_16_gram149_checked : box19941_16_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram143_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram149_run box19941_16_gram149_left_eq box19941_16_gram149_right_eq box19941_16_gram150_checked box19941_16_gram151_checked

def box19941_16_gram143 : Tree 12 := .split 0 0x0 4 11 (160753824860104) box19941_16_gram144 box19941_16_gram149
private theorem box19941_16_gram143_checked : box19941_16_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram141_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram143_run box19941_16_gram143_left_eq box19941_16_gram143_right_eq box19941_16_gram144_checked box19941_16_gram149_checked

def box19941_16_gram141 : Tree 12 := .split 2 0x54b1b731 3 11 (-160753824860105) box19941_16_gram142 box19941_16_gram143
private theorem box19941_16_gram141_checked : box19941_16_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram140_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram141_run box19941_16_gram141_left_eq box19941_16_gram141_right_eq box19941_16_gram142_checked box19941_16_gram143_checked

private def box19941_16_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram140_right.bind (run row19941Orientation.signs 3 0x74bab051b731))).map Grid.toRows)
private def box19941_16_gram154_run0 : Option (Grid 12) := box19941_16_gram154_run0Rows.map Grid.ofRows
private theorem box19941_16_gram154_run0_eq : (box19941_16_gram140_right.bind (run row19941Orientation.signs 3 0x74bab051b731)) = box19941_16_gram154_run0 := by decide +kernel

private theorem box19941_16_gram154_run : box19941_16_gram140_right.bind (run row19941Orientation.signs 3 0x74bab051b731) = box19941_16_gram154_run0 :=
  box19941_16_gram154_run0_eq

private def box19941_16_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram154_run0 0 0 4 11 (160753824860104) false).map Grid.toRows)
private def box19941_16_gram154_left : Option (Grid 12) := box19941_16_gram154_leftRows.map Grid.ofRows
private theorem box19941_16_gram154_left_eq : splitChild? row19941Orientation.signs box19941_16_gram154_run0 0 0 4 11 (160753824860104) false = box19941_16_gram154_left := by decide +kernel

private def box19941_16_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram154_run0 0 0 4 11 (160753824860104) true).map Grid.toRows)
private def box19941_16_gram154_right : Option (Grid 12) := box19941_16_gram154_rightRows.map Grid.ofRows
private theorem box19941_16_gram154_right_eq : splitChild? row19941Orientation.signs box19941_16_gram154_run0 0 0 4 11 (160753824860104) true = box19941_16_gram154_right := by decide +kernel

private def box19941_16_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram154_left.bind (run row19941Orientation.signs 31 0x729192719761726161b9b6a76194b974a674917464b1b671b74174ba71ba64b9b6a7b4a764a797b4b7a4b974b674a674b174a174b74174ba71baa1b4b741))).map Grid.toRows)
private def box19941_16_gram155_run0 : Option (Grid 12) := box19941_16_gram155_run0Rows.map Grid.ofRows
private theorem box19941_16_gram155_run0_eq : (box19941_16_gram154_left.bind (run row19941Orientation.signs 31 0x729192719761726161b9b6a76194b974a674917464b1b671b74174ba71ba64b9b6a7b4a764a797b4b7a4b974b674a674b174a174b74174ba71baa1b4b741)) = box19941_16_gram155_run0 := by decide +kernel

private theorem box19941_16_gram155_run : box19941_16_gram154_left.bind (run row19941Orientation.signs 31 0x729192719761726161b9b6a76194b974a674917464b1b671b74174ba71ba64b9b6a7b4a764a797b4b7a4b974b674a674b174a174b74174ba71baa1b4b741) = box19941_16_gram155_run0 :=
  box19941_16_gram155_run0_eq

def box19941_16_gram155 : Tree 12 := .close 31 0x729192719761726161b9b6a76194b974a674917464b1b671b74174ba71ba64b9b6a7b4a764a797b4b7a4b974b674a674b174a174b74174ba71baa1b4b741
private theorem box19941_16_gram155_checked : box19941_16_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram154_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram155_run (by decide +kernel)

private def box19941_16_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram154_right.bind (run row19941Orientation.signs 13 0x817487b38173b37181b0874074ba71ba84b9b1a7a1b4b7a4b974))).map Grid.toRows)
private def box19941_16_gram156_run0 : Option (Grid 12) := box19941_16_gram156_run0Rows.map Grid.ofRows
private theorem box19941_16_gram156_run0_eq : (box19941_16_gram154_right.bind (run row19941Orientation.signs 13 0x817487b38173b37181b0874074ba71ba84b9b1a7a1b4b7a4b974)) = box19941_16_gram156_run0 := by decide +kernel

private theorem box19941_16_gram156_run : box19941_16_gram154_right.bind (run row19941Orientation.signs 13 0x817487b38173b37181b0874074ba71ba84b9b1a7a1b4b7a4b974) = box19941_16_gram156_run0 :=
  box19941_16_gram156_run0_eq

def box19941_16_gram156 : Tree 12 := .close 13 0x817487b38173b37181b0874074ba71ba84b9b1a7a1b4b7a4b974
private theorem box19941_16_gram156_checked : box19941_16_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram154_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram156_run (by decide +kernel)

def box19941_16_gram154 : Tree 12 := .split 3 0x74bab051b731 4 11 (160753824860104) box19941_16_gram155 box19941_16_gram156
private theorem box19941_16_gram154_checked : box19941_16_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram140_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram154_run box19941_16_gram154_left_eq box19941_16_gram154_right_eq box19941_16_gram155_checked box19941_16_gram156_checked

def box19941_16_gram140 : Tree 12 := .split 0 0x0 1 11 (68405297885429) box19941_16_gram141 box19941_16_gram154
theorem box19941_16_gram140_checked : box19941_16_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram140_run box19941_16_gram140_left_eq box19941_16_gram140_right_eq box19941_16_gram141_checked box19941_16_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
