module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_13_gram140_run : box19941_13_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram2_right

private def box19941_13_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram2_right 0 0 4 11 (159931728949547) false).map Grid.toRows)
private def box19941_13_gram140_left : Option (Grid 12) := box19941_13_gram140_leftRows.map Grid.ofRows
private theorem box19941_13_gram140_left_eq : splitChild? row19941Orientation.signs box19941_13_gram2_right 0 0 4 11 (159931728949547) false = box19941_13_gram140_left := by decide +kernel

private def box19941_13_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram2_right 0 0 4 11 (159931728949547) true).map Grid.toRows)
private def box19941_13_gram140_right : Option (Grid 12) := box19941_13_gram140_rightRows.map Grid.ofRows
private theorem box19941_13_gram140_right_eq : splitChild? row19941Orientation.signs box19941_13_gram2_right 0 0 4 11 (159931728949547) true = box19941_13_gram140_right := by decide +kernel

private theorem box19941_13_gram141_run : box19941_13_gram140_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram140_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram140_left

private def box19941_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram140_left 0 0 1 11 (67047317874557) false).map Grid.toRows)
private def box19941_13_gram141_left : Option (Grid 12) := box19941_13_gram141_leftRows.map Grid.ofRows
private theorem box19941_13_gram141_left_eq : splitChild? row19941Orientation.signs box19941_13_gram140_left 0 0 1 11 (67047317874557) false = box19941_13_gram141_left := by decide +kernel

private def box19941_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram140_left 0 0 1 11 (67047317874557) true).map Grid.toRows)
private def box19941_13_gram141_right : Option (Grid 12) := box19941_13_gram141_rightRows.map Grid.ofRows
private theorem box19941_13_gram141_right_eq : splitChild? row19941Orientation.signs box19941_13_gram140_left 0 0 1 11 (67047317874557) true = box19941_13_gram141_right := by decide +kernel

private def box19941_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram141_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_13_gram142_run0 : Option (Grid 12) := box19941_13_gram142_run0Rows.map Grid.ofRows
private theorem box19941_13_gram142_run0_eq : (box19941_13_gram141_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_13_gram142_run0 := by decide +kernel

private theorem box19941_13_gram142_run : box19941_13_gram141_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_13_gram142_run0 :=
  box19941_13_gram142_run0_eq

private def box19941_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram142_run0 0 0 3 11 (-159931728949548) false).map Grid.toRows)
private def box19941_13_gram142_left : Option (Grid 12) := box19941_13_gram142_leftRows.map Grid.ofRows
private theorem box19941_13_gram142_left_eq : splitChild? row19941Orientation.signs box19941_13_gram142_run0 0 0 3 11 (-159931728949548) false = box19941_13_gram142_left := by decide +kernel

private def box19941_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram142_run0 0 0 3 11 (-159931728949548) true).map Grid.toRows)
private def box19941_13_gram142_right : Option (Grid 12) := box19941_13_gram142_rightRows.map Grid.ofRows
private theorem box19941_13_gram142_right_eq : splitChild? row19941Orientation.signs box19941_13_gram142_run0 0 0 3 11 (-159931728949548) true = box19941_13_gram142_right := by decide +kernel

private def box19941_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram142_left.bind (run row19941Orientation.signs 2 0xb1a7b731))).map Grid.toRows)
private def box19941_13_gram143_run0 : Option (Grid 12) := box19941_13_gram143_run0Rows.map Grid.ofRows
private theorem box19941_13_gram143_run0_eq : (box19941_13_gram142_left.bind (run row19941Orientation.signs 2 0xb1a7b731)) = box19941_13_gram143_run0 := by decide +kernel

private theorem box19941_13_gram143_run : box19941_13_gram142_left.bind (run row19941Orientation.signs 2 0xb1a7b731) = box19941_13_gram143_run0 :=
  box19941_13_gram143_run0_eq

def box19941_13_gram143 : Tree 12 := .close 2 0xb1a7b731
private theorem box19941_13_gram143_checked : box19941_13_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram142_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram143_run (by decide +kernel)

private theorem box19941_13_gram144_run : box19941_13_gram142_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram142_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram142_right

private def box19941_13_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram142_right 0 0 1 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram144_left : Option (Grid 12) := box19941_13_gram144_leftRows.map Grid.ofRows
private theorem box19941_13_gram144_left_eq : splitChild? row19941Orientation.signs box19941_13_gram142_right 0 0 1 11 (43826215105809) false = box19941_13_gram144_left := by decide +kernel

private def box19941_13_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram142_right 0 0 1 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram144_right : Option (Grid 12) := box19941_13_gram144_rightRows.map Grid.ofRows
private theorem box19941_13_gram144_right_eq : splitChild? row19941Orientation.signs box19941_13_gram142_right 0 0 1 11 (43826215105809) true = box19941_13_gram144_right := by decide +kernel

private def box19941_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram144_left.bind (run row19941Orientation.signs 32 0x7153536265325371324043b774b542b575b471b4b7a454b774b5b47575b4b7a474b5b47575b4b7a474b5b47575b475ba74b1b7a174baa1b4a5b154b1b251b731))).map Grid.toRows)
private def box19941_13_gram145_run0 : Option (Grid 12) := box19941_13_gram145_run0Rows.map Grid.ofRows
private theorem box19941_13_gram145_run0_eq : (box19941_13_gram144_left.bind (run row19941Orientation.signs 32 0x7153536265325371324043b774b542b575b471b4b7a454b774b5b47575b4b7a474b5b47575b4b7a474b5b47575b475ba74b1b7a174baa1b4a5b154b1b251b731)) = box19941_13_gram145_run0 := by decide +kernel

private theorem box19941_13_gram145_run : box19941_13_gram144_left.bind (run row19941Orientation.signs 32 0x7153536265325371324043b774b542b575b471b4b7a454b774b5b47575b4b7a474b5b47575b4b7a474b5b47575b475ba74b1b7a174baa1b4a5b154b1b251b731) = box19941_13_gram145_run0 :=
  box19941_13_gram145_run0_eq

def box19941_13_gram145 : Tree 12 := .close 32 0x7153536265325371324043b774b542b575b471b4b7a454b774b5b47575b4b7a474b5b47575b4b7a474b5b47575b475ba74b1b7a174baa1b4a5b154b1b251b731
private theorem box19941_13_gram145_checked : box19941_13_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram144_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram145_run (by decide +kernel)

private def box19941_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram144_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_13_gram146_run0 : Option (Grid 12) := box19941_13_gram146_run0Rows.map Grid.ofRows
private theorem box19941_13_gram146_run0_eq : (box19941_13_gram144_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731)) = box19941_13_gram146_run0 := by decide +kernel

private theorem box19941_13_gram146_run : box19941_13_gram144_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731) = box19941_13_gram146_run0 :=
  box19941_13_gram146_run0_eq

def box19941_13_gram146 : Tree 12 := .close 8 0xb471b74174ba71baa1b4b7a474b1b731
private theorem box19941_13_gram146_checked : box19941_13_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram144_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram146_run (by decide +kernel)

def box19941_13_gram144 : Tree 12 := .split 0 0x0 1 11 (43826215105809) box19941_13_gram145 box19941_13_gram146
private theorem box19941_13_gram144_checked : box19941_13_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram142_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram144_run box19941_13_gram144_left_eq box19941_13_gram144_right_eq box19941_13_gram145_checked box19941_13_gram146_checked

def box19941_13_gram142 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-159931728949548) box19941_13_gram143 box19941_13_gram144
private theorem box19941_13_gram142_checked : box19941_13_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram141_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram142_run box19941_13_gram142_left_eq box19941_13_gram142_right_eq box19941_13_gram143_checked box19941_13_gram144_checked

private def box19941_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram141_right.bind (run row19941Orientation.signs 15 0xb1a7a1b471b4b7a4b174a174b471b74174bab174b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_13_gram147_run0 : Option (Grid 12) := box19941_13_gram147_run0Rows.map Grid.ofRows
private theorem box19941_13_gram147_run0_eq : (box19941_13_gram141_right.bind (run row19941Orientation.signs 15 0xb1a7a1b471b4b7a4b174a174b471b74174bab174b74174ba71baa1b4b731)) = box19941_13_gram147_run0 := by decide +kernel

private theorem box19941_13_gram147_run : box19941_13_gram141_right.bind (run row19941Orientation.signs 15 0xb1a7a1b471b4b7a4b174a174b471b74174bab174b74174ba71baa1b4b731) = box19941_13_gram147_run0 :=
  box19941_13_gram147_run0_eq

def box19941_13_gram147 : Tree 12 := .close 15 0xb1a7a1b471b4b7a4b174a174b471b74174bab174b74174ba71baa1b4b731
private theorem box19941_13_gram147_checked : box19941_13_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram141_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram147_run (by decide +kernel)

def box19941_13_gram141 : Tree 12 := .split 0 0x0 1 11 (67047317874557) box19941_13_gram142 box19941_13_gram147
private theorem box19941_13_gram141_checked : box19941_13_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram140_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram141_run box19941_13_gram141_left_eq box19941_13_gram141_right_eq box19941_13_gram142_checked box19941_13_gram147_checked

private def box19941_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram140_right.bind (run row19941Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box19941_13_gram148_run0 : Option (Grid 12) := box19941_13_gram148_run0Rows.map Grid.ofRows
private theorem box19941_13_gram148_run0_eq : (box19941_13_gram140_right.bind (run row19941Orientation.signs 1 0xb1a4)) = box19941_13_gram148_run0 := by decide +kernel

private theorem box19941_13_gram148_run : box19941_13_gram140_right.bind (run row19941Orientation.signs 1 0xb1a4) = box19941_13_gram148_run0 :=
  box19941_13_gram148_run0_eq

private def box19941_13_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram148_run0 0 0 3 11 (-159931728949548) false).map Grid.toRows)
private def box19941_13_gram148_left : Option (Grid 12) := box19941_13_gram148_leftRows.map Grid.ofRows
private theorem box19941_13_gram148_left_eq : splitChild? row19941Orientation.signs box19941_13_gram148_run0 0 0 3 11 (-159931728949548) false = box19941_13_gram148_left := by decide +kernel

private def box19941_13_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram148_run0 0 0 3 11 (-159931728949548) true).map Grid.toRows)
private def box19941_13_gram148_right : Option (Grid 12) := box19941_13_gram148_rightRows.map Grid.ofRows
private theorem box19941_13_gram148_right_eq : splitChild? row19941Orientation.signs box19941_13_gram148_run0 0 0 3 11 (-159931728949548) true = box19941_13_gram148_right := by decide +kernel

private def box19941_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram148_left.bind (run row19941Orientation.signs 10 0x205454b34372427172514251754174ba54b3b731))).map Grid.toRows)
private def box19941_13_gram149_run0 : Option (Grid 12) := box19941_13_gram149_run0Rows.map Grid.ofRows
private theorem box19941_13_gram149_run0_eq : (box19941_13_gram148_left.bind (run row19941Orientation.signs 10 0x205454b34372427172514251754174ba54b3b731)) = box19941_13_gram149_run0 := by decide +kernel

private theorem box19941_13_gram149_run : box19941_13_gram148_left.bind (run row19941Orientation.signs 10 0x205454b34372427172514251754174ba54b3b731) = box19941_13_gram149_run0 :=
  box19941_13_gram149_run0_eq

def box19941_13_gram149 : Tree 12 := .close 10 0x205454b34372427172514251754174ba54b3b731
private theorem box19941_13_gram149_checked : box19941_13_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram148_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram149_run (by decide +kernel)

private theorem box19941_13_gram150_run : box19941_13_gram148_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram148_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram148_right

private def box19941_13_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram148_right 0 0 1 11 (70527206282840) false).map Grid.toRows)
private def box19941_13_gram150_left : Option (Grid 12) := box19941_13_gram150_leftRows.map Grid.ofRows
private theorem box19941_13_gram150_left_eq : splitChild? row19941Orientation.signs box19941_13_gram148_right 0 0 1 11 (70527206282840) false = box19941_13_gram150_left := by decide +kernel

private def box19941_13_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram148_right 0 0 1 11 (70527206282840) true).map Grid.toRows)
private def box19941_13_gram150_right : Option (Grid 12) := box19941_13_gram150_rightRows.map Grid.ofRows
private theorem box19941_13_gram150_right_eq : splitChild? row19941Orientation.signs box19941_13_gram148_right 0 0 1 11 (70527206282840) true = box19941_13_gram150_right := by decide +kernel

private def box19941_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram150_left.bind (run row19941Orientation.signs 2 0x54b1b731))).map Grid.toRows)
private def box19941_13_gram151_run0 : Option (Grid 12) := box19941_13_gram151_run0Rows.map Grid.ofRows
private theorem box19941_13_gram151_run0_eq : (box19941_13_gram150_left.bind (run row19941Orientation.signs 2 0x54b1b731)) = box19941_13_gram151_run0 := by decide +kernel

private theorem box19941_13_gram151_run : box19941_13_gram150_left.bind (run row19941Orientation.signs 2 0x54b1b731) = box19941_13_gram151_run0 :=
  box19941_13_gram151_run0_eq

private def box19941_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram151_run0 0 0 4 11 (183152831718295) false).map Grid.toRows)
private def box19941_13_gram151_left : Option (Grid 12) := box19941_13_gram151_leftRows.map Grid.ofRows
private theorem box19941_13_gram151_left_eq : splitChild? row19941Orientation.signs box19941_13_gram151_run0 0 0 4 11 (183152831718295) false = box19941_13_gram151_left := by decide +kernel

private def box19941_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram151_run0 0 0 4 11 (183152831718295) true).map Grid.toRows)
private def box19941_13_gram151_right : Option (Grid 12) := box19941_13_gram151_rightRows.map Grid.ofRows
private theorem box19941_13_gram151_right_eq : splitChild? row19941Orientation.signs box19941_13_gram151_run0 0 0 4 11 (183152831718295) true = box19941_13_gram151_right := by decide +kernel

private def box19941_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram151_left.bind (run row19941Orientation.signs 7 0xb75475b374b1b7a1754174baa1b4))).map Grid.toRows)
private def box19941_13_gram152_run0 : Option (Grid 12) := box19941_13_gram152_run0Rows.map Grid.ofRows
private theorem box19941_13_gram152_run0_eq : (box19941_13_gram151_left.bind (run row19941Orientation.signs 7 0xb75475b374b1b7a1754174baa1b4)) = box19941_13_gram152_run0 := by decide +kernel

private theorem box19941_13_gram152_run : box19941_13_gram151_left.bind (run row19941Orientation.signs 7 0xb75475b374b1b7a1754174baa1b4) = box19941_13_gram152_run0 :=
  box19941_13_gram152_run0_eq

def box19941_13_gram152 : Tree 12 := .close 7 0xb75475b374b1b7a1754174baa1b4
private theorem box19941_13_gram152_checked : box19941_13_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram151_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram152_run (by decide +kernel)

private def box19941_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram151_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_13_gram153_run0 : Option (Grid 12) := box19941_13_gram153_run0Rows.map Grid.ofRows
private theorem box19941_13_gram153_run0_eq : (box19941_13_gram151_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_13_gram153_run0 := by decide +kernel

private theorem box19941_13_gram153_run : box19941_13_gram151_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_13_gram153_run0 :=
  box19941_13_gram153_run0_eq

def box19941_13_gram153 : Tree 12 := .close 1 0xb084
private theorem box19941_13_gram153_checked : box19941_13_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram151_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram153_run (by decide +kernel)

def box19941_13_gram151 : Tree 12 := .split 2 0x54b1b731 4 11 (183152831718295) box19941_13_gram152 box19941_13_gram153
private theorem box19941_13_gram151_checked : box19941_13_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram150_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram151_run box19941_13_gram151_left_eq box19941_13_gram151_right_eq box19941_13_gram152_checked box19941_13_gram153_checked

private def box19941_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram150_right.bind (run row19941Orientation.signs 11 0x71baa1b7b7a4b783874184b074baa1b481b3b051b731))).map Grid.toRows)
private def box19941_13_gram154_run0 : Option (Grid 12) := box19941_13_gram154_run0Rows.map Grid.ofRows
private theorem box19941_13_gram154_run0_eq : (box19941_13_gram150_right.bind (run row19941Orientation.signs 11 0x71baa1b7b7a4b783874184b074baa1b481b3b051b731)) = box19941_13_gram154_run0 := by decide +kernel

private theorem box19941_13_gram154_run : box19941_13_gram150_right.bind (run row19941Orientation.signs 11 0x71baa1b7b7a4b783874184b074baa1b481b3b051b731) = box19941_13_gram154_run0 :=
  box19941_13_gram154_run0_eq

def box19941_13_gram154 : Tree 12 := .close 11 0x71baa1b7b7a4b783874184b074baa1b481b3b051b731
private theorem box19941_13_gram154_checked : box19941_13_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram150_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram154_run (by decide +kernel)

def box19941_13_gram150 : Tree 12 := .split 0 0x0 1 11 (70527206282840) box19941_13_gram151 box19941_13_gram154
private theorem box19941_13_gram150_checked : box19941_13_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram148_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram150_run box19941_13_gram150_left_eq box19941_13_gram150_right_eq box19941_13_gram151_checked box19941_13_gram154_checked

def box19941_13_gram148 : Tree 12 := .split 1 0xb1a4 3 11 (-159931728949548) box19941_13_gram149 box19941_13_gram150
private theorem box19941_13_gram148_checked : box19941_13_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram140_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram148_run box19941_13_gram148_left_eq box19941_13_gram148_right_eq box19941_13_gram149_checked box19941_13_gram150_checked

def box19941_13_gram140 : Tree 12 := .split 0 0x0 4 11 (159931728949547) box19941_13_gram141 box19941_13_gram148
theorem box19941_13_gram140_checked : box19941_13_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram140_run box19941_13_gram140_left_eq box19941_13_gram140_right_eq box19941_13_gram141_checked box19941_13_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
