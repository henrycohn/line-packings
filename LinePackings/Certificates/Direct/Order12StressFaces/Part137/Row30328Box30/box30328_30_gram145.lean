module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram25_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_30_gram145_run0 : Option (Grid 12) := box30328_30_gram145_run0Rows.map Grid.ofRows
private theorem box30328_30_gram145_run0_eq : (box30328_30_gram25_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_30_gram145_run0 := by decide +kernel

private theorem box30328_30_gram145_run : box30328_30_gram25_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_30_gram145_run0 :=
  box30328_30_gram145_run0_eq

private def box30328_30_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram145_run0 0 0 0 5 (97240534856990) false).map Grid.toRows)
private def box30328_30_gram145_left : Option (Grid 12) := box30328_30_gram145_leftRows.map Grid.ofRows
private theorem box30328_30_gram145_left_eq : splitChild? row30328Orientation.signs box30328_30_gram145_run0 0 0 0 5 (97240534856990) false = box30328_30_gram145_left := by decide +kernel

private def box30328_30_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram145_run0 0 0 0 5 (97240534856990) true).map Grid.toRows)
private def box30328_30_gram145_right : Option (Grid 12) := box30328_30_gram145_rightRows.map Grid.ofRows
private theorem box30328_30_gram145_right_eq : splitChild? row30328Orientation.signs box30328_30_gram145_run0 0 0 0 5 (97240534856990) true = box30328_30_gram145_right := by decide +kernel

private def box30328_30_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram145_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_30_gram146_run0 : Option (Grid 12) := box30328_30_gram146_run0Rows.map Grid.ofRows
private theorem box30328_30_gram146_run0_eq : (box30328_30_gram145_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_30_gram146_run0 := by decide +kernel

private theorem box30328_30_gram146_run : box30328_30_gram145_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_30_gram146_run0 :=
  box30328_30_gram146_run0_eq

private def box30328_30_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram146_run0 0 0 0 7 (97240534856990) false).map Grid.toRows)
private def box30328_30_gram146_left : Option (Grid 12) := box30328_30_gram146_leftRows.map Grid.ofRows
private theorem box30328_30_gram146_left_eq : splitChild? row30328Orientation.signs box30328_30_gram146_run0 0 0 0 7 (97240534856990) false = box30328_30_gram146_left := by decide +kernel

private def box30328_30_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram146_run0 0 0 0 7 (97240534856990) true).map Grid.toRows)
private def box30328_30_gram146_right : Option (Grid 12) := box30328_30_gram146_rightRows.map Grid.ofRows
private theorem box30328_30_gram146_right_eq : splitChild? row30328Orientation.signs box30328_30_gram146_run0 0 0 0 7 (97240534856990) true = box30328_30_gram146_right := by decide +kernel

private def box30328_30_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram146_left.bind (run row30328Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30328_30_gram147_run0 : Option (Grid 12) := box30328_30_gram147_run0Rows.map Grid.ofRows
private theorem box30328_30_gram147_run0_eq : (box30328_30_gram146_left.bind (run row30328Orientation.signs 1 0xb0a7)) = box30328_30_gram147_run0 := by decide +kernel

private theorem box30328_30_gram147_run : box30328_30_gram146_left.bind (run row30328Orientation.signs 1 0xb0a7) = box30328_30_gram147_run0 :=
  box30328_30_gram147_run0_eq

private def box30328_30_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram147_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram147_left : Option (Grid 12) := box30328_30_gram147_leftRows.map Grid.ofRows
private theorem box30328_30_gram147_left_eq : splitChild? row30328Orientation.signs box30328_30_gram147_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram147_left := by decide +kernel

private def box30328_30_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram147_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram147_right : Option (Grid 12) := box30328_30_gram147_rightRows.map Grid.ofRows
private theorem box30328_30_gram147_right_eq : splitChild? row30328Orientation.signs box30328_30_gram147_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram147_right := by decide +kernel

private def box30328_30_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram147_left.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072))).map Grid.toRows)
private def box30328_30_gram148_run0 : Option (Grid 12) := box30328_30_gram148_run0Rows.map Grid.ofRows
private theorem box30328_30_gram148_run0_eq : (box30328_30_gram147_left.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072)) = box30328_30_gram148_run0 := by decide +kernel

private theorem box30328_30_gram148_run : box30328_30_gram147_left.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072) = box30328_30_gram148_run0 :=
  box30328_30_gram148_run0_eq

def box30328_30_gram148 : Tree 12 := .close 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072
private theorem box30328_30_gram148_checked : box30328_30_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram147_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram148_run (by decide +kernel)

private def box30328_30_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram147_right.bind (run row30328Orientation.signs 5 0xba50a0b7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_30_gram149_run0 : Option (Grid 12) := box30328_30_gram149_run0Rows.map Grid.ofRows
private theorem box30328_30_gram149_run0_eq : (box30328_30_gram147_right.bind (run row30328Orientation.signs 5 0xba50a0b7b0a7a0b5ba75)) = box30328_30_gram149_run0 := by decide +kernel

private theorem box30328_30_gram149_run : box30328_30_gram147_right.bind (run row30328Orientation.signs 5 0xba50a0b7b0a7a0b5ba75) = box30328_30_gram149_run0 :=
  box30328_30_gram149_run0_eq

def box30328_30_gram149 : Tree 12 := .close 5 0xba50a0b7b0a7a0b5ba75
private theorem box30328_30_gram149_checked : box30328_30_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram147_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram149_run (by decide +kernel)

def box30328_30_gram147 : Tree 12 := .split 1 0xb0a7 5 7 (-150019060492472) box30328_30_gram148 box30328_30_gram149
private theorem box30328_30_gram147_checked : box30328_30_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram146_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram147_run box30328_30_gram147_left_eq box30328_30_gram147_right_eq box30328_30_gram148_checked box30328_30_gram149_checked

private def box30328_30_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram146_right.bind (run row30328Orientation.signs 6 0xa672a072712072a6a6727230))).map Grid.toRows)
private def box30328_30_gram150_run0 : Option (Grid 12) := box30328_30_gram150_run0Rows.map Grid.ofRows
private theorem box30328_30_gram150_run0_eq : (box30328_30_gram146_right.bind (run row30328Orientation.signs 6 0xa672a072712072a6a6727230)) = box30328_30_gram150_run0 := by decide +kernel

private theorem box30328_30_gram150_run : box30328_30_gram146_right.bind (run row30328Orientation.signs 6 0xa672a072712072a6a6727230) = box30328_30_gram150_run0 :=
  box30328_30_gram150_run0_eq

private def box30328_30_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram150_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram150_left : Option (Grid 12) := box30328_30_gram150_leftRows.map Grid.ofRows
private theorem box30328_30_gram150_left_eq : splitChild? row30328Orientation.signs box30328_30_gram150_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram150_left := by decide +kernel

private def box30328_30_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram150_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram150_right : Option (Grid 12) := box30328_30_gram150_rightRows.map Grid.ofRows
private theorem box30328_30_gram150_right_eq : splitChild? row30328Orientation.signs box30328_30_gram150_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram150_right := by decide +kernel

private def box30328_30_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram150_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75))).map Grid.toRows)
private def box30328_30_gram151_run0 : Option (Grid 12) := box30328_30_gram151_run0Rows.map Grid.ofRows
private theorem box30328_30_gram151_run0_eq : (box30328_30_gram150_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75)) = box30328_30_gram151_run0 := by decide +kernel

private theorem box30328_30_gram151_run : box30328_30_gram150_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75) = box30328_30_gram151_run0 :=
  box30328_30_gram151_run0_eq

private def box30328_30_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram151_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram151_left : Option (Grid 12) := box30328_30_gram151_leftRows.map Grid.ofRows
private theorem box30328_30_gram151_left_eq : splitChild? row30328Orientation.signs box30328_30_gram151_run0 0 0 0 7 (108467895340888) false = box30328_30_gram151_left := by decide +kernel

private def box30328_30_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram151_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram151_right : Option (Grid 12) := box30328_30_gram151_rightRows.map Grid.ofRows
private theorem box30328_30_gram151_right_eq : splitChild? row30328Orientation.signs box30328_30_gram151_run0 0 0 0 7 (108467895340888) true = box30328_30_gram151_right := by decide +kernel

private def box30328_30_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram151_left.bind (run row30328Orientation.signs 8 0x70525071725171507120721072a07120))).map Grid.toRows)
private def box30328_30_gram152_run0 : Option (Grid 12) := box30328_30_gram152_run0Rows.map Grid.ofRows
private theorem box30328_30_gram152_run0_eq : (box30328_30_gram151_left.bind (run row30328Orientation.signs 8 0x70525071725171507120721072a07120)) = box30328_30_gram152_run0 := by decide +kernel

private theorem box30328_30_gram152_run : box30328_30_gram151_left.bind (run row30328Orientation.signs 8 0x70525071725171507120721072a07120) = box30328_30_gram152_run0 :=
  box30328_30_gram152_run0_eq

def box30328_30_gram152 : Tree 12 := .close 8 0x70525071725171507120721072a07120
private theorem box30328_30_gram152_checked : box30328_30_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram151_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram152_run (by decide +kernel)

private def box30328_30_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram151_right.bind (run row30328Orientation.signs 9 0x50a7a075a0b7b0a5a07272a0a073a0727230))).map Grid.toRows)
private def box30328_30_gram153_run0 : Option (Grid 12) := box30328_30_gram153_run0Rows.map Grid.ofRows
private theorem box30328_30_gram153_run0_eq : (box30328_30_gram151_right.bind (run row30328Orientation.signs 9 0x50a7a075a0b7b0a5a07272a0a073a0727230)) = box30328_30_gram153_run0 := by decide +kernel

private theorem box30328_30_gram153_run : box30328_30_gram151_right.bind (run row30328Orientation.signs 9 0x50a7a075a0b7b0a5a07272a0a073a0727230) = box30328_30_gram153_run0 :=
  box30328_30_gram153_run0_eq

def box30328_30_gram153 : Tree 12 := .close 9 0x50a7a075a0b7b0a5a07272a0a073a0727230
private theorem box30328_30_gram153_checked : box30328_30_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram151_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram153_run (by decide +kernel)

def box30328_30_gram151 : Tree 12 := .split 4 0x71a5a051a1b5ba75 0 7 (108467895340888) box30328_30_gram152 box30328_30_gram153
private theorem box30328_30_gram151_checked : box30328_30_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram151_run box30328_30_gram151_left_eq box30328_30_gram151_right_eq box30328_30_gram152_checked box30328_30_gram153_checked

private def box30328_30_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram150_right.bind (run row30328Orientation.signs 11 0x7052725172507120721072b571a5a1b7b2a671a5ba75))).map Grid.toRows)
private def box30328_30_gram154_run0 : Option (Grid 12) := box30328_30_gram154_run0Rows.map Grid.ofRows
private theorem box30328_30_gram154_run0_eq : (box30328_30_gram150_right.bind (run row30328Orientation.signs 11 0x7052725172507120721072b571a5a1b7b2a671a5ba75)) = box30328_30_gram154_run0 := by decide +kernel

private theorem box30328_30_gram154_run : box30328_30_gram150_right.bind (run row30328Orientation.signs 11 0x7052725172507120721072b571a5a1b7b2a671a5ba75) = box30328_30_gram154_run0 :=
  box30328_30_gram154_run0_eq

def box30328_30_gram154 : Tree 12 := .close 11 0x7052725172507120721072b571a5a1b7b2a671a5ba75
private theorem box30328_30_gram154_checked : box30328_30_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram150_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram154_run (by decide +kernel)

def box30328_30_gram150 : Tree 12 := .split 6 0xa672a072712072a6a6727230 5 7 (-150019060492472) box30328_30_gram151 box30328_30_gram154
private theorem box30328_30_gram150_checked : box30328_30_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram146_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram150_run box30328_30_gram150_left_eq box30328_30_gram150_right_eq box30328_30_gram151_checked box30328_30_gram154_checked

def box30328_30_gram146 : Tree 12 := .split 3 0xa052b0512150 0 7 (97240534856990) box30328_30_gram147 box30328_30_gram150
private theorem box30328_30_gram146_checked : box30328_30_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram145_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram146_run box30328_30_gram146_left_eq box30328_30_gram146_right_eq box30328_30_gram147_checked box30328_30_gram150_checked

private def box30328_30_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram145_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_30_gram155_run0 : Option (Grid 12) := box30328_30_gram155_run0Rows.map Grid.ofRows
private theorem box30328_30_gram155_run0_eq : (box30328_30_gram145_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_30_gram155_run0 := by decide +kernel

private theorem box30328_30_gram155_run : box30328_30_gram145_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_30_gram155_run0 :=
  box30328_30_gram155_run0_eq

private def box30328_30_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram155_run0 0 0 0 7 (97240534856990) false).map Grid.toRows)
private def box30328_30_gram155_left : Option (Grid 12) := box30328_30_gram155_leftRows.map Grid.ofRows
private theorem box30328_30_gram155_left_eq : splitChild? row30328Orientation.signs box30328_30_gram155_run0 0 0 0 7 (97240534856990) false = box30328_30_gram155_left := by decide +kernel

private def box30328_30_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram155_run0 0 0 0 7 (97240534856990) true).map Grid.toRows)
private def box30328_30_gram155_right : Option (Grid 12) := box30328_30_gram155_rightRows.map Grid.ofRows
private theorem box30328_30_gram155_right_eq : splitChild? row30328Orientation.signs box30328_30_gram155_run0 0 0 0 7 (97240534856990) true = box30328_30_gram155_right := by decide +kernel

private theorem box30328_30_gram156_run : box30328_30_gram155_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram155_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram155_left

private def box30328_30_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram155_left 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram156_left : Option (Grid 12) := box30328_30_gram156_leftRows.map Grid.ofRows
private theorem box30328_30_gram156_left_eq : splitChild? row30328Orientation.signs box30328_30_gram155_left 0 0 5 7 (-150019060492472) false = box30328_30_gram156_left := by decide +kernel

private def box30328_30_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram155_left 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram156_right : Option (Grid 12) := box30328_30_gram156_rightRows.map Grid.ofRows
private theorem box30328_30_gram156_right_eq : splitChild? row30328Orientation.signs box30328_30_gram155_left 0 0 5 7 (-150019060492472) true = box30328_30_gram156_right := by decide +kernel

private def box30328_30_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram156_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_30_gram157_run0 : Option (Grid 12) := box30328_30_gram157_run0Rows.map Grid.ofRows
private theorem box30328_30_gram157_run0_eq : (box30328_30_gram156_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75)) = box30328_30_gram157_run0 := by decide +kernel

private theorem box30328_30_gram157_run : box30328_30_gram156_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75) = box30328_30_gram157_run0 :=
  box30328_30_gram157_run0_eq

def box30328_30_gram157 : Tree 12 := .close 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75
private theorem box30328_30_gram157_checked : box30328_30_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram156_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram157_run (by decide +kernel)

private def box30328_30_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram156_right.bind (run row30328Orientation.signs 8 0xb0a7a0b6b0756075b05265a7b2a6ba75))).map Grid.toRows)
private def box30328_30_gram158_run0 : Option (Grid 12) := box30328_30_gram158_run0Rows.map Grid.ofRows
private theorem box30328_30_gram158_run0_eq : (box30328_30_gram156_right.bind (run row30328Orientation.signs 8 0xb0a7a0b6b0756075b05265a7b2a6ba75)) = box30328_30_gram158_run0 := by decide +kernel

private theorem box30328_30_gram158_run : box30328_30_gram156_right.bind (run row30328Orientation.signs 8 0xb0a7a0b6b0756075b05265a7b2a6ba75) = box30328_30_gram158_run0 :=
  box30328_30_gram158_run0_eq

def box30328_30_gram158 : Tree 12 := .close 8 0xb0a7a0b6b0756075b05265a7b2a6ba75
private theorem box30328_30_gram158_checked : box30328_30_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram156_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram158_run (by decide +kernel)

def box30328_30_gram156 : Tree 12 := .split 0 0x0 5 7 (-150019060492472) box30328_30_gram157 box30328_30_gram158
private theorem box30328_30_gram156_checked : box30328_30_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram155_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram156_run box30328_30_gram156_left_eq box30328_30_gram156_right_eq box30328_30_gram157_checked box30328_30_gram158_checked

private def box30328_30_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram155_right.bind (run row30328Orientation.signs 3 0xa07271207230))).map Grid.toRows)
private def box30328_30_gram159_run0 : Option (Grid 12) := box30328_30_gram159_run0Rows.map Grid.ofRows
private theorem box30328_30_gram159_run0_eq : (box30328_30_gram155_right.bind (run row30328Orientation.signs 3 0xa07271207230)) = box30328_30_gram159_run0 := by decide +kernel

private theorem box30328_30_gram159_run : box30328_30_gram155_right.bind (run row30328Orientation.signs 3 0xa07271207230) = box30328_30_gram159_run0 :=
  box30328_30_gram159_run0_eq

private def box30328_30_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram159_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram159_left : Option (Grid 12) := box30328_30_gram159_leftRows.map Grid.ofRows
private theorem box30328_30_gram159_left_eq : splitChild? row30328Orientation.signs box30328_30_gram159_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram159_left := by decide +kernel

private def box30328_30_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram159_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram159_right : Option (Grid 12) := box30328_30_gram159_rightRows.map Grid.ofRows
private theorem box30328_30_gram159_right_eq : splitChild? row30328Orientation.signs box30328_30_gram159_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram159_right := by decide +kernel

private def box30328_30_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram159_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram160_run0 : Option (Grid 12) := box30328_30_gram160_run0Rows.map Grid.ofRows
private theorem box30328_30_gram160_run0_eq : (box30328_30_gram159_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_30_gram160_run0 := by decide +kernel

private theorem box30328_30_gram160_run : box30328_30_gram159_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_30_gram160_run0 :=
  box30328_30_gram160_run0_eq

private def box30328_30_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram160_run0 0 0 0 5 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram160_left : Option (Grid 12) := box30328_30_gram160_leftRows.map Grid.ofRows
private theorem box30328_30_gram160_left_eq : splitChild? row30328Orientation.signs box30328_30_gram160_run0 0 0 0 5 (108467895340888) false = box30328_30_gram160_left := by decide +kernel

private def box30328_30_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram160_run0 0 0 0 5 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram160_right : Option (Grid 12) := box30328_30_gram160_rightRows.map Grid.ofRows
private theorem box30328_30_gram160_right_eq : splitChild? row30328Orientation.signs box30328_30_gram160_run0 0 0 0 5 (108467895340888) true = box30328_30_gram160_right := by decide +kernel

private def box30328_30_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram160_left.bind (run row30328Orientation.signs 24 0x71a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b7712072a0a0b7b052a0512150))).map Grid.toRows)
private def box30328_30_gram161_run0 : Option (Grid 12) := box30328_30_gram161_run0Rows.map Grid.ofRows
private theorem box30328_30_gram161_run0_eq : (box30328_30_gram160_left.bind (run row30328Orientation.signs 24 0x71a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b7712072a0a0b7b052a0512150)) = box30328_30_gram161_run0 := by decide +kernel

private theorem box30328_30_gram161_run : box30328_30_gram160_left.bind (run row30328Orientation.signs 24 0x71a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b7712072a0a0b7b052a0512150) = box30328_30_gram161_run0 :=
  box30328_30_gram161_run0_eq

private def box30328_30_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram161_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram161_left : Option (Grid 12) := box30328_30_gram161_leftRows.map Grid.ofRows
private theorem box30328_30_gram161_left_eq : splitChild? row30328Orientation.signs box30328_30_gram161_run0 0 0 0 7 (108467895340888) false = box30328_30_gram161_left := by decide +kernel

private def box30328_30_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram161_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram161_right : Option (Grid 12) := box30328_30_gram161_rightRows.map Grid.ofRows
private theorem box30328_30_gram161_right_eq : splitChild? row30328Orientation.signs box30328_30_gram161_run0 0 0 0 7 (108467895340888) true = box30328_30_gram161_right := by decide +kernel

private def box30328_30_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram161_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_30_gram162_run0 : Option (Grid 12) := box30328_30_gram162_run0Rows.map Grid.ofRows
private theorem box30328_30_gram162_run0_eq : (box30328_30_gram161_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_30_gram162_run0 := by decide +kernel

private theorem box30328_30_gram162_run : box30328_30_gram161_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_30_gram162_run0 :=
  box30328_30_gram162_run0_eq

def box30328_30_gram162 : Tree 12 := .close 3 0x517071507120
private theorem box30328_30_gram162_checked : box30328_30_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram161_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram162_run (by decide +kernel)

private def box30328_30_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram161_right.bind (run row30328Orientation.signs 14 0xa075a07250717251a0517150a120712071a5a172a072723071207210))).map Grid.toRows)
private def box30328_30_gram163_run0 : Option (Grid 12) := box30328_30_gram163_run0Rows.map Grid.ofRows
private theorem box30328_30_gram163_run0_eq : (box30328_30_gram161_right.bind (run row30328Orientation.signs 14 0xa075a07250717251a0517150a120712071a5a172a072723071207210)) = box30328_30_gram163_run0 := by decide +kernel

private theorem box30328_30_gram163_run : box30328_30_gram161_right.bind (run row30328Orientation.signs 14 0xa075a07250717251a0517150a120712071a5a172a072723071207210) = box30328_30_gram163_run0 :=
  box30328_30_gram163_run0_eq

def box30328_30_gram163 : Tree 12 := .close 14 0xa075a07250717251a0517150a120712071a5a172a072723071207210
private theorem box30328_30_gram163_checked : box30328_30_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram161_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram163_run (by decide +kernel)

def box30328_30_gram161 : Tree 12 := .split 24 0x71a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b7712072a0a0b7b052a0512150 0 7 (108467895340888) box30328_30_gram162 box30328_30_gram163
private theorem box30328_30_gram161_checked : box30328_30_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram160_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram161_run box30328_30_gram161_left_eq box30328_30_gram161_right_eq box30328_30_gram162_checked box30328_30_gram163_checked

private def box30328_30_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram160_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_30_gram164_run0 : Option (Grid 12) := box30328_30_gram164_run0Rows.map Grid.ofRows
private theorem box30328_30_gram164_run0_eq : (box30328_30_gram160_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_30_gram164_run0 := by decide +kernel

private theorem box30328_30_gram164_run : box30328_30_gram160_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_30_gram164_run0 :=
  box30328_30_gram164_run0_eq

private def box30328_30_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram164_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram164_left : Option (Grid 12) := box30328_30_gram164_leftRows.map Grid.ofRows
private theorem box30328_30_gram164_left_eq : splitChild? row30328Orientation.signs box30328_30_gram164_run0 0 0 0 7 (108467895340888) false = box30328_30_gram164_left := by decide +kernel

private def box30328_30_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram164_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram164_right : Option (Grid 12) := box30328_30_gram164_rightRows.map Grid.ofRows
private theorem box30328_30_gram164_right_eq : splitChild? row30328Orientation.signs box30328_30_gram164_run0 0 0 0 7 (108467895340888) true = box30328_30_gram164_right := by decide +kernel

private def box30328_30_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram164_left.bind (run row30328Orientation.signs 4 0x71a5a17571507120))).map Grid.toRows)
private def box30328_30_gram165_run0 : Option (Grid 12) := box30328_30_gram165_run0Rows.map Grid.ofRows
private theorem box30328_30_gram165_run0_eq : (box30328_30_gram164_left.bind (run row30328Orientation.signs 4 0x71a5a17571507120)) = box30328_30_gram165_run0 := by decide +kernel

private theorem box30328_30_gram165_run : box30328_30_gram164_left.bind (run row30328Orientation.signs 4 0x71a5a17571507120) = box30328_30_gram165_run0 :=
  box30328_30_gram165_run0_eq

def box30328_30_gram165 : Tree 12 := .close 4 0x71a5a17571507120
private theorem box30328_30_gram165_checked : box30328_30_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram164_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram165_run (by decide +kernel)

private def box30328_30_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram164_right.bind (run row30328Orientation.signs 32 0x62b5b2656583b2738653725363a26372725165b053708650715071305320321053b7b07380738753a253a37231705320b310321053b731b7b07365726072b3a07210b0a7b1a571a5a175a372a072b052b271a05132707210a1b771a5a17272a07120a073a07272507230))).map Grid.toRows)
private def box30328_30_gram166_run0 : Option (Grid 12) := box30328_30_gram166_run0Rows.map Grid.ofRows
private theorem box30328_30_gram166_run0_eq : (box30328_30_gram164_right.bind (run row30328Orientation.signs 32 0x62b5b2656583b2738653725363a26372725165b053708650715071305320321053b7b07380738753a253a37231705320b310321053b731b7b07365726072b3a07210b0a7b1a571a5a175a372a072b052b271a05132707210a1b771a5a17272a07120a073a07272507230)) = box30328_30_gram166_run0 := by decide +kernel

private def box30328_30_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram166_run0.bind (run row30328Orientation.signs 21 0x62b5b2656583b2738653725363a26372725165b053708650715071305320321053b7b07380738753a253))).map Grid.toRows)
private def box30328_30_gram166_run32 : Option (Grid 12) := box30328_30_gram166_run32Rows.map Grid.ofRows
private theorem box30328_30_gram166_run32_eq : (box30328_30_gram166_run0.bind (run row30328Orientation.signs 21 0x62b5b2656583b2738653725363a26372725165b053708650715071305320321053b7b07380738753a253)) = box30328_30_gram166_run32 := by decide +kernel

private theorem box30328_30_gram166_run : box30328_30_gram164_right.bind (run row30328Orientation.signs 53 0x62b5b2656583b2738653725363a26372725165b053708650715071305320321053b7b07380738753a253a37231705320b310321053b731b7b07365726072b3a07210b0a7b1a571a5a175a372a072b052b271a05132707210a1b771a5a17272a07120a073a07272507230) = box30328_30_gram166_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x62b5b2656583b2738653725363a26372725165b053708650715071305320321053b7b07380738753a253a37231705320b310321053b731b7b07365726072b3a07210b0a7b1a571a5a175a372a072b052b271a05132707210a1b771a5a17272a07120a073a07272507230 box30328_30_gram166_run0_eq (box30328_30_gram166_run32_eq)

def box30328_30_gram166 : Tree 12 := .close 53 0x62b5b2656583b2738653725363a26372725165b053708650715071305320321053b7b07380738753a253a37231705320b310321053b731b7b07365726072b3a07210b0a7b1a571a5a175a372a072b052b271a05132707210a1b771a5a17272a07120a073a07272507230
private theorem box30328_30_gram166_checked : box30328_30_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram164_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram166_run (by decide +kernel)

def box30328_30_gram164 : Tree 12 := .split 2 0x31202150 0 7 (108467895340888) box30328_30_gram165 box30328_30_gram166
private theorem box30328_30_gram164_checked : box30328_30_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram160_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram164_run box30328_30_gram164_left_eq box30328_30_gram164_right_eq box30328_30_gram165_checked box30328_30_gram166_checked

def box30328_30_gram160 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (108467895340888) box30328_30_gram161 box30328_30_gram164
private theorem box30328_30_gram160_checked : box30328_30_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram159_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram160_run box30328_30_gram160_left_eq box30328_30_gram160_right_eq box30328_30_gram161_checked box30328_30_gram164_checked

private def box30328_30_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram159_right.bind (run row30328Orientation.signs 14 0xa07575b0a0b7b0a7a0b5b052b210b0a7b052a051a1b7b2a571a5ba75))).map Grid.toRows)
private def box30328_30_gram167_run0 : Option (Grid 12) := box30328_30_gram167_run0Rows.map Grid.ofRows
private theorem box30328_30_gram167_run0_eq : (box30328_30_gram159_right.bind (run row30328Orientation.signs 14 0xa07575b0a0b7b0a7a0b5b052b210b0a7b052a051a1b7b2a571a5ba75)) = box30328_30_gram167_run0 := by decide +kernel

private theorem box30328_30_gram167_run : box30328_30_gram159_right.bind (run row30328Orientation.signs 14 0xa07575b0a0b7b0a7a0b5b052b210b0a7b052a051a1b7b2a571a5ba75) = box30328_30_gram167_run0 :=
  box30328_30_gram167_run0_eq

def box30328_30_gram167 : Tree 12 := .close 14 0xa07575b0a0b7b0a7a0b5b052b210b0a7b052a051a1b7b2a571a5ba75
private theorem box30328_30_gram167_checked : box30328_30_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram159_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram167_run (by decide +kernel)

def box30328_30_gram159 : Tree 12 := .split 3 0xa07271207230 5 7 (-150019060492472) box30328_30_gram160 box30328_30_gram167
private theorem box30328_30_gram159_checked : box30328_30_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram159_run box30328_30_gram159_left_eq box30328_30_gram159_right_eq box30328_30_gram160_checked box30328_30_gram167_checked

def box30328_30_gram155 : Tree 12 := .split 1 0x2150 0 7 (97240534856990) box30328_30_gram156 box30328_30_gram159
private theorem box30328_30_gram155_checked : box30328_30_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram145_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram155_run box30328_30_gram155_left_eq box30328_30_gram155_right_eq box30328_30_gram156_checked box30328_30_gram159_checked

def box30328_30_gram145 : Tree 12 := .split 2 0xa1b5ba75 0 5 (97240534856990) box30328_30_gram146 box30328_30_gram155
theorem box30328_30_gram145_checked : box30328_30_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram25_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram145_run box30328_30_gram145_left_eq box30328_30_gram145_right_eq box30328_30_gram146_checked box30328_30_gram155_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
