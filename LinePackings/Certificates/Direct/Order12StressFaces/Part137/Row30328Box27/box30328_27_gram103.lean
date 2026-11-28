module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram21_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_27_gram103_run0 : Option (Grid 12) := box30328_27_gram103_run0Rows.map Grid.ofRows
private theorem box30328_27_gram103_run0_eq : (box30328_27_gram21_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_27_gram103_run0 := by decide +kernel

private theorem box30328_27_gram103_run : box30328_27_gram21_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_27_gram103_run0 :=
  box30328_27_gram103_run0_eq

private def box30328_27_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram103_run0 0 0 0 5 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram103_left : Option (Grid 12) := box30328_27_gram103_leftRows.map Grid.ofRows
private theorem box30328_27_gram103_left_eq : splitChild? row30328Orientation.signs box30328_27_gram103_run0 0 0 0 5 (96003797649717) false = box30328_27_gram103_left := by decide +kernel

private def box30328_27_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram103_run0 0 0 0 5 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram103_right : Option (Grid 12) := box30328_27_gram103_rightRows.map Grid.ofRows
private theorem box30328_27_gram103_right_eq : splitChild? row30328Orientation.signs box30328_27_gram103_run0 0 0 0 5 (96003797649717) true = box30328_27_gram103_right := by decide +kernel

private def box30328_27_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram103_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_27_gram104_run0 : Option (Grid 12) := box30328_27_gram104_run0Rows.map Grid.ofRows
private theorem box30328_27_gram104_run0_eq : (box30328_27_gram103_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_27_gram104_run0 := by decide +kernel

private theorem box30328_27_gram104_run : box30328_27_gram103_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_27_gram104_run0 :=
  box30328_27_gram104_run0_eq

private def box30328_27_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram104_run0 0 0 0 7 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram104_left : Option (Grid 12) := box30328_27_gram104_leftRows.map Grid.ofRows
private theorem box30328_27_gram104_left_eq : splitChild? row30328Orientation.signs box30328_27_gram104_run0 0 0 0 7 (96003797649717) false = box30328_27_gram104_left := by decide +kernel

private def box30328_27_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram104_run0 0 0 0 7 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram104_right : Option (Grid 12) := box30328_27_gram104_rightRows.map Grid.ofRows
private theorem box30328_27_gram104_right_eq : splitChild? row30328Orientation.signs box30328_27_gram104_run0 0 0 0 7 (96003797649717) true = box30328_27_gram104_right := by decide +kernel

private def box30328_27_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram104_left.bind (run row30328Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30328_27_gram105_run0 : Option (Grid 12) := box30328_27_gram105_run0Rows.map Grid.ofRows
private theorem box30328_27_gram105_run0_eq : (box30328_27_gram104_left.bind (run row30328Orientation.signs 1 0xb0a7)) = box30328_27_gram105_run0 := by decide +kernel

private theorem box30328_27_gram105_run : box30328_27_gram104_left.bind (run row30328Orientation.signs 1 0xb0a7) = box30328_27_gram105_run0 :=
  box30328_27_gram105_run0_eq

private def box30328_27_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram105_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram105_left : Option (Grid 12) := box30328_27_gram105_leftRows.map Grid.ofRows
private theorem box30328_27_gram105_left_eq : splitChild? row30328Orientation.signs box30328_27_gram105_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram105_left := by decide +kernel

private def box30328_27_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram105_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram105_right : Option (Grid 12) := box30328_27_gram105_rightRows.map Grid.ofRows
private theorem box30328_27_gram105_right_eq : splitChild? row30328Orientation.signs box30328_27_gram105_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram105_right := by decide +kernel

private def box30328_27_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram105_left.bind (run row30328Orientation.signs 8 0xa075a051a120a0b7b0a7ba75a07272a0))).map Grid.toRows)
private def box30328_27_gram106_run0 : Option (Grid 12) := box30328_27_gram106_run0Rows.map Grid.ofRows
private theorem box30328_27_gram106_run0_eq : (box30328_27_gram105_left.bind (run row30328Orientation.signs 8 0xa075a051a120a0b7b0a7ba75a07272a0)) = box30328_27_gram106_run0 := by decide +kernel

private theorem box30328_27_gram106_run : box30328_27_gram105_left.bind (run row30328Orientation.signs 8 0xa075a051a120a0b7b0a7ba75a07272a0) = box30328_27_gram106_run0 :=
  box30328_27_gram106_run0_eq

def box30328_27_gram106 : Tree 12 := .close 8 0xa075a051a120a0b7b0a7ba75a07272a0
private theorem box30328_27_gram106_checked : box30328_27_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram105_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram106_run (by decide +kernel)

private def box30328_27_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram105_right.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_27_gram107_run0 : Option (Grid 12) := box30328_27_gram107_run0Rows.map Grid.ofRows
private theorem box30328_27_gram107_run0_eq : (box30328_27_gram105_right.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5ba75)) = box30328_27_gram107_run0 := by decide +kernel

private theorem box30328_27_gram107_run : box30328_27_gram105_right.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5ba75) = box30328_27_gram107_run0 :=
  box30328_27_gram107_run0_eq

def box30328_27_gram107 : Tree 12 := .close 4 0x50b7b0a7a0b5ba75
private theorem box30328_27_gram107_checked : box30328_27_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram105_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram107_run (by decide +kernel)

def box30328_27_gram105 : Tree 12 := .split 1 0xb0a7 5 7 (-148230337958779) box30328_27_gram106 box30328_27_gram107
private theorem box30328_27_gram105_checked : box30328_27_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram104_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram105_run box30328_27_gram105_left_eq box30328_27_gram105_right_eq box30328_27_gram106_checked box30328_27_gram107_checked

private def box30328_27_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram104_right.bind (run row30328Orientation.signs 5 0x7120a073a07272507230))).map Grid.toRows)
private def box30328_27_gram108_run0 : Option (Grid 12) := box30328_27_gram108_run0Rows.map Grid.ofRows
private theorem box30328_27_gram108_run0_eq : (box30328_27_gram104_right.bind (run row30328Orientation.signs 5 0x7120a073a07272507230)) = box30328_27_gram108_run0 := by decide +kernel

private theorem box30328_27_gram108_run : box30328_27_gram104_right.bind (run row30328Orientation.signs 5 0x7120a073a07272507230) = box30328_27_gram108_run0 :=
  box30328_27_gram108_run0_eq

private def box30328_27_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram108_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram108_left : Option (Grid 12) := box30328_27_gram108_leftRows.map Grid.ofRows
private theorem box30328_27_gram108_left_eq : splitChild? row30328Orientation.signs box30328_27_gram108_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram108_left := by decide +kernel

private def box30328_27_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram108_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram108_right : Option (Grid 12) := box30328_27_gram108_rightRows.map Grid.ofRows
private theorem box30328_27_gram108_right_eq : splitChild? row30328Orientation.signs box30328_27_gram108_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram108_right := by decide +kernel

private def box30328_27_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram108_left.bind (run row30328Orientation.signs 26 0xb0a7a051a1b7712072a0a07272a0a072a05172a0a1b7a072712072a0a051a1b7712072a0a0b7b0a771a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram109_run0 : Option (Grid 12) := box30328_27_gram109_run0Rows.map Grid.ofRows
private theorem box30328_27_gram109_run0_eq : (box30328_27_gram108_left.bind (run row30328Orientation.signs 26 0xb0a7a051a1b7712072a0a07272a0a072a05172a0a1b7a072712072a0a051a1b7712072a0a0b7b0a771a5b052a051a1b5b2a5ba75)) = box30328_27_gram109_run0 := by decide +kernel

private theorem box30328_27_gram109_run : box30328_27_gram108_left.bind (run row30328Orientation.signs 26 0xb0a7a051a1b7712072a0a07272a0a072a05172a0a1b7a072712072a0a051a1b7712072a0a0b7b0a771a5b052a051a1b5b2a5ba75) = box30328_27_gram109_run0 :=
  box30328_27_gram109_run0_eq

private def box30328_27_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram109_run0 0 0 0 5 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram109_left : Option (Grid 12) := box30328_27_gram109_leftRows.map Grid.ofRows
private theorem box30328_27_gram109_left_eq : splitChild? row30328Orientation.signs box30328_27_gram109_run0 0 0 0 5 (84708178831131) false = box30328_27_gram109_left := by decide +kernel

private def box30328_27_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram109_run0 0 0 0 5 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram109_right : Option (Grid 12) := box30328_27_gram109_rightRows.map Grid.ofRows
private theorem box30328_27_gram109_right_eq : splitChild? row30328Orientation.signs box30328_27_gram109_run0 0 0 0 5 (84708178831131) true = box30328_27_gram109_right := by decide +kernel

private def box30328_27_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram109_left.bind (run row30328Orientation.signs 6 0xb0a5b075a0b7b0a7a0b5b051))).map Grid.toRows)
private def box30328_27_gram110_run0 : Option (Grid 12) := box30328_27_gram110_run0Rows.map Grid.ofRows
private theorem box30328_27_gram110_run0_eq : (box30328_27_gram109_left.bind (run row30328Orientation.signs 6 0xb0a5b075a0b7b0a7a0b5b051)) = box30328_27_gram110_run0 := by decide +kernel

private theorem box30328_27_gram110_run : box30328_27_gram109_left.bind (run row30328Orientation.signs 6 0xb0a5b075a0b7b0a7a0b5b051) = box30328_27_gram110_run0 :=
  box30328_27_gram110_run0_eq

def box30328_27_gram110 : Tree 12 := .close 6 0xb0a5b075a0b7b0a7a0b5b051
private theorem box30328_27_gram110_checked : box30328_27_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram110_run (by decide +kernel)

private def box30328_27_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram109_right.bind (run row30328Orientation.signs 9 0x70a5a075a072a051a1b77120721071a52150))).map Grid.toRows)
private def box30328_27_gram111_run0 : Option (Grid 12) := box30328_27_gram111_run0Rows.map Grid.ofRows
private theorem box30328_27_gram111_run0_eq : (box30328_27_gram109_right.bind (run row30328Orientation.signs 9 0x70a5a075a072a051a1b77120721071a52150)) = box30328_27_gram111_run0 := by decide +kernel

private theorem box30328_27_gram111_run : box30328_27_gram109_right.bind (run row30328Orientation.signs 9 0x70a5a075a072a051a1b77120721071a52150) = box30328_27_gram111_run0 :=
  box30328_27_gram111_run0_eq

def box30328_27_gram111 : Tree 12 := .close 9 0x70a5a075a072a051a1b77120721071a52150
private theorem box30328_27_gram111_checked : box30328_27_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram109_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram111_run (by decide +kernel)

def box30328_27_gram109 : Tree 12 := .split 26 0xb0a7a051a1b7712072a0a07272a0a072a05172a0a1b7a072712072a0a051a1b7712072a0a0b7b0a771a5b052a051a1b5b2a5ba75 0 5 (84708178831131) box30328_27_gram110 box30328_27_gram111
private theorem box30328_27_gram109_checked : box30328_27_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram108_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram109_run box30328_27_gram109_left_eq box30328_27_gram109_right_eq box30328_27_gram110_checked box30328_27_gram111_checked

private def box30328_27_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram108_right.bind (run row30328Orientation.signs 13 0x7150712050b7b0a7a0b571a5b0a572a0a1b7a0b7b0a771a5ba75))).map Grid.toRows)
private def box30328_27_gram112_run0 : Option (Grid 12) := box30328_27_gram112_run0Rows.map Grid.ofRows
private theorem box30328_27_gram112_run0_eq : (box30328_27_gram108_right.bind (run row30328Orientation.signs 13 0x7150712050b7b0a7a0b571a5b0a572a0a1b7a0b7b0a771a5ba75)) = box30328_27_gram112_run0 := by decide +kernel

private theorem box30328_27_gram112_run : box30328_27_gram108_right.bind (run row30328Orientation.signs 13 0x7150712050b7b0a7a0b571a5b0a572a0a1b7a0b7b0a771a5ba75) = box30328_27_gram112_run0 :=
  box30328_27_gram112_run0_eq

def box30328_27_gram112 : Tree 12 := .close 13 0x7150712050b7b0a7a0b571a5b0a572a0a1b7a0b7b0a771a5ba75
private theorem box30328_27_gram112_checked : box30328_27_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram108_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram112_run (by decide +kernel)

def box30328_27_gram108 : Tree 12 := .split 5 0x7120a073a07272507230 5 7 (-148230337958779) box30328_27_gram109 box30328_27_gram112
private theorem box30328_27_gram108_checked : box30328_27_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram104_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram108_run box30328_27_gram108_left_eq box30328_27_gram108_right_eq box30328_27_gram109_checked box30328_27_gram112_checked

def box30328_27_gram104 : Tree 12 := .split 3 0xa052b0512150 0 7 (96003797649717) box30328_27_gram105 box30328_27_gram108
private theorem box30328_27_gram104_checked : box30328_27_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram103_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram104_run box30328_27_gram104_left_eq box30328_27_gram104_right_eq box30328_27_gram105_checked box30328_27_gram108_checked

private def box30328_27_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram103_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_27_gram113_run0 : Option (Grid 12) := box30328_27_gram113_run0Rows.map Grid.ofRows
private theorem box30328_27_gram113_run0_eq : (box30328_27_gram103_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram113_run0 := by decide +kernel

private theorem box30328_27_gram113_run : box30328_27_gram103_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram113_run0 :=
  box30328_27_gram113_run0_eq

private def box30328_27_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram113_run0 0 0 0 7 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram113_left : Option (Grid 12) := box30328_27_gram113_leftRows.map Grid.ofRows
private theorem box30328_27_gram113_left_eq : splitChild? row30328Orientation.signs box30328_27_gram113_run0 0 0 0 7 (96003797649717) false = box30328_27_gram113_left := by decide +kernel

private def box30328_27_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram113_run0 0 0 0 7 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram113_right : Option (Grid 12) := box30328_27_gram113_rightRows.map Grid.ofRows
private theorem box30328_27_gram113_right_eq : splitChild? row30328Orientation.signs box30328_27_gram113_run0 0 0 0 7 (96003797649717) true = box30328_27_gram113_right := by decide +kernel

private def box30328_27_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram113_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_27_gram114_run0 : Option (Grid 12) := box30328_27_gram114_run0Rows.map Grid.ofRows
private theorem box30328_27_gram114_run0_eq : (box30328_27_gram113_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_27_gram114_run0 := by decide +kernel

private theorem box30328_27_gram114_run : box30328_27_gram113_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_27_gram114_run0 :=
  box30328_27_gram114_run0_eq

private def box30328_27_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram114_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram114_left : Option (Grid 12) := box30328_27_gram114_leftRows.map Grid.ofRows
private theorem box30328_27_gram114_left_eq : splitChild? row30328Orientation.signs box30328_27_gram114_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram114_left := by decide +kernel

private def box30328_27_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram114_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram114_right : Option (Grid 12) := box30328_27_gram114_rightRows.map Grid.ofRows
private theorem box30328_27_gram114_right_eq : splitChild? row30328Orientation.signs box30328_27_gram114_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram114_right := by decide +kernel

private def box30328_27_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram114_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_27_gram115_run0 : Option (Grid 12) := box30328_27_gram115_run0Rows.map Grid.ofRows
private theorem box30328_27_gram115_run0_eq : (box30328_27_gram114_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75)) = box30328_27_gram115_run0 := by decide +kernel

private theorem box30328_27_gram115_run : box30328_27_gram114_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75) = box30328_27_gram115_run0 :=
  box30328_27_gram115_run0_eq

def box30328_27_gram115 : Tree 12 := .close 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75
private theorem box30328_27_gram115_checked : box30328_27_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram114_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram115_run (by decide +kernel)

private def box30328_27_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram114_right.bind (run row30328Orientation.signs 13 0xa075a0727251a05171507120a1b772a6a6b572b5b2a571a5ba75))).map Grid.toRows)
private def box30328_27_gram116_run0 : Option (Grid 12) := box30328_27_gram116_run0Rows.map Grid.ofRows
private theorem box30328_27_gram116_run0_eq : (box30328_27_gram114_right.bind (run row30328Orientation.signs 13 0xa075a0727251a05171507120a1b772a6a6b572b5b2a571a5ba75)) = box30328_27_gram116_run0 := by decide +kernel

private theorem box30328_27_gram116_run : box30328_27_gram114_right.bind (run row30328Orientation.signs 13 0xa075a0727251a05171507120a1b772a6a6b572b5b2a571a5ba75) = box30328_27_gram116_run0 :=
  box30328_27_gram116_run0_eq

def box30328_27_gram116 : Tree 12 := .close 13 0xa075a0727251a05171507120a1b772a6a6b572b5b2a571a5ba75
private theorem box30328_27_gram116_checked : box30328_27_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram114_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram116_run (by decide +kernel)

def box30328_27_gram114 : Tree 12 := .split 1 0x7120 5 7 (-148230337958779) box30328_27_gram115 box30328_27_gram116
private theorem box30328_27_gram114_checked : box30328_27_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram114_run box30328_27_gram114_left_eq box30328_27_gram114_right_eq box30328_27_gram115_checked box30328_27_gram116_checked

private def box30328_27_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram113_right.bind (run row30328Orientation.signs 5 0xa072712072a6a6727230))).map Grid.toRows)
private def box30328_27_gram117_run0 : Option (Grid 12) := box30328_27_gram117_run0Rows.map Grid.ofRows
private theorem box30328_27_gram117_run0_eq : (box30328_27_gram113_right.bind (run row30328Orientation.signs 5 0xa072712072a6a6727230)) = box30328_27_gram117_run0 := by decide +kernel

private theorem box30328_27_gram117_run : box30328_27_gram113_right.bind (run row30328Orientation.signs 5 0xa072712072a6a6727230) = box30328_27_gram117_run0 :=
  box30328_27_gram117_run0_eq

private def box30328_27_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram117_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram117_left : Option (Grid 12) := box30328_27_gram117_leftRows.map Grid.ofRows
private theorem box30328_27_gram117_left_eq : splitChild? row30328Orientation.signs box30328_27_gram117_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram117_left := by decide +kernel

private def box30328_27_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram117_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram117_right : Option (Grid 12) := box30328_27_gram117_rightRows.map Grid.ofRows
private theorem box30328_27_gram117_right_eq : splitChild? row30328Orientation.signs box30328_27_gram117_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram117_right := by decide +kernel

private def box30328_27_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram117_left.bind (run row30328Orientation.signs 10 0x327072a0a0b7b0a771a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram118_run0 : Option (Grid 12) := box30328_27_gram118_run0Rows.map Grid.ofRows
private theorem box30328_27_gram118_run0_eq : (box30328_27_gram117_left.bind (run row30328Orientation.signs 10 0x327072a0a0b7b0a771a5b052a051a1b5b2a5ba75)) = box30328_27_gram118_run0 := by decide +kernel

private theorem box30328_27_gram118_run : box30328_27_gram117_left.bind (run row30328Orientation.signs 10 0x327072a0a0b7b0a771a5b052a051a1b5b2a5ba75) = box30328_27_gram118_run0 :=
  box30328_27_gram118_run0_eq

private def box30328_27_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram118_run0 0 0 0 5 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram118_left : Option (Grid 12) := box30328_27_gram118_leftRows.map Grid.ofRows
private theorem box30328_27_gram118_left_eq : splitChild? row30328Orientation.signs box30328_27_gram118_run0 0 0 0 5 (107299416468302) false = box30328_27_gram118_left := by decide +kernel

private def box30328_27_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram118_run0 0 0 0 5 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram118_right : Option (Grid 12) := box30328_27_gram118_rightRows.map Grid.ofRows
private theorem box30328_27_gram118_right_eq : splitChild? row30328Orientation.signs box30328_27_gram118_run0 0 0 0 5 (107299416468302) true = box30328_27_gram118_right := by decide +kernel

private def box30328_27_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram118_left.bind (run row30328Orientation.signs 22 0x70517521725071507120721072b571a5b275a1757120721072b571a5a1b7b2a77120721071a5a1b771202150))).map Grid.toRows)
private def box30328_27_gram119_run0 : Option (Grid 12) := box30328_27_gram119_run0Rows.map Grid.ofRows
private theorem box30328_27_gram119_run0_eq : (box30328_27_gram118_left.bind (run row30328Orientation.signs 22 0x70517521725071507120721072b571a5b275a1757120721072b571a5a1b7b2a77120721071a5a1b771202150)) = box30328_27_gram119_run0 := by decide +kernel

private theorem box30328_27_gram119_run : box30328_27_gram118_left.bind (run row30328Orientation.signs 22 0x70517521725071507120721072b571a5b275a1757120721072b571a5a1b7b2a77120721071a5a1b771202150) = box30328_27_gram119_run0 :=
  box30328_27_gram119_run0_eq

def box30328_27_gram119 : Tree 12 := .close 22 0x70517521725071507120721072b571a5b275a1757120721072b571a5a1b7b2a77120721071a5a1b771202150
private theorem box30328_27_gram119_checked : box30328_27_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram118_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram119_run (by decide +kernel)

private def box30328_27_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram118_right.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150))).map Grid.toRows)
private def box30328_27_gram120_run0 : Option (Grid 12) := box30328_27_gram120_run0Rows.map Grid.ofRows
private theorem box30328_27_gram120_run0_eq : (box30328_27_gram118_right.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150)) = box30328_27_gram120_run0 := by decide +kernel

private theorem box30328_27_gram120_run : box30328_27_gram118_right.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150) = box30328_27_gram120_run0 :=
  box30328_27_gram120_run0_eq

private def box30328_27_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram120_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram120_left : Option (Grid 12) := box30328_27_gram120_leftRows.map Grid.ofRows
private theorem box30328_27_gram120_left_eq : splitChild? row30328Orientation.signs box30328_27_gram120_run0 0 0 0 7 (107299416468302) false = box30328_27_gram120_left := by decide +kernel

private def box30328_27_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram120_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram120_right : Option (Grid 12) := box30328_27_gram120_rightRows.map Grid.ofRows
private theorem box30328_27_gram120_right_eq : splitChild? row30328Orientation.signs box30328_27_gram120_run0 0 0 0 7 (107299416468302) true = box30328_27_gram120_right := by decide +kernel

private def box30328_27_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram120_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_27_gram121_run0 : Option (Grid 12) := box30328_27_gram121_run0Rows.map Grid.ofRows
private theorem box30328_27_gram121_run0_eq : (box30328_27_gram120_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_27_gram121_run0 := by decide +kernel

private theorem box30328_27_gram121_run : box30328_27_gram120_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_27_gram121_run0 :=
  box30328_27_gram121_run0_eq

def box30328_27_gram121 : Tree 12 := .close 3 0x517071507120
private theorem box30328_27_gram121_checked : box30328_27_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram121_run (by decide +kernel)

private def box30328_27_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram120_right.bind (run row30328Orientation.signs 32 0x6583865365726372537276b172515370715071305310321031b76172b3a07210b0a7b1a571a5a175a372a072b052b271a0513270a1207120721071a5a172a0727230))).map Grid.toRows)
private def box30328_27_gram122_run0 : Option (Grid 12) := box30328_27_gram122_run0Rows.map Grid.ofRows
private theorem box30328_27_gram122_run0_eq : (box30328_27_gram120_right.bind (run row30328Orientation.signs 32 0x6583865365726372537276b172515370715071305310321031b76172b3a07210b0a7b1a571a5a175a372a072b052b271a0513270a1207120721071a5a172a0727230)) = box30328_27_gram122_run0 := by decide +kernel

private def box30328_27_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram122_run0.bind (run row30328Orientation.signs 1 0x6583))).map Grid.toRows)
private def box30328_27_gram122_run32 : Option (Grid 12) := box30328_27_gram122_run32Rows.map Grid.ofRows
private theorem box30328_27_gram122_run32_eq : (box30328_27_gram122_run0.bind (run row30328Orientation.signs 1 0x6583)) = box30328_27_gram122_run32 := by decide +kernel

private theorem box30328_27_gram122_run : box30328_27_gram120_right.bind (run row30328Orientation.signs 33 0x6583865365726372537276b172515370715071305310321031b76172b3a07210b0a7b1a571a5a175a372a072b052b271a0513270a1207120721071a5a172a0727230) = box30328_27_gram122_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x6583865365726372537276b172515370715071305310321031b76172b3a07210b0a7b1a571a5a175a372a072b052b271a0513270a1207120721071a5a172a0727230 box30328_27_gram122_run0_eq (box30328_27_gram122_run32_eq)

def box30328_27_gram122 : Tree 12 := .close 33 0x6583865365726372537276b172515370715071305310321031b76172b3a07210b0a7b1a571a5a175a372a072b052b271a0513270a1207120721071a5a172a0727230
private theorem box30328_27_gram122_checked : box30328_27_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram122_run (by decide +kernel)

def box30328_27_gram120 : Tree 12 := .split 6 0x721071a5a1b7712031202150 0 7 (107299416468302) box30328_27_gram121 box30328_27_gram122
private theorem box30328_27_gram120_checked : box30328_27_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram118_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram120_run box30328_27_gram120_left_eq box30328_27_gram120_right_eq box30328_27_gram121_checked box30328_27_gram122_checked

def box30328_27_gram118 : Tree 12 := .split 10 0x327072a0a0b7b0a771a5b052a051a1b5b2a5ba75 0 5 (107299416468302) box30328_27_gram119 box30328_27_gram120
private theorem box30328_27_gram118_checked : box30328_27_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram117_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram118_run box30328_27_gram118_left_eq box30328_27_gram118_right_eq box30328_27_gram119_checked box30328_27_gram120_checked

private def box30328_27_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram117_right.bind (run row30328Orientation.signs 9 0x70b5b075b052b210b0a7a051a1b771a5ba75))).map Grid.toRows)
private def box30328_27_gram123_run0 : Option (Grid 12) := box30328_27_gram123_run0Rows.map Grid.ofRows
private theorem box30328_27_gram123_run0_eq : (box30328_27_gram117_right.bind (run row30328Orientation.signs 9 0x70b5b075b052b210b0a7a051a1b771a5ba75)) = box30328_27_gram123_run0 := by decide +kernel

private theorem box30328_27_gram123_run : box30328_27_gram117_right.bind (run row30328Orientation.signs 9 0x70b5b075b052b210b0a7a051a1b771a5ba75) = box30328_27_gram123_run0 :=
  box30328_27_gram123_run0_eq

def box30328_27_gram123 : Tree 12 := .close 9 0x70b5b075b052b210b0a7a051a1b771a5ba75
private theorem box30328_27_gram123_checked : box30328_27_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram117_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram123_run (by decide +kernel)

def box30328_27_gram117 : Tree 12 := .split 5 0xa072712072a6a6727230 5 7 (-148230337958779) box30328_27_gram118 box30328_27_gram123
private theorem box30328_27_gram117_checked : box30328_27_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram113_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram117_run box30328_27_gram117_left_eq box30328_27_gram117_right_eq box30328_27_gram118_checked box30328_27_gram123_checked

def box30328_27_gram113 : Tree 12 := .split 1 0x2150 0 7 (96003797649717) box30328_27_gram114 box30328_27_gram117
private theorem box30328_27_gram113_checked : box30328_27_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram103_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram113_run box30328_27_gram113_left_eq box30328_27_gram113_right_eq box30328_27_gram114_checked box30328_27_gram117_checked

def box30328_27_gram103 : Tree 12 := .split 2 0xa1b5ba75 0 5 (96003797649717) box30328_27_gram104 box30328_27_gram113
theorem box30328_27_gram103_checked : box30328_27_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram21_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram103_run box30328_27_gram103_left_eq box30328_27_gram103_right_eq box30328_27_gram104_checked box30328_27_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
