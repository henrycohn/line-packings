module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram87_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_23_gram111_run0 : Option (Grid 12) := box30328_23_gram111_run0Rows.map Grid.ofRows
private theorem box30328_23_gram111_run0_eq : (box30328_23_gram87_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_23_gram111_run0 := by decide +kernel

private theorem box30328_23_gram111_run : box30328_23_gram87_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_23_gram111_run0 :=
  box30328_23_gram111_run0_eq

private def box30328_23_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram111_run0 0 0 0 5 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram111_left : Option (Grid 12) := box30328_23_gram111_leftRows.map Grid.ofRows
private theorem box30328_23_gram111_left_eq : splitChild? row30328Orientation.signs box30328_23_gram111_run0 0 0 0 5 (94359057447178) false = box30328_23_gram111_left := by decide +kernel

private def box30328_23_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram111_run0 0 0 0 5 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram111_right : Option (Grid 12) := box30328_23_gram111_rightRows.map Grid.ofRows
private theorem box30328_23_gram111_right_eq : splitChild? row30328Orientation.signs box30328_23_gram111_run0 0 0 0 5 (94359057447178) true = box30328_23_gram111_right := by decide +kernel

private def box30328_23_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram111_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_23_gram112_run0 : Option (Grid 12) := box30328_23_gram112_run0Rows.map Grid.ofRows
private theorem box30328_23_gram112_run0_eq : (box30328_23_gram111_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_23_gram112_run0 := by decide +kernel

private theorem box30328_23_gram112_run : box30328_23_gram111_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_23_gram112_run0 :=
  box30328_23_gram112_run0_eq

private def box30328_23_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram112_run0 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram112_left : Option (Grid 12) := box30328_23_gram112_leftRows.map Grid.ofRows
private theorem box30328_23_gram112_left_eq : splitChild? row30328Orientation.signs box30328_23_gram112_run0 0 0 0 7 (139903880076989) false = box30328_23_gram112_left := by decide +kernel

private def box30328_23_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram112_run0 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram112_right : Option (Grid 12) := box30328_23_gram112_rightRows.map Grid.ofRows
private theorem box30328_23_gram112_right_eq : splitChild? row30328Orientation.signs box30328_23_gram112_run0 0 0 0 7 (139903880076989) true = box30328_23_gram112_right := by decide +kernel

private def box30328_23_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram112_left.bind (run row30328Orientation.signs 17 0xa1b753a771a5a372a07272a0a07272a032707120a07272a0a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_23_gram113_run0 : Option (Grid 12) := box30328_23_gram113_run0Rows.map Grid.ofRows
private theorem box30328_23_gram113_run0_eq : (box30328_23_gram112_left.bind (run row30328Orientation.signs 17 0xa1b753a771a5a372a07272a0a07272a032707120a07272a0a07272a0a07272a0a072)) = box30328_23_gram113_run0 := by decide +kernel

private theorem box30328_23_gram113_run : box30328_23_gram112_left.bind (run row30328Orientation.signs 17 0xa1b753a771a5a372a07272a0a07272a032707120a07272a0a07272a0a07272a0a072) = box30328_23_gram113_run0 :=
  box30328_23_gram113_run0_eq

private def box30328_23_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram113_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram113_left : Option (Grid 12) := box30328_23_gram113_leftRows.map Grid.ofRows
private theorem box30328_23_gram113_left_eq : splitChild? row30328Orientation.signs box30328_23_gram113_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram113_left := by decide +kernel

private def box30328_23_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram113_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram113_right : Option (Grid 12) := box30328_23_gram113_rightRows.map Grid.ofRows
private theorem box30328_23_gram113_right_eq : splitChild? row30328Orientation.signs box30328_23_gram113_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram113_right := by decide +kernel

private def box30328_23_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram113_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_23_gram114_run0 : Option (Grid 12) := box30328_23_gram114_run0Rows.map Grid.ofRows
private theorem box30328_23_gram114_run0_eq : (box30328_23_gram113_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_23_gram114_run0 := by decide +kernel

private theorem box30328_23_gram114_run : box30328_23_gram113_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_23_gram114_run0 :=
  box30328_23_gram114_run0_eq

private def box30328_23_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram114_run0 0 0 0 5 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram114_left : Option (Grid 12) := box30328_23_gram114_leftRows.map Grid.ofRows
private theorem box30328_23_gram114_left_eq : splitChild? row30328Orientation.signs box30328_23_gram114_run0 0 0 0 5 (82972851789725) false = box30328_23_gram114_left := by decide +kernel

private def box30328_23_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram114_run0 0 0 0 5 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram114_right : Option (Grid 12) := box30328_23_gram114_rightRows.map Grid.ofRows
private theorem box30328_23_gram114_right_eq : splitChild? row30328Orientation.signs box30328_23_gram114_run0 0 0 0 5 (82972851789725) true = box30328_23_gram114_right := by decide +kernel

private def box30328_23_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram114_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_23_gram115_run0 : Option (Grid 12) := box30328_23_gram115_run0Rows.map Grid.ofRows
private theorem box30328_23_gram115_run0_eq : (box30328_23_gram114_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_23_gram115_run0 := by decide +kernel

private theorem box30328_23_gram115_run : box30328_23_gram114_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_23_gram115_run0 :=
  box30328_23_gram115_run0_eq

private def box30328_23_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram115_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram115_left : Option (Grid 12) := box30328_23_gram115_leftRows.map Grid.ofRows
private theorem box30328_23_gram115_left_eq : splitChild? row30328Orientation.signs box30328_23_gram115_run0 0 0 0 7 (128517674419536) false = box30328_23_gram115_left := by decide +kernel

private def box30328_23_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram115_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram115_right : Option (Grid 12) := box30328_23_gram115_rightRows.map Grid.ofRows
private theorem box30328_23_gram115_right_eq : splitChild? row30328Orientation.signs box30328_23_gram115_run0 0 0 0 7 (128517674419536) true = box30328_23_gram115_right := by decide +kernel

private def box30328_23_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram115_left.bind (run row30328Orientation.signs 3 0x507171507120))).map Grid.toRows)
private def box30328_23_gram116_run0 : Option (Grid 12) := box30328_23_gram116_run0Rows.map Grid.ofRows
private theorem box30328_23_gram116_run0_eq : (box30328_23_gram115_left.bind (run row30328Orientation.signs 3 0x507171507120)) = box30328_23_gram116_run0 := by decide +kernel

private theorem box30328_23_gram116_run : box30328_23_gram115_left.bind (run row30328Orientation.signs 3 0x507171507120) = box30328_23_gram116_run0 :=
  box30328_23_gram116_run0_eq

def box30328_23_gram116 : Tree 12 := .close 3 0x507171507120
private theorem box30328_23_gram116_checked : box30328_23_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram115_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram116_run (by decide +kernel)

private def box30328_23_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram115_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230))).map Grid.toRows)
private def box30328_23_gram117_run0 : Option (Grid 12) := box30328_23_gram117_run0Rows.map Grid.ofRows
private theorem box30328_23_gram117_run0_eq : (box30328_23_gram115_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230)) = box30328_23_gram117_run0 := by decide +kernel

private theorem box30328_23_gram117_run : box30328_23_gram115_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230) = box30328_23_gram117_run0 :=
  box30328_23_gram117_run0_eq

def box30328_23_gram117 : Tree 12 := .close 6 0x70a5a075a073a07272507230
private theorem box30328_23_gram117_checked : box30328_23_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram115_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram117_run (by decide +kernel)

def box30328_23_gram115 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (128517674419536) box30328_23_gram116 box30328_23_gram117
private theorem box30328_23_gram115_checked : box30328_23_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram115_run box30328_23_gram115_left_eq box30328_23_gram115_right_eq box30328_23_gram116_checked box30328_23_gram117_checked

private def box30328_23_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram114_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_23_gram118_run0 : Option (Grid 12) := box30328_23_gram118_run0Rows.map Grid.ofRows
private theorem box30328_23_gram118_run0_eq : (box30328_23_gram114_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_23_gram118_run0 := by decide +kernel

private theorem box30328_23_gram118_run : box30328_23_gram114_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_23_gram118_run0 :=
  box30328_23_gram118_run0_eq

private def box30328_23_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram118_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram118_left : Option (Grid 12) := box30328_23_gram118_leftRows.map Grid.ofRows
private theorem box30328_23_gram118_left_eq : splitChild? row30328Orientation.signs box30328_23_gram118_run0 0 0 0 7 (128517674419536) false = box30328_23_gram118_left := by decide +kernel

private def box30328_23_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram118_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram118_right : Option (Grid 12) := box30328_23_gram118_rightRows.map Grid.ofRows
private theorem box30328_23_gram118_right_eq : splitChild? row30328Orientation.signs box30328_23_gram118_run0 0 0 0 7 (128517674419536) true = box30328_23_gram118_right := by decide +kernel

private def box30328_23_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram118_left.bind (run row30328Orientation.signs 4 0x2170725071507120))).map Grid.toRows)
private def box30328_23_gram119_run0 : Option (Grid 12) := box30328_23_gram119_run0Rows.map Grid.ofRows
private theorem box30328_23_gram119_run0_eq : (box30328_23_gram118_left.bind (run row30328Orientation.signs 4 0x2170725071507120)) = box30328_23_gram119_run0 := by decide +kernel

private theorem box30328_23_gram119_run : box30328_23_gram118_left.bind (run row30328Orientation.signs 4 0x2170725071507120) = box30328_23_gram119_run0 :=
  box30328_23_gram119_run0_eq

def box30328_23_gram119 : Tree 12 := .close 4 0x2170725071507120
private theorem box30328_23_gram119_checked : box30328_23_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram118_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram119_run (by decide +kernel)

private def box30328_23_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram118_right.bind (run row30328Orientation.signs 6 0x50a7a075a073a07272507230))).map Grid.toRows)
private def box30328_23_gram120_run0 : Option (Grid 12) := box30328_23_gram120_run0Rows.map Grid.ofRows
private theorem box30328_23_gram120_run0_eq : (box30328_23_gram118_right.bind (run row30328Orientation.signs 6 0x50a7a075a073a07272507230)) = box30328_23_gram120_run0 := by decide +kernel

private theorem box30328_23_gram120_run : box30328_23_gram118_right.bind (run row30328Orientation.signs 6 0x50a7a075a073a07272507230) = box30328_23_gram120_run0 :=
  box30328_23_gram120_run0_eq

def box30328_23_gram120 : Tree 12 := .close 6 0x50a7a075a073a07272507230
private theorem box30328_23_gram120_checked : box30328_23_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram118_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram120_run (by decide +kernel)

def box30328_23_gram118 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (128517674419536) box30328_23_gram119 box30328_23_gram120
private theorem box30328_23_gram118_checked : box30328_23_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram114_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram118_run box30328_23_gram118_left_eq box30328_23_gram118_right_eq box30328_23_gram119_checked box30328_23_gram120_checked

def box30328_23_gram114 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (82972851789725) box30328_23_gram115 box30328_23_gram118
private theorem box30328_23_gram114_checked : box30328_23_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram114_run box30328_23_gram114_left_eq box30328_23_gram114_right_eq box30328_23_gram115_checked box30328_23_gram118_checked

private def box30328_23_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram113_right.bind (run row30328Orientation.signs 21 0x537075305320321053b731b7b3a5b1a571a553203120a3b7a1b7b3a7b3a571a5ba75a37272a032705320))).map Grid.toRows)
private def box30328_23_gram121_run0 : Option (Grid 12) := box30328_23_gram121_run0Rows.map Grid.ofRows
private theorem box30328_23_gram121_run0_eq : (box30328_23_gram113_right.bind (run row30328Orientation.signs 21 0x537075305320321053b731b7b3a5b1a571a553203120a3b7a1b7b3a7b3a571a5ba75a37272a032705320)) = box30328_23_gram121_run0 := by decide +kernel

private theorem box30328_23_gram121_run : box30328_23_gram113_right.bind (run row30328Orientation.signs 21 0x537075305320321053b731b7b3a5b1a571a553203120a3b7a1b7b3a7b3a571a5ba75a37272a032705320) = box30328_23_gram121_run0 :=
  box30328_23_gram121_run0_eq

def box30328_23_gram121 : Tree 12 := .close 21 0x537075305320321053b731b7b3a5b1a571a553203120a3b7a1b7b3a7b3a571a5ba75a37272a032705320
private theorem box30328_23_gram121_checked : box30328_23_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram113_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram121_run (by decide +kernel)

def box30328_23_gram113 : Tree 12 := .split 17 0xa1b753a771a5a372a07272a0a07272a032707120a07272a0a07272a0a07272a0a072 5 7 (-145926923221783) box30328_23_gram114 box30328_23_gram121
private theorem box30328_23_gram113_checked : box30328_23_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram112_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram113_run box30328_23_gram113_left_eq box30328_23_gram113_right_eq box30328_23_gram114_checked box30328_23_gram121_checked

private def box30328_23_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram112_right.bind (run row30328Orientation.signs 18 0x805365723270532053a7a372a072607272a0a07272a0a072327072a6a0738073a6727230))).map Grid.toRows)
private def box30328_23_gram122_run0 : Option (Grid 12) := box30328_23_gram122_run0Rows.map Grid.ofRows
private theorem box30328_23_gram122_run0_eq : (box30328_23_gram112_right.bind (run row30328Orientation.signs 18 0x805365723270532053a7a372a072607272a0a07272a0a072327072a6a0738073a6727230)) = box30328_23_gram122_run0 := by decide +kernel

private theorem box30328_23_gram122_run : box30328_23_gram112_right.bind (run row30328Orientation.signs 18 0x805365723270532053a7a372a072607272a0a07272a0a072327072a6a0738073a6727230) = box30328_23_gram122_run0 :=
  box30328_23_gram122_run0_eq

private def box30328_23_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram122_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram122_left : Option (Grid 12) := box30328_23_gram122_leftRows.map Grid.ofRows
private theorem box30328_23_gram122_left_eq : splitChild? row30328Orientation.signs box30328_23_gram122_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram122_left := by decide +kernel

private def box30328_23_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram122_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram122_right : Option (Grid 12) := box30328_23_gram122_rightRows.map Grid.ofRows
private theorem box30328_23_gram122_right_eq : splitChild? row30328Orientation.signs box30328_23_gram122_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram122_right := by decide +kernel

private def box30328_23_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram122_left.bind (run row30328Orientation.signs 29 0x706360727260762063b8607386b08650652063b8b073607386538053657263726072b052325063b853b7b2a7b3a5b2a5ba75a37272a086505320))).map Grid.toRows)
private def box30328_23_gram123_run0 : Option (Grid 12) := box30328_23_gram123_run0Rows.map Grid.ofRows
private theorem box30328_23_gram123_run0_eq : (box30328_23_gram122_left.bind (run row30328Orientation.signs 29 0x706360727260762063b8607386b08650652063b8b073607386538053657263726072b052325063b853b7b2a7b3a5b2a5ba75a37272a086505320)) = box30328_23_gram123_run0 := by decide +kernel

private theorem box30328_23_gram123_run : box30328_23_gram122_left.bind (run row30328Orientation.signs 29 0x706360727260762063b8607386b08650652063b8b073607386538053657263726072b052325063b853b7b2a7b3a5b2a5ba75a37272a086505320) = box30328_23_gram123_run0 :=
  box30328_23_gram123_run0_eq

def box30328_23_gram123 : Tree 12 := .close 29 0x706360727260762063b8607386b08650652063b8b073607386538053657263726072b052325063b853b7b2a7b3a5b2a5ba75a37272a086505320
private theorem box30328_23_gram123_checked : box30328_23_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram122_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram123_run (by decide +kernel)

private def box30328_23_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram122_right.bind (run row30328Orientation.signs 12 0x53705320321053b731b7b3a7b3a571a5ba75a13271203120))).map Grid.toRows)
private def box30328_23_gram124_run0 : Option (Grid 12) := box30328_23_gram124_run0Rows.map Grid.ofRows
private theorem box30328_23_gram124_run0_eq : (box30328_23_gram122_right.bind (run row30328Orientation.signs 12 0x53705320321053b731b7b3a7b3a571a5ba75a13271203120)) = box30328_23_gram124_run0 := by decide +kernel

private theorem box30328_23_gram124_run : box30328_23_gram122_right.bind (run row30328Orientation.signs 12 0x53705320321053b731b7b3a7b3a571a5ba75a13271203120) = box30328_23_gram124_run0 :=
  box30328_23_gram124_run0_eq

def box30328_23_gram124 : Tree 12 := .close 12 0x53705320321053b731b7b3a7b3a571a5ba75a13271203120
private theorem box30328_23_gram124_checked : box30328_23_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram122_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram124_run (by decide +kernel)

def box30328_23_gram122 : Tree 12 := .split 18 0x805365723270532053a7a372a072607272a0a07272a0a072327072a6a0738073a6727230 5 7 (-145926923221783) box30328_23_gram123 box30328_23_gram124
private theorem box30328_23_gram122_checked : box30328_23_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram122_run box30328_23_gram122_left_eq box30328_23_gram122_right_eq box30328_23_gram123_checked box30328_23_gram124_checked

def box30328_23_gram112 : Tree 12 := .split 1 0x2150 0 7 (139903880076989) box30328_23_gram113 box30328_23_gram122
private theorem box30328_23_gram112_checked : box30328_23_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram111_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram112_run box30328_23_gram112_left_eq box30328_23_gram112_right_eq box30328_23_gram113_checked box30328_23_gram122_checked

private def box30328_23_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram111_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_23_gram125_run0 : Option (Grid 12) := box30328_23_gram125_run0Rows.map Grid.ofRows
private theorem box30328_23_gram125_run0_eq : (box30328_23_gram111_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_23_gram125_run0 := by decide +kernel

private theorem box30328_23_gram125_run : box30328_23_gram111_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_23_gram125_run0 :=
  box30328_23_gram125_run0_eq

private def box30328_23_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram125_run0 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram125_left : Option (Grid 12) := box30328_23_gram125_leftRows.map Grid.ofRows
private theorem box30328_23_gram125_left_eq : splitChild? row30328Orientation.signs box30328_23_gram125_run0 0 0 0 7 (139903880076989) false = box30328_23_gram125_left := by decide +kernel

private def box30328_23_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram125_run0 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram125_right : Option (Grid 12) := box30328_23_gram125_rightRows.map Grid.ofRows
private theorem box30328_23_gram125_right_eq : splitChild? row30328Orientation.signs box30328_23_gram125_run0 0 0 0 7 (139903880076989) true = box30328_23_gram125_right := by decide +kernel

private theorem box30328_23_gram126_run : box30328_23_gram125_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram125_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram125_left

private def box30328_23_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram125_left 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram126_left : Option (Grid 12) := box30328_23_gram126_leftRows.map Grid.ofRows
private theorem box30328_23_gram126_left_eq : splitChild? row30328Orientation.signs box30328_23_gram125_left 0 0 5 7 (-145926923221783) false = box30328_23_gram126_left := by decide +kernel

private def box30328_23_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram125_left 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram126_right : Option (Grid 12) := box30328_23_gram126_rightRows.map Grid.ofRows
private theorem box30328_23_gram126_right_eq : splitChild? row30328Orientation.signs box30328_23_gram125_left 0 0 5 7 (-145926923221783) true = box30328_23_gram126_right := by decide +kernel

private def box30328_23_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram126_left.bind (run row30328Orientation.signs 4 0x71a5a1b7ba757120))).map Grid.toRows)
private def box30328_23_gram127_run0 : Option (Grid 12) := box30328_23_gram127_run0Rows.map Grid.ofRows
private theorem box30328_23_gram127_run0_eq : (box30328_23_gram126_left.bind (run row30328Orientation.signs 4 0x71a5a1b7ba757120)) = box30328_23_gram127_run0 := by decide +kernel

private theorem box30328_23_gram127_run : box30328_23_gram126_left.bind (run row30328Orientation.signs 4 0x71a5a1b7ba757120) = box30328_23_gram127_run0 :=
  box30328_23_gram127_run0_eq

private def box30328_23_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram127_run0 0 0 0 5 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram127_left : Option (Grid 12) := box30328_23_gram127_leftRows.map Grid.ofRows
private theorem box30328_23_gram127_left_eq : splitChild? row30328Orientation.signs box30328_23_gram127_run0 0 0 0 5 (105745263104631) false = box30328_23_gram127_left := by decide +kernel

private def box30328_23_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram127_run0 0 0 0 5 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram127_right : Option (Grid 12) := box30328_23_gram127_rightRows.map Grid.ofRows
private theorem box30328_23_gram127_right_eq : splitChild? row30328Orientation.signs box30328_23_gram127_run0 0 0 0 5 (105745263104631) true = box30328_23_gram127_right := by decide +kernel

private def box30328_23_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram127_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_23_gram128_run0 : Option (Grid 12) := box30328_23_gram128_run0Rows.map Grid.ofRows
private theorem box30328_23_gram128_run0_eq : (box30328_23_gram127_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_23_gram128_run0 := by decide +kernel

private theorem box30328_23_gram128_run : box30328_23_gram127_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_23_gram128_run0 :=
  box30328_23_gram128_run0_eq

private def box30328_23_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram128_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram128_left : Option (Grid 12) := box30328_23_gram128_leftRows.map Grid.ofRows
private theorem box30328_23_gram128_left_eq : splitChild? row30328Orientation.signs box30328_23_gram128_run0 0 0 0 7 (128517674419536) false = box30328_23_gram128_left := by decide +kernel

private def box30328_23_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram128_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram128_right : Option (Grid 12) := box30328_23_gram128_rightRows.map Grid.ofRows
private theorem box30328_23_gram128_right_eq : splitChild? row30328Orientation.signs box30328_23_gram128_run0 0 0 0 7 (128517674419536) true = box30328_23_gram128_right := by decide +kernel

private def box30328_23_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram128_left.bind (run row30328Orientation.signs 11 0xb075b073b3a2a372b052b27132707250715071207210))).map Grid.toRows)
private def box30328_23_gram129_run0 : Option (Grid 12) := box30328_23_gram129_run0Rows.map Grid.ofRows
private theorem box30328_23_gram129_run0_eq : (box30328_23_gram128_left.bind (run row30328Orientation.signs 11 0xb075b073b3a2a372b052b27132707250715071207210)) = box30328_23_gram129_run0 := by decide +kernel

private theorem box30328_23_gram129_run : box30328_23_gram128_left.bind (run row30328Orientation.signs 11 0xb075b073b3a2a372b052b27132707250715071207210) = box30328_23_gram129_run0 :=
  box30328_23_gram129_run0_eq

def box30328_23_gram129 : Tree 12 := .close 11 0xb075b073b3a2a372b052b27132707250715071207210
private theorem box30328_23_gram129_checked : box30328_23_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram128_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram129_run (by decide +kernel)

private def box30328_23_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram128_right.bind (run row30328Orientation.signs 32 0x86536372763265b05310321063b853b731b7b1a571a5a175b073b3a2a3726072b052b2a072a032a0a370a270865071203120b2a7b0a7a07380736572a0726072327072507230))).map Grid.toRows)
private def box30328_23_gram130_run0 : Option (Grid 12) := box30328_23_gram130_run0Rows.map Grid.ofRows
private theorem box30328_23_gram130_run0_eq : (box30328_23_gram128_right.bind (run row30328Orientation.signs 32 0x86536372763265b05310321063b853b731b7b1a571a5a175b073b3a2a3726072b052b2a072a032a0a370a270865071203120b2a7b0a7a07380736572a0726072327072507230)) = box30328_23_gram130_run0 := by decide +kernel

private def box30328_23_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram130_run0.bind (run row30328Orientation.signs 3 0x865363727632))).map Grid.toRows)
private def box30328_23_gram130_run32 : Option (Grid 12) := box30328_23_gram130_run32Rows.map Grid.ofRows
private theorem box30328_23_gram130_run32_eq : (box30328_23_gram130_run0.bind (run row30328Orientation.signs 3 0x865363727632)) = box30328_23_gram130_run32 := by decide +kernel

private theorem box30328_23_gram130_run : box30328_23_gram128_right.bind (run row30328Orientation.signs 35 0x86536372763265b05310321063b853b731b7b1a571a5a175b073b3a2a3726072b052b2a072a032a0a370a270865071203120b2a7b0a7a07380736572a0726072327072507230) = box30328_23_gram130_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x86536372763265b05310321063b853b731b7b1a571a5a175b073b3a2a3726072b052b2a072a032a0a370a270865071203120b2a7b0a7a07380736572a0726072327072507230 box30328_23_gram130_run0_eq (box30328_23_gram130_run32_eq)

def box30328_23_gram130 : Tree 12 := .close 35 0x86536372763265b05310321063b853b731b7b1a571a5a175b073b3a2a3726072b052b2a072a032a0a370a270865071203120b2a7b0a7a07380736572a0726072327072507230
private theorem box30328_23_gram130_checked : box30328_23_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram128_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram130_run (by decide +kernel)

def box30328_23_gram128 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (128517674419536) box30328_23_gram129 box30328_23_gram130
private theorem box30328_23_gram128_checked : box30328_23_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram127_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram128_run box30328_23_gram128_left_eq box30328_23_gram128_right_eq box30328_23_gram129_checked box30328_23_gram130_checked

private def box30328_23_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram127_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_23_gram131_run0 : Option (Grid 12) := box30328_23_gram131_run0Rows.map Grid.ofRows
private theorem box30328_23_gram131_run0_eq : (box30328_23_gram127_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_23_gram131_run0 := by decide +kernel

private theorem box30328_23_gram131_run : box30328_23_gram127_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_23_gram131_run0 :=
  box30328_23_gram131_run0_eq

private def box30328_23_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram131_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram131_left : Option (Grid 12) := box30328_23_gram131_leftRows.map Grid.ofRows
private theorem box30328_23_gram131_left_eq : splitChild? row30328Orientation.signs box30328_23_gram131_run0 0 0 0 7 (128517674419536) false = box30328_23_gram131_left := by decide +kernel

private def box30328_23_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram131_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram131_right : Option (Grid 12) := box30328_23_gram131_rightRows.map Grid.ofRows
private theorem box30328_23_gram131_right_eq : splitChild? row30328Orientation.signs box30328_23_gram131_run0 0 0 0 7 (128517674419536) true = box30328_23_gram131_right := by decide +kernel

private def box30328_23_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram131_left.bind (run row30328Orientation.signs 28 0x852082768675807387538253805353705320321053b731b7b3a56572a372327082305320721053a7b1a571a5a175a372a172327071207210))).map Grid.toRows)
private def box30328_23_gram132_run0 : Option (Grid 12) := box30328_23_gram132_run0Rows.map Grid.ofRows
private theorem box30328_23_gram132_run0_eq : (box30328_23_gram131_left.bind (run row30328Orientation.signs 28 0x852082768675807387538253805353705320321053b731b7b3a56572a372327082305320721053a7b1a571a5a175a372a172327071207210)) = box30328_23_gram132_run0 := by decide +kernel

private theorem box30328_23_gram132_run : box30328_23_gram131_left.bind (run row30328Orientation.signs 28 0x852082768675807387538253805353705320321053b731b7b3a56572a372327082305320721053a7b1a571a5a175a372a172327071207210) = box30328_23_gram132_run0 :=
  box30328_23_gram132_run0_eq

def box30328_23_gram132 : Tree 12 := .close 28 0x852082768675807387538253805353705320321053b731b7b3a56572a372327082305320721053a7b1a571a5a175a372a172327071207210
private theorem box30328_23_gram132_checked : box30328_23_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram131_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram132_run (by decide +kernel)

private def box30328_23_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram131_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b072a05320b210321063b853b731b7b073a0726072b052b3a072a08650b210b1a571a5a175a372a172a0726072b05272a07120b210b2a7b0a7a0738073a072327072507230))).map Grid.toRows)
private def box30328_23_gram133_run0 : Option (Grid 12) := box30328_23_gram133_run0Rows.map Grid.ofRows
private theorem box30328_23_gram133_run0_eq : (box30328_23_gram131_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b072a05320b210321063b853b731b7b073a0726072b052b3a072a08650b210b1a571a5a175a372a172a0726072b05272a07120b210b2a7b0a7a0738073a072327072507230)) = box30328_23_gram133_run0 := by decide +kernel

private def box30328_23_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram133_run0.bind (run row30328Orientation.signs 11 0x327676b572b56385b26565838653637265b072a05320))).map Grid.toRows)
private def box30328_23_gram133_run32 : Option (Grid 12) := box30328_23_gram133_run32Rows.map Grid.ofRows
private theorem box30328_23_gram133_run32_eq : (box30328_23_gram133_run0.bind (run row30328Orientation.signs 11 0x327676b572b56385b26565838653637265b072a05320)) = box30328_23_gram133_run32 := by decide +kernel

private theorem box30328_23_gram133_run : box30328_23_gram131_right.bind (run row30328Orientation.signs 43 0x327676b572b56385b26565838653637265b072a05320b210321063b853b731b7b073a0726072b052b3a072a08650b210b1a571a5a175a372a172a0726072b05272a07120b210b2a7b0a7a0738073a072327072507230) = box30328_23_gram133_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x327676b572b56385b26565838653637265b072a05320b210321063b853b731b7b073a0726072b052b3a072a08650b210b1a571a5a175a372a172a0726072b05272a07120b210b2a7b0a7a0738073a072327072507230 box30328_23_gram133_run0_eq (box30328_23_gram133_run32_eq)

def box30328_23_gram133 : Tree 12 := .close 43 0x327676b572b56385b26565838653637265b072a05320b210321063b853b731b7b073a0726072b052b3a072a08650b210b1a571a5a175a372a172a0726072b05272a07120b210b2a7b0a7a0738073a072327072507230
private theorem box30328_23_gram133_checked : box30328_23_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram131_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram133_run (by decide +kernel)

def box30328_23_gram131 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (128517674419536) box30328_23_gram132 box30328_23_gram133
private theorem box30328_23_gram131_checked : box30328_23_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram131_run box30328_23_gram131_left_eq box30328_23_gram131_right_eq box30328_23_gram132_checked box30328_23_gram133_checked

def box30328_23_gram127 : Tree 12 := .split 4 0x71a5a1b7ba757120 0 5 (105745263104631) box30328_23_gram128 box30328_23_gram131
private theorem box30328_23_gram127_checked : box30328_23_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram126_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram127_run box30328_23_gram127_left_eq box30328_23_gram127_right_eq box30328_23_gram128_checked box30328_23_gram131_checked

private def box30328_23_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram126_right.bind (run row30328Orientation.signs 28 0x705353705320321053b731b7b3a55320321031b7b3a5a3725320721053a7b1a571a5a175a37232707210a1b771a5a1b7b3a771a5ba757120))).map Grid.toRows)
private def box30328_23_gram134_run0 : Option (Grid 12) := box30328_23_gram134_run0Rows.map Grid.ofRows
private theorem box30328_23_gram134_run0_eq : (box30328_23_gram126_right.bind (run row30328Orientation.signs 28 0x705353705320321053b731b7b3a55320321031b7b3a5a3725320721053a7b1a571a5a175a37232707210a1b771a5a1b7b3a771a5ba757120)) = box30328_23_gram134_run0 := by decide +kernel

private theorem box30328_23_gram134_run : box30328_23_gram126_right.bind (run row30328Orientation.signs 28 0x705353705320321053b731b7b3a55320321031b7b3a5a3725320721053a7b1a571a5a175a37232707210a1b771a5a1b7b3a771a5ba757120) = box30328_23_gram134_run0 :=
  box30328_23_gram134_run0_eq

def box30328_23_gram134 : Tree 12 := .close 28 0x705353705320321053b731b7b3a55320321031b7b3a5a3725320721053a7b1a571a5a175a37232707210a1b771a5a1b7b3a771a5ba757120
private theorem box30328_23_gram134_checked : box30328_23_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram126_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram134_run (by decide +kernel)

def box30328_23_gram126 : Tree 12 := .split 0 0x0 5 7 (-145926923221783) box30328_23_gram127 box30328_23_gram134
private theorem box30328_23_gram126_checked : box30328_23_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram125_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram126_run box30328_23_gram126_left_eq box30328_23_gram126_right_eq box30328_23_gram127_checked box30328_23_gram134_checked

private def box30328_23_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram125_right.bind (run row30328Orientation.signs 16 0xa07272a0327053a7a07272a0a07272a0a07272a6a0738073a672a37232707230))).map Grid.toRows)
private def box30328_23_gram135_run0 : Option (Grid 12) := box30328_23_gram135_run0Rows.map Grid.ofRows
private theorem box30328_23_gram135_run0_eq : (box30328_23_gram125_right.bind (run row30328Orientation.signs 16 0xa07272a0327053a7a07272a0a07272a0a07272a6a0738073a672a37232707230)) = box30328_23_gram135_run0 := by decide +kernel

private theorem box30328_23_gram135_run : box30328_23_gram125_right.bind (run row30328Orientation.signs 16 0xa07272a0327053a7a07272a0a07272a0a07272a6a0738073a672a37232707230) = box30328_23_gram135_run0 :=
  box30328_23_gram135_run0_eq

private def box30328_23_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram135_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram135_left : Option (Grid 12) := box30328_23_gram135_leftRows.map Grid.ofRows
private theorem box30328_23_gram135_left_eq : splitChild? row30328Orientation.signs box30328_23_gram135_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram135_left := by decide +kernel

private def box30328_23_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram135_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram135_right : Option (Grid 12) := box30328_23_gram135_rightRows.map Grid.ofRows
private theorem box30328_23_gram135_right_eq : splitChild? row30328Orientation.signs box30328_23_gram135_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram135_right := by decide +kernel

private def box30328_23_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram135_left.bind (run row30328Orientation.signs 32 0x852082768675876580738052873232707260825087307620652082b687656073865365205320b21063b8b07360738052b3a06370327086508230652063b853b782b660738053a072b052b3a072a08650b21063b853b7b0738053b0526052b3a086505320b21053b7b073b3a26572a3726372a072b052605272a03270b2a7b2a5ba756572a07272a0))).map Grid.toRows)
private def box30328_23_gram136_run0 : Option (Grid 12) := box30328_23_gram136_run0Rows.map Grid.ofRows
private theorem box30328_23_gram136_run0_eq : (box30328_23_gram135_left.bind (run row30328Orientation.signs 32 0x852082768675876580738052873232707260825087307620652082b687656073865365205320b21063b8b07360738052b3a06370327086508230652063b853b782b660738053a072b052b3a072a08650b21063b853b7b0738053b0526052b3a086505320b21053b7b073b3a26572a3726372a072b052605272a03270b2a7b2a5ba756572a07272a0)) = box30328_23_gram136_run0 := by decide +kernel

private def box30328_23_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram136_run0.bind (run row30328Orientation.signs 32 0x852082768675876580738052873232707260825087307620652082b687656073865365205320b21063b8b07360738052b3a06370327086508230652063b853b782b660738053a072))).map Grid.toRows)
private def box30328_23_gram136_run32 : Option (Grid 12) := box30328_23_gram136_run32Rows.map Grid.ofRows
private theorem box30328_23_gram136_run32_eq : (box30328_23_gram136_run0.bind (run row30328Orientation.signs 32 0x852082768675876580738052873232707260825087307620652082b687656073865365205320b21063b8b07360738052b3a06370327086508230652063b853b782b660738053a072)) = box30328_23_gram136_run32 := by decide +kernel

private def box30328_23_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram136_run32.bind (run row30328Orientation.signs 4 0x8520827686758765))).map Grid.toRows)
private def box30328_23_gram136_run64 : Option (Grid 12) := box30328_23_gram136_run64Rows.map Grid.ofRows
private theorem box30328_23_gram136_run64_eq : (box30328_23_gram136_run32.bind (run row30328Orientation.signs 4 0x8520827686758765)) = box30328_23_gram136_run64 := by decide +kernel

private theorem box30328_23_gram136_run : box30328_23_gram135_left.bind (run row30328Orientation.signs 68 0x852082768675876580738052873232707260825087307620652082b687656073865365205320b21063b8b07360738052b3a06370327086508230652063b853b782b660738053a072b052b3a072a08650b21063b853b7b0738053b0526052b3a086505320b21053b7b073b3a26572a3726372a072b052605272a03270b2a7b2a5ba756572a07272a0) = box30328_23_gram136_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x852082768675876580738052873232707260825087307620652082b687656073865365205320b21063b8b07360738052b3a06370327086508230652063b853b782b660738053a072b052b3a072a08650b21063b853b7b0738053b0526052b3a086505320b21053b7b073b3a26572a3726372a072b052605272a03270b2a7b2a5ba756572a07272a0 box30328_23_gram136_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x852082768675876580738052873232707260825087307620652082b687656073865365205320b21063b8b07360738052b3a06370327086508230652063b853b782b660738053a072 box30328_23_gram136_run32_eq (box30328_23_gram136_run64_eq))

def box30328_23_gram136 : Tree 12 := .close 68 0x852082768675876580738052873232707260825087307620652082b687656073865365205320b21063b8b07360738052b3a06370327086508230652063b853b782b660738053a072b052b3a072a08650b21063b853b7b0738053b0526052b3a086505320b21053b7b073b3a26572a3726372a072b052605272a03270b2a7b2a5ba756572a07272a0
private theorem box30328_23_gram136_checked : box30328_23_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram136_run (by decide +kernel)

private def box30328_23_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram135_right.bind (run row30328Orientation.signs 24 0x7632321063b8b375315286505320321053b731b7b3a571a5805365726072a3b753b7a1b7b3a7b3a5ba75a37253207120))).map Grid.toRows)
private def box30328_23_gram137_run0 : Option (Grid 12) := box30328_23_gram137_run0Rows.map Grid.ofRows
private theorem box30328_23_gram137_run0_eq : (box30328_23_gram135_right.bind (run row30328Orientation.signs 24 0x7632321063b8b375315286505320321053b731b7b3a571a5805365726072a3b753b7a1b7b3a7b3a5ba75a37253207120)) = box30328_23_gram137_run0 := by decide +kernel

private theorem box30328_23_gram137_run : box30328_23_gram135_right.bind (run row30328Orientation.signs 24 0x7632321063b8b375315286505320321053b731b7b3a571a5805365726072a3b753b7a1b7b3a7b3a5ba75a37253207120) = box30328_23_gram137_run0 :=
  box30328_23_gram137_run0_eq

def box30328_23_gram137 : Tree 12 := .close 24 0x7632321063b8b375315286505320321053b731b7b3a571a5805365726072a3b753b7a1b7b3a7b3a5ba75a37253207120
private theorem box30328_23_gram137_checked : box30328_23_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram135_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram137_run (by decide +kernel)

def box30328_23_gram135 : Tree 12 := .split 16 0xa07272a0327053a7a07272a0a07272a0a07272a6a0738073a672a37232707230 5 7 (-145926923221783) box30328_23_gram136 box30328_23_gram137
private theorem box30328_23_gram135_checked : box30328_23_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram135_run box30328_23_gram135_left_eq box30328_23_gram135_right_eq box30328_23_gram136_checked box30328_23_gram137_checked

def box30328_23_gram125 : Tree 12 := .split 2 0x31202150 0 7 (139903880076989) box30328_23_gram126 box30328_23_gram135
private theorem box30328_23_gram125_checked : box30328_23_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram111_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram125_run box30328_23_gram125_left_eq box30328_23_gram125_right_eq box30328_23_gram126_checked box30328_23_gram135_checked

def box30328_23_gram111 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (94359057447178) box30328_23_gram112 box30328_23_gram125
theorem box30328_23_gram111_checked : box30328_23_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram87_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram111_run box30328_23_gram111_left_eq box30328_23_gram111_right_eq box30328_23_gram112_checked box30328_23_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
