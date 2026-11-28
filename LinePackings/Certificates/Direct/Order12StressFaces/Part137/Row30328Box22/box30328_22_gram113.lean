module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram91_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
private def box30328_22_gram113_run0 : Option (Grid 12) := box30328_22_gram113_run0Rows.map Grid.ofRows
private theorem box30328_22_gram113_run0_eq : (box30328_22_gram91_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_22_gram113_run0 := by decide +kernel

private theorem box30328_22_gram113_run : box30328_22_gram91_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_22_gram113_run0 :=
  box30328_22_gram113_run0_eq

private def box30328_22_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram113_run0 0 0 0 5 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram113_left : Option (Grid 12) := box30328_22_gram113_leftRows.map Grid.ofRows
private theorem box30328_22_gram113_left_eq : splitChild? row30328Orientation.signs box30328_22_gram113_run0 0 0 0 5 (93948630028776) false = box30328_22_gram113_left := by decide +kernel

private def box30328_22_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram113_run0 0 0 0 5 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram113_right : Option (Grid 12) := box30328_22_gram113_rightRows.map Grid.ofRows
private theorem box30328_22_gram113_right_eq : splitChild? row30328Orientation.signs box30328_22_gram113_run0 0 0 0 5 (93948630028776) true = box30328_22_gram113_right := by decide +kernel

private def box30328_22_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram113_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_22_gram114_run0 : Option (Grid 12) := box30328_22_gram114_run0Rows.map Grid.ofRows
private theorem box30328_22_gram114_run0_eq : (box30328_22_gram113_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_22_gram114_run0 := by decide +kernel

private theorem box30328_22_gram114_run : box30328_22_gram113_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_22_gram114_run0 :=
  box30328_22_gram114_run0_eq

private def box30328_22_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram114_run0 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram114_left : Option (Grid 12) := box30328_22_gram114_leftRows.map Grid.ofRows
private theorem box30328_22_gram114_left_eq : splitChild? row30328Orientation.signs box30328_22_gram114_run0 0 0 0 7 (139583736444561) false = box30328_22_gram114_left := by decide +kernel

private def box30328_22_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram114_run0 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram114_right : Option (Grid 12) := box30328_22_gram114_rightRows.map Grid.ofRows
private theorem box30328_22_gram114_right_eq : splitChild? row30328Orientation.signs box30328_22_gram114_run0 0 0 0 7 (139583736444561) true = box30328_22_gram114_right := by decide +kernel

private def box30328_22_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram114_left.bind (run row30328Orientation.signs 16 0x53a7a372a072327072a0a07272a0a07272a0a07272a0a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_22_gram115_run0 : Option (Grid 12) := box30328_22_gram115_run0Rows.map Grid.ofRows
private theorem box30328_22_gram115_run0_eq : (box30328_22_gram114_left.bind (run row30328Orientation.signs 16 0x53a7a372a072327072a0a07272a0a07272a0a07272a0a07272a0a07272a0a072)) = box30328_22_gram115_run0 := by decide +kernel

private theorem box30328_22_gram115_run : box30328_22_gram114_left.bind (run row30328Orientation.signs 16 0x53a7a372a072327072a0a07272a0a07272a0a07272a0a07272a0a07272a0a072) = box30328_22_gram115_run0 :=
  box30328_22_gram115_run0_eq

private def box30328_22_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram115_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram115_left : Option (Grid 12) := box30328_22_gram115_leftRows.map Grid.ofRows
private theorem box30328_22_gram115_left_eq : splitChild? row30328Orientation.signs box30328_22_gram115_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram115_left := by decide +kernel

private def box30328_22_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram115_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram115_right : Option (Grid 12) := box30328_22_gram115_rightRows.map Grid.ofRows
private theorem box30328_22_gram115_right_eq : splitChild? row30328Orientation.signs box30328_22_gram115_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram115_right := by decide +kernel

private def box30328_22_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram115_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_22_gram116_run0 : Option (Grid 12) := box30328_22_gram116_run0Rows.map Grid.ofRows
private theorem box30328_22_gram116_run0_eq : (box30328_22_gram115_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_22_gram116_run0 := by decide +kernel

private theorem box30328_22_gram116_run : box30328_22_gram115_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_22_gram116_run0 :=
  box30328_22_gram116_run0_eq

private def box30328_22_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram116_run0 0 0 0 5 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram116_left : Option (Grid 12) := box30328_22_gram116_leftRows.map Grid.ofRows
private theorem box30328_22_gram116_left_eq : splitChild? row30328Orientation.signs box30328_22_gram116_run0 0 0 0 5 (82539853424829) false = box30328_22_gram116_left := by decide +kernel

private def box30328_22_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram116_run0 0 0 0 5 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram116_right : Option (Grid 12) := box30328_22_gram116_rightRows.map Grid.ofRows
private theorem box30328_22_gram116_right_eq : splitChild? row30328Orientation.signs box30328_22_gram116_run0 0 0 0 5 (82539853424829) true = box30328_22_gram116_right := by decide +kernel

private def box30328_22_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram116_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_22_gram117_run0 : Option (Grid 12) := box30328_22_gram117_run0Rows.map Grid.ofRows
private theorem box30328_22_gram117_run0_eq : (box30328_22_gram116_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_22_gram117_run0 := by decide +kernel

private theorem box30328_22_gram117_run : box30328_22_gram116_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_22_gram117_run0 :=
  box30328_22_gram117_run0_eq

private def box30328_22_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram117_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram117_left : Option (Grid 12) := box30328_22_gram117_leftRows.map Grid.ofRows
private theorem box30328_22_gram117_left_eq : splitChild? row30328Orientation.signs box30328_22_gram117_run0 0 0 0 7 (128174959840615) false = box30328_22_gram117_left := by decide +kernel

private def box30328_22_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram117_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram117_right : Option (Grid 12) := box30328_22_gram117_rightRows.map Grid.ofRows
private theorem box30328_22_gram117_right_eq : splitChild? row30328Orientation.signs box30328_22_gram117_run0 0 0 0 7 (128174959840615) true = box30328_22_gram117_right := by decide +kernel

private def box30328_22_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram117_left.bind (run row30328Orientation.signs 3 0x217072507210))).map Grid.toRows)
private def box30328_22_gram118_run0 : Option (Grid 12) := box30328_22_gram118_run0Rows.map Grid.ofRows
private theorem box30328_22_gram118_run0_eq : (box30328_22_gram117_left.bind (run row30328Orientation.signs 3 0x217072507210)) = box30328_22_gram118_run0 := by decide +kernel

private theorem box30328_22_gram118_run : box30328_22_gram117_left.bind (run row30328Orientation.signs 3 0x217072507210) = box30328_22_gram118_run0 :=
  box30328_22_gram118_run0_eq

def box30328_22_gram118 : Tree 12 := .close 3 0x217072507210
private theorem box30328_22_gram118_checked : box30328_22_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram117_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram118_run (by decide +kernel)

private def box30328_22_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram117_right.bind (run row30328Orientation.signs 5 0x70a5a075a073a0727230))).map Grid.toRows)
private def box30328_22_gram119_run0 : Option (Grid 12) := box30328_22_gram119_run0Rows.map Grid.ofRows
private theorem box30328_22_gram119_run0_eq : (box30328_22_gram117_right.bind (run row30328Orientation.signs 5 0x70a5a075a073a0727230)) = box30328_22_gram119_run0 := by decide +kernel

private theorem box30328_22_gram119_run : box30328_22_gram117_right.bind (run row30328Orientation.signs 5 0x70a5a075a073a0727230) = box30328_22_gram119_run0 :=
  box30328_22_gram119_run0_eq

def box30328_22_gram119 : Tree 12 := .close 5 0x70a5a075a073a0727230
private theorem box30328_22_gram119_checked : box30328_22_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram117_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram119_run (by decide +kernel)

def box30328_22_gram117 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (128174959840615) box30328_22_gram118 box30328_22_gram119
private theorem box30328_22_gram117_checked : box30328_22_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram116_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram117_run box30328_22_gram117_left_eq box30328_22_gram117_right_eq box30328_22_gram118_checked box30328_22_gram119_checked

private def box30328_22_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram116_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_22_gram120_run0 : Option (Grid 12) := box30328_22_gram120_run0Rows.map Grid.ofRows
private theorem box30328_22_gram120_run0_eq : (box30328_22_gram116_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_22_gram120_run0 := by decide +kernel

private theorem box30328_22_gram120_run : box30328_22_gram116_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_22_gram120_run0 :=
  box30328_22_gram120_run0_eq

private def box30328_22_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram120_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram120_left : Option (Grid 12) := box30328_22_gram120_leftRows.map Grid.ofRows
private theorem box30328_22_gram120_left_eq : splitChild? row30328Orientation.signs box30328_22_gram120_run0 0 0 0 7 (128174959840615) false = box30328_22_gram120_left := by decide +kernel

private def box30328_22_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram120_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram120_right : Option (Grid 12) := box30328_22_gram120_rightRows.map Grid.ofRows
private theorem box30328_22_gram120_right_eq : splitChild? row30328Orientation.signs box30328_22_gram120_run0 0 0 0 7 (128174959840615) true = box30328_22_gram120_right := by decide +kernel

private def box30328_22_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram120_left.bind (run row30328Orientation.signs 2 0x21707250))).map Grid.toRows)
private def box30328_22_gram121_run0 : Option (Grid 12) := box30328_22_gram121_run0Rows.map Grid.ofRows
private theorem box30328_22_gram121_run0_eq : (box30328_22_gram120_left.bind (run row30328Orientation.signs 2 0x21707250)) = box30328_22_gram121_run0 := by decide +kernel

private theorem box30328_22_gram121_run : box30328_22_gram120_left.bind (run row30328Orientation.signs 2 0x21707250) = box30328_22_gram121_run0 :=
  box30328_22_gram121_run0_eq

def box30328_22_gram121 : Tree 12 := .close 2 0x21707250
private theorem box30328_22_gram121_checked : box30328_22_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram121_run (by decide +kernel)

private def box30328_22_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram120_right.bind (run row30328Orientation.signs 6 0x50a7a075a073a07272507230))).map Grid.toRows)
private def box30328_22_gram122_run0 : Option (Grid 12) := box30328_22_gram122_run0Rows.map Grid.ofRows
private theorem box30328_22_gram122_run0_eq : (box30328_22_gram120_right.bind (run row30328Orientation.signs 6 0x50a7a075a073a07272507230)) = box30328_22_gram122_run0 := by decide +kernel

private theorem box30328_22_gram122_run : box30328_22_gram120_right.bind (run row30328Orientation.signs 6 0x50a7a075a073a07272507230) = box30328_22_gram122_run0 :=
  box30328_22_gram122_run0_eq

def box30328_22_gram122 : Tree 12 := .close 6 0x50a7a075a073a07272507230
private theorem box30328_22_gram122_checked : box30328_22_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram122_run (by decide +kernel)

def box30328_22_gram120 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (128174959840615) box30328_22_gram121 box30328_22_gram122
private theorem box30328_22_gram120_checked : box30328_22_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram116_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram120_run box30328_22_gram120_left_eq box30328_22_gram120_right_eq box30328_22_gram121_checked box30328_22_gram122_checked

def box30328_22_gram116 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (82539853424829) box30328_22_gram117 box30328_22_gram120
private theorem box30328_22_gram116_checked : box30328_22_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram115_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram116_run box30328_22_gram116_left_eq box30328_22_gram116_right_eq box30328_22_gram117_checked box30328_22_gram120_checked

private def box30328_22_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram115_right.bind (run row30328Orientation.signs 27 0x75305320321053b731b750b7b0a7a0b5b3a5b1a571a5b0a5b073a3b7a1b7a0b7b3a7b3a571a5b0a5ba75a372a07272a0532071203120))).map Grid.toRows)
private def box30328_22_gram123_run0 : Option (Grid 12) := box30328_22_gram123_run0Rows.map Grid.ofRows
private theorem box30328_22_gram123_run0_eq : (box30328_22_gram115_right.bind (run row30328Orientation.signs 27 0x75305320321053b731b750b7b0a7a0b5b3a5b1a571a5b0a5b073a3b7a1b7a0b7b3a7b3a571a5b0a5ba75a372a07272a0532071203120)) = box30328_22_gram123_run0 := by decide +kernel

private theorem box30328_22_gram123_run : box30328_22_gram115_right.bind (run row30328Orientation.signs 27 0x75305320321053b731b750b7b0a7a0b5b3a5b1a571a5b0a5b073a3b7a1b7a0b7b3a7b3a571a5b0a5ba75a372a07272a0532071203120) = box30328_22_gram123_run0 :=
  box30328_22_gram123_run0_eq

def box30328_22_gram123 : Tree 12 := .close 27 0x75305320321053b731b750b7b0a7a0b5b3a5b1a571a5b0a5b073a3b7a1b7a0b7b3a7b3a571a5b0a5ba75a372a07272a0532071203120
private theorem box30328_22_gram123_checked : box30328_22_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram115_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram123_run (by decide +kernel)

def box30328_22_gram115 : Tree 12 := .split 16 0x53a7a372a072327072a0a07272a0a07272a0a07272a0a07272a0a07272a0a072 5 7 (-145365376474197) box30328_22_gram116 box30328_22_gram123
private theorem box30328_22_gram115_checked : box30328_22_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram115_run box30328_22_gram115_left_eq box30328_22_gram115_right_eq box30328_22_gram116_checked box30328_22_gram123_checked

private def box30328_22_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram114_right.bind (run row30328Orientation.signs 32 0x805353b7b3a5a372a072607272a03270a07272a0532053b7b3a56572a372a07272a032705320a07272a03270a07272a0a07253a772a6a073a672a37232707230))).map Grid.toRows)
private def box30328_22_gram124_run0 : Option (Grid 12) := box30328_22_gram124_run0Rows.map Grid.ofRows
private theorem box30328_22_gram124_run0_eq : (box30328_22_gram114_right.bind (run row30328Orientation.signs 32 0x805353b7b3a5a372a072607272a03270a07272a0532053b7b3a56572a372a07272a032705320a07272a03270a07272a0a07253a772a6a073a672a37232707230)) = box30328_22_gram124_run0 := by decide +kernel

private theorem box30328_22_gram124_run : box30328_22_gram114_right.bind (run row30328Orientation.signs 32 0x805353b7b3a5a372a072607272a03270a07272a0532053b7b3a56572a372a07272a032705320a07272a03270a07272a0a07253a772a6a073a672a37232707230) = box30328_22_gram124_run0 :=
  box30328_22_gram124_run0_eq

private def box30328_22_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram124_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram124_left : Option (Grid 12) := box30328_22_gram124_leftRows.map Grid.ofRows
private theorem box30328_22_gram124_left_eq : splitChild? row30328Orientation.signs box30328_22_gram124_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram124_left := by decide +kernel

private def box30328_22_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram124_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram124_right : Option (Grid 12) := box30328_22_gram124_rightRows.map Grid.ofRows
private theorem box30328_22_gram124_right_eq : splitChild? row30328Orientation.signs box30328_22_gram124_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram124_right := by decide +kernel

private def box30328_22_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram124_left.bind (run row30328Orientation.signs 32 0x50866583607386538053637260727260762065205320321063b853b7b3a560738653657263726072315232505320312063b8a3b753b7b3a5ba75a37272a0327086505320))).map Grid.toRows)
private def box30328_22_gram125_run0 : Option (Grid 12) := box30328_22_gram125_run0Rows.map Grid.ofRows
private theorem box30328_22_gram125_run0_eq : (box30328_22_gram124_left.bind (run row30328Orientation.signs 32 0x50866583607386538053637260727260762065205320321063b853b7b3a560738653657263726072315232505320312063b8a3b753b7b3a5ba75a37272a0327086505320)) = box30328_22_gram125_run0 := by decide +kernel

private def box30328_22_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram125_run0.bind (run row30328Orientation.signs 2 0x50866583))).map Grid.toRows)
private def box30328_22_gram125_run32 : Option (Grid 12) := box30328_22_gram125_run32Rows.map Grid.ofRows
private theorem box30328_22_gram125_run32_eq : (box30328_22_gram125_run0.bind (run row30328Orientation.signs 2 0x50866583)) = box30328_22_gram125_run32 := by decide +kernel

private theorem box30328_22_gram125_run : box30328_22_gram124_left.bind (run row30328Orientation.signs 34 0x50866583607386538053637260727260762065205320321063b853b7b3a560738653657263726072315232505320312063b8a3b753b7b3a5ba75a37272a0327086505320) = box30328_22_gram125_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x50866583607386538053637260727260762065205320321063b853b7b3a560738653657263726072315232505320312063b8a3b753b7b3a5ba75a37272a0327086505320 box30328_22_gram125_run0_eq (box30328_22_gram125_run32_eq)

def box30328_22_gram125 : Tree 12 := .close 34 0x50866583607386538053637260727260762065205320321063b853b7b3a560738653657263726072315232505320312063b8a3b753b7b3a5ba75a37272a0327086505320
private theorem box30328_22_gram125_checked : box30328_22_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram124_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram125_run (by decide +kernel)

private def box30328_22_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram124_right.bind (run row30328Orientation.signs 12 0x75305320321053b731b7b3a7b3a571a5ba75a13271203120))).map Grid.toRows)
private def box30328_22_gram126_run0 : Option (Grid 12) := box30328_22_gram126_run0Rows.map Grid.ofRows
private theorem box30328_22_gram126_run0_eq : (box30328_22_gram124_right.bind (run row30328Orientation.signs 12 0x75305320321053b731b7b3a7b3a571a5ba75a13271203120)) = box30328_22_gram126_run0 := by decide +kernel

private theorem box30328_22_gram126_run : box30328_22_gram124_right.bind (run row30328Orientation.signs 12 0x75305320321053b731b7b3a7b3a571a5ba75a13271203120) = box30328_22_gram126_run0 :=
  box30328_22_gram126_run0_eq

def box30328_22_gram126 : Tree 12 := .close 12 0x75305320321053b731b7b3a7b3a571a5ba75a13271203120
private theorem box30328_22_gram126_checked : box30328_22_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram124_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram126_run (by decide +kernel)

def box30328_22_gram124 : Tree 12 := .split 32 0x805353b7b3a5a372a072607272a03270a07272a0532053b7b3a56572a372a07272a032705320a07272a03270a07272a0a07253a772a6a073a672a37232707230 5 7 (-145365376474197) box30328_22_gram125 box30328_22_gram126
private theorem box30328_22_gram124_checked : box30328_22_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram114_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram124_run box30328_22_gram124_left_eq box30328_22_gram124_right_eq box30328_22_gram125_checked box30328_22_gram126_checked

def box30328_22_gram114 : Tree 12 := .split 1 0x2150 0 7 (139583736444561) box30328_22_gram115 box30328_22_gram124
private theorem box30328_22_gram114_checked : box30328_22_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram114_run box30328_22_gram114_left_eq box30328_22_gram114_right_eq box30328_22_gram115_checked box30328_22_gram124_checked

private def box30328_22_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram113_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_22_gram127_run0 : Option (Grid 12) := box30328_22_gram127_run0Rows.map Grid.ofRows
private theorem box30328_22_gram127_run0_eq : (box30328_22_gram113_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_22_gram127_run0 := by decide +kernel

private theorem box30328_22_gram127_run : box30328_22_gram113_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_22_gram127_run0 :=
  box30328_22_gram127_run0_eq

private def box30328_22_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram127_run0 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram127_left : Option (Grid 12) := box30328_22_gram127_leftRows.map Grid.ofRows
private theorem box30328_22_gram127_left_eq : splitChild? row30328Orientation.signs box30328_22_gram127_run0 0 0 0 7 (139583736444561) false = box30328_22_gram127_left := by decide +kernel

private def box30328_22_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram127_run0 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram127_right : Option (Grid 12) := box30328_22_gram127_rightRows.map Grid.ofRows
private theorem box30328_22_gram127_right_eq : splitChild? row30328Orientation.signs box30328_22_gram127_run0 0 0 0 7 (139583736444561) true = box30328_22_gram127_right := by decide +kernel

private theorem box30328_22_gram128_run : box30328_22_gram127_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram127_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram127_left

private def box30328_22_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram127_left 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram128_left : Option (Grid 12) := box30328_22_gram128_leftRows.map Grid.ofRows
private theorem box30328_22_gram128_left_eq : splitChild? row30328Orientation.signs box30328_22_gram127_left 0 0 5 7 (-145365376474197) false = box30328_22_gram128_left := by decide +kernel

private def box30328_22_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram127_left 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram128_right : Option (Grid 12) := box30328_22_gram128_rightRows.map Grid.ofRows
private theorem box30328_22_gram128_right_eq : splitChild? row30328Orientation.signs box30328_22_gram127_left 0 0 5 7 (-145365376474197) true = box30328_22_gram128_right := by decide +kernel

private def box30328_22_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram128_left.bind (run row30328Orientation.signs 8 0x72a071a5a07272a0a1b7ba75a0727120))).map Grid.toRows)
private def box30328_22_gram129_run0 : Option (Grid 12) := box30328_22_gram129_run0Rows.map Grid.ofRows
private theorem box30328_22_gram129_run0_eq : (box30328_22_gram128_left.bind (run row30328Orientation.signs 8 0x72a071a5a07272a0a1b7ba75a0727120)) = box30328_22_gram129_run0 := by decide +kernel

private theorem box30328_22_gram129_run : box30328_22_gram128_left.bind (run row30328Orientation.signs 8 0x72a071a5a07272a0a1b7ba75a0727120) = box30328_22_gram129_run0 :=
  box30328_22_gram129_run0_eq

private def box30328_22_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram129_run0 0 0 0 5 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram129_left : Option (Grid 12) := box30328_22_gram129_leftRows.map Grid.ofRows
private theorem box30328_22_gram129_left_eq : splitChild? row30328Orientation.signs box30328_22_gram129_run0 0 0 0 5 (105357406632722) false = box30328_22_gram129_left := by decide +kernel

private def box30328_22_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram129_run0 0 0 0 5 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram129_right : Option (Grid 12) := box30328_22_gram129_rightRows.map Grid.ofRows
private theorem box30328_22_gram129_right_eq : splitChild? row30328Orientation.signs box30328_22_gram129_run0 0 0 0 5 (105357406632722) true = box30328_22_gram129_right := by decide +kernel

private def box30328_22_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram129_left.bind (run row30328Orientation.signs 15 0x53a771a5a3723270a1b77120721071a5a1b77120721071a5a1b771202150))).map Grid.toRows)
private def box30328_22_gram130_run0 : Option (Grid 12) := box30328_22_gram130_run0Rows.map Grid.ofRows
private theorem box30328_22_gram130_run0_eq : (box30328_22_gram129_left.bind (run row30328Orientation.signs 15 0x53a771a5a3723270a1b77120721071a5a1b77120721071a5a1b771202150)) = box30328_22_gram130_run0 := by decide +kernel

private theorem box30328_22_gram130_run : box30328_22_gram129_left.bind (run row30328Orientation.signs 15 0x53a771a5a3723270a1b77120721071a5a1b77120721071a5a1b771202150) = box30328_22_gram130_run0 :=
  box30328_22_gram130_run0_eq

private def box30328_22_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram130_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram130_left : Option (Grid 12) := box30328_22_gram130_leftRows.map Grid.ofRows
private theorem box30328_22_gram130_left_eq : splitChild? row30328Orientation.signs box30328_22_gram130_run0 0 0 0 7 (128174959840615) false = box30328_22_gram130_left := by decide +kernel

private def box30328_22_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram130_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram130_right : Option (Grid 12) := box30328_22_gram130_rightRows.map Grid.ofRows
private theorem box30328_22_gram130_right_eq : splitChild? row30328Orientation.signs box30328_22_gram130_run0 0 0 0 7 (128174959840615) true = box30328_22_gram130_right := by decide +kernel

private def box30328_22_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram130_left.bind (run row30328Orientation.signs 10 0xb075b073b3a2b052b27132702170725071507120))).map Grid.toRows)
private def box30328_22_gram131_run0 : Option (Grid 12) := box30328_22_gram131_run0Rows.map Grid.ofRows
private theorem box30328_22_gram131_run0_eq : (box30328_22_gram130_left.bind (run row30328Orientation.signs 10 0xb075b073b3a2b052b27132702170725071507120)) = box30328_22_gram131_run0 := by decide +kernel

private theorem box30328_22_gram131_run : box30328_22_gram130_left.bind (run row30328Orientation.signs 10 0xb075b073b3a2b052b27132702170725071507120) = box30328_22_gram131_run0 :=
  box30328_22_gram131_run0_eq

def box30328_22_gram131 : Tree 12 := .close 10 0xb075b073b3a2b052b27132702170725071507120
private theorem box30328_22_gram131_checked : box30328_22_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram130_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram131_run (by decide +kernel)

private def box30328_22_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram130_right.bind (run row30328Orientation.signs 32 0x80b660b5b0a5a0756583b0738653805363a26372a072607265b0b3a072a032a0a2708650532053b7b3a5b0a5b073a0738073b3a26572a372a072607232707250723053207210))).map Grid.toRows)
private def box30328_22_gram132_run0 : Option (Grid 12) := box30328_22_gram132_run0Rows.map Grid.ofRows
private theorem box30328_22_gram132_run0_eq : (box30328_22_gram130_right.bind (run row30328Orientation.signs 32 0x80b660b5b0a5a0756583b0738653805363a26372a072607265b0b3a072a032a0a2708650532053b7b3a5b0a5b073a0738073b3a26572a372a072607232707250723053207210)) = box30328_22_gram132_run0 := by decide +kernel

private def box30328_22_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram132_run0.bind (run row30328Orientation.signs 3 0x80b660b5b0a5))).map Grid.toRows)
private def box30328_22_gram132_run32 : Option (Grid 12) := box30328_22_gram132_run32Rows.map Grid.ofRows
private theorem box30328_22_gram132_run32_eq : (box30328_22_gram132_run0.bind (run row30328Orientation.signs 3 0x80b660b5b0a5)) = box30328_22_gram132_run32 := by decide +kernel

private theorem box30328_22_gram132_run : box30328_22_gram130_right.bind (run row30328Orientation.signs 35 0x80b660b5b0a5a0756583b0738653805363a26372a072607265b0b3a072a032a0a2708650532053b7b3a5b0a5b073a0738073b3a26572a372a072607232707250723053207210) = box30328_22_gram132_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x80b660b5b0a5a0756583b0738653805363a26372a072607265b0b3a072a032a0a2708650532053b7b3a5b0a5b073a0738073b3a26572a372a072607232707250723053207210 box30328_22_gram132_run0_eq (box30328_22_gram132_run32_eq)

def box30328_22_gram132 : Tree 12 := .close 35 0x80b660b5b0a5a0756583b0738653805363a26372a072607265b0b3a072a032a0a2708650532053b7b3a5b0a5b073a0738073b3a26572a372a072607232707250723053207210
private theorem box30328_22_gram132_checked : box30328_22_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram130_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram132_run (by decide +kernel)

def box30328_22_gram130 : Tree 12 := .split 15 0x53a771a5a3723270a1b77120721071a5a1b77120721071a5a1b771202150 0 7 (128174959840615) box30328_22_gram131 box30328_22_gram132
private theorem box30328_22_gram130_checked : box30328_22_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram129_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram130_run box30328_22_gram130_left_eq box30328_22_gram130_right_eq box30328_22_gram131_checked box30328_22_gram132_checked

private def box30328_22_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram129_right.bind (run row30328Orientation.signs 5 0x71a5a1b7712031202150))).map Grid.toRows)
private def box30328_22_gram133_run0 : Option (Grid 12) := box30328_22_gram133_run0Rows.map Grid.ofRows
private theorem box30328_22_gram133_run0_eq : (box30328_22_gram129_right.bind (run row30328Orientation.signs 5 0x71a5a1b7712031202150)) = box30328_22_gram133_run0 := by decide +kernel

private theorem box30328_22_gram133_run : box30328_22_gram129_right.bind (run row30328Orientation.signs 5 0x71a5a1b7712031202150) = box30328_22_gram133_run0 :=
  box30328_22_gram133_run0_eq

private def box30328_22_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram133_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram133_left : Option (Grid 12) := box30328_22_gram133_leftRows.map Grid.ofRows
private theorem box30328_22_gram133_left_eq : splitChild? row30328Orientation.signs box30328_22_gram133_run0 0 0 0 7 (128174959840615) false = box30328_22_gram133_left := by decide +kernel

private def box30328_22_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram133_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram133_right : Option (Grid 12) := box30328_22_gram133_rightRows.map Grid.ofRows
private theorem box30328_22_gram133_right_eq : splitChild? row30328Orientation.signs box30328_22_gram133_run0 0 0 0 7 (128174959840615) true = box30328_22_gram133_right := by decide +kernel

private def box30328_22_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram133_left.bind (run row30328Orientation.signs 32 0xb2656583b273865372536372b352725165b053708650715071305320321053b731b7b3a5b073a3726072b3a032705320721053a7b1a571a5a175b073b3a2a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_22_gram134_run0 : Option (Grid 12) := box30328_22_gram134_run0Rows.map Grid.ofRows
private theorem box30328_22_gram134_run0_eq : (box30328_22_gram133_left.bind (run row30328Orientation.signs 32 0xb2656583b273865372536372b352725165b053708650715071305320321053b731b7b3a5b073a3726072b3a032705320721053a7b1a571a5a175b073b3a2a372a172a072b052b271327071207210)) = box30328_22_gram134_run0 := by decide +kernel

private def box30328_22_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram134_run0.bind (run row30328Orientation.signs 7 0xb2656583b273865372536372b352))).map Grid.toRows)
private def box30328_22_gram134_run32 : Option (Grid 12) := box30328_22_gram134_run32Rows.map Grid.ofRows
private theorem box30328_22_gram134_run32_eq : (box30328_22_gram134_run0.bind (run row30328Orientation.signs 7 0xb2656583b273865372536372b352)) = box30328_22_gram134_run32 := by decide +kernel

private theorem box30328_22_gram134_run : box30328_22_gram133_left.bind (run row30328Orientation.signs 39 0xb2656583b273865372536372b352725165b053708650715071305320321053b731b7b3a5b073a3726072b3a032705320721053a7b1a571a5a175b073b3a2a372a172a072b052b271327071207210) = box30328_22_gram134_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xb2656583b273865372536372b352725165b053708650715071305320321053b731b7b3a5b073a3726072b3a032705320721053a7b1a571a5a175b073b3a2a372a172a072b052b271327071207210 box30328_22_gram134_run0_eq (box30328_22_gram134_run32_eq)

def box30328_22_gram134 : Tree 12 := .close 39 0xb2656583b273865372536372b352725165b053708650715071305320321053b731b7b3a5b073a3726072b3a032705320721053a7b1a571a5a175b073b3a2a372a172a072b052b271327071207210
private theorem box30328_22_gram134_checked : box30328_22_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram133_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram134_run (by decide +kernel)

private def box30328_22_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram133_right.bind (run row30328Orientation.signs 32 0x658363727632653265b05310321063b853b7b073b352b052865031505320b210321053b731b7b3a5b1a571a5a1756572a372607272a05320a120712053a7b2a7b0a7a0738073a372a072327072507230))).map Grid.toRows)
private def box30328_22_gram135_run0 : Option (Grid 12) := box30328_22_gram135_run0Rows.map Grid.ofRows
private theorem box30328_22_gram135_run0_eq : (box30328_22_gram133_right.bind (run row30328Orientation.signs 32 0x658363727632653265b05310321063b853b7b073b352b052865031505320b210321053b731b7b3a5b1a571a5a1756572a372607272a05320a120712053a7b2a7b0a7a0738073a372a072327072507230)) = box30328_22_gram135_run0 := by decide +kernel

private def box30328_22_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram135_run0.bind (run row30328Orientation.signs 8 0x658363727632653265b05310321063b8))).map Grid.toRows)
private def box30328_22_gram135_run32 : Option (Grid 12) := box30328_22_gram135_run32Rows.map Grid.ofRows
private theorem box30328_22_gram135_run32_eq : (box30328_22_gram135_run0.bind (run row30328Orientation.signs 8 0x658363727632653265b05310321063b8)) = box30328_22_gram135_run32 := by decide +kernel

private theorem box30328_22_gram135_run : box30328_22_gram133_right.bind (run row30328Orientation.signs 40 0x658363727632653265b05310321063b853b7b073b352b052865031505320b210321053b731b7b3a5b1a571a5a1756572a372607272a05320a120712053a7b2a7b0a7a0738073a372a072327072507230) = box30328_22_gram135_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x658363727632653265b05310321063b853b7b073b352b052865031505320b210321053b731b7b3a5b1a571a5a1756572a372607272a05320a120712053a7b2a7b0a7a0738073a372a072327072507230 box30328_22_gram135_run0_eq (box30328_22_gram135_run32_eq)

def box30328_22_gram135 : Tree 12 := .close 40 0x658363727632653265b05310321063b853b7b073b352b052865031505320b210321053b731b7b3a5b1a571a5a1756572a372607272a05320a120712053a7b2a7b0a7a0738073a372a072327072507230
private theorem box30328_22_gram135_checked : box30328_22_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram133_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram135_run (by decide +kernel)

def box30328_22_gram133 : Tree 12 := .split 5 0x71a5a1b7712031202150 0 7 (128174959840615) box30328_22_gram134 box30328_22_gram135
private theorem box30328_22_gram133_checked : box30328_22_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram129_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram133_run box30328_22_gram133_left_eq box30328_22_gram133_right_eq box30328_22_gram134_checked box30328_22_gram135_checked

def box30328_22_gram129 : Tree 12 := .split 8 0x72a071a5a07272a0a1b7ba75a0727120 0 5 (105357406632722) box30328_22_gram130 box30328_22_gram133
private theorem box30328_22_gram129_checked : box30328_22_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram128_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram129_run box30328_22_gram129_left_eq box30328_22_gram129_right_eq box30328_22_gram130_checked box30328_22_gram133_checked

private def box30328_22_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram128_right.bind (run row30328Orientation.signs 31 0x537075305320321053b731b7b3a5a3725320321031b7b3a5a37232705320721053a7b1a571a5a175a37232707210a1b771a572a0a1b7b3a7ba75a0727120))).map Grid.toRows)
private def box30328_22_gram136_run0 : Option (Grid 12) := box30328_22_gram136_run0Rows.map Grid.ofRows
private theorem box30328_22_gram136_run0_eq : (box30328_22_gram128_right.bind (run row30328Orientation.signs 31 0x537075305320321053b731b7b3a5a3725320321031b7b3a5a37232705320721053a7b1a571a5a175a37232707210a1b771a572a0a1b7b3a7ba75a0727120)) = box30328_22_gram136_run0 := by decide +kernel

private theorem box30328_22_gram136_run : box30328_22_gram128_right.bind (run row30328Orientation.signs 31 0x537075305320321053b731b7b3a5a3725320321031b7b3a5a37232705320721053a7b1a571a5a175a37232707210a1b771a572a0a1b7b3a7ba75a0727120) = box30328_22_gram136_run0 :=
  box30328_22_gram136_run0_eq

def box30328_22_gram136 : Tree 12 := .close 31 0x537075305320321053b731b7b3a5a3725320321031b7b3a5a37232705320721053a7b1a571a5a175a37232707210a1b771a572a0a1b7b3a7ba75a0727120
private theorem box30328_22_gram136_checked : box30328_22_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram128_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram136_run (by decide +kernel)

def box30328_22_gram128 : Tree 12 := .split 0 0x0 5 7 (-145365376474197) box30328_22_gram129 box30328_22_gram136
private theorem box30328_22_gram128_checked : box30328_22_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram127_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram128_run box30328_22_gram128_left_eq box30328_22_gram128_right_eq box30328_22_gram129_checked box30328_22_gram136_checked

private def box30328_22_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram127_right.bind (run row30328Orientation.signs 23 0x72a032706572a072607272a053a7a07272a0a372a07272a03270a07272a0a07272a0a07272a6a0738073a6727230))).map Grid.toRows)
private def box30328_22_gram137_run0 : Option (Grid 12) := box30328_22_gram137_run0Rows.map Grid.ofRows
private theorem box30328_22_gram137_run0_eq : (box30328_22_gram127_right.bind (run row30328Orientation.signs 23 0x72a032706572a072607272a053a7a07272a0a372a07272a03270a07272a0a07272a0a07272a6a0738073a6727230)) = box30328_22_gram137_run0 := by decide +kernel

private theorem box30328_22_gram137_run : box30328_22_gram127_right.bind (run row30328Orientation.signs 23 0x72a032706572a072607272a053a7a07272a0a372a07272a03270a07272a0a07272a0a07272a6a0738073a6727230) = box30328_22_gram137_run0 :=
  box30328_22_gram137_run0_eq

private def box30328_22_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram137_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram137_left : Option (Grid 12) := box30328_22_gram137_leftRows.map Grid.ofRows
private theorem box30328_22_gram137_left_eq : splitChild? row30328Orientation.signs box30328_22_gram137_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram137_left := by decide +kernel

private def box30328_22_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram137_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram137_right : Option (Grid 12) := box30328_22_gram137_rightRows.map Grid.ofRows
private theorem box30328_22_gram137_right_eq : splitChild? row30328Orientation.signs box30328_22_gram137_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram137_right := by decide +kernel

private def box30328_22_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram137_left.bind (run row30328Orientation.signs 32 0x70636372607232707260762063b8607386b0b3a08650652063b860738053b05286506520b21063b853b7b073607380538052b3a08650823063b853b782b68053b052b3a086505320b21053b7b073b3a2a3726372a072b0526052b2a7b2a5ba756572))).map Grid.toRows)
private def box30328_22_gram138_run0 : Option (Grid 12) := box30328_22_gram138_run0Rows.map Grid.ofRows
private theorem box30328_22_gram138_run0_eq : (box30328_22_gram137_left.bind (run row30328Orientation.signs 32 0x70636372607232707260762063b8607386b0b3a08650652063b860738053b05286506520b21063b853b7b073607380538052b3a08650823063b853b782b68053b052b3a086505320b21053b7b073b3a2a3726372a072b0526052b2a7b2a5ba756572)) = box30328_22_gram138_run0 := by decide +kernel

private def box30328_22_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram138_run0.bind (run row30328Orientation.signs 17 0x70636372607232707260762063b8607386b0b3a08650652063b860738053b0528650))).map Grid.toRows)
private def box30328_22_gram138_run32 : Option (Grid 12) := box30328_22_gram138_run32Rows.map Grid.ofRows
private theorem box30328_22_gram138_run32_eq : (box30328_22_gram138_run0.bind (run row30328Orientation.signs 17 0x70636372607232707260762063b8607386b0b3a08650652063b860738053b0528650)) = box30328_22_gram138_run32 := by decide +kernel

private theorem box30328_22_gram138_run : box30328_22_gram137_left.bind (run row30328Orientation.signs 49 0x70636372607232707260762063b8607386b0b3a08650652063b860738053b05286506520b21063b853b7b073607380538052b3a08650823063b853b782b68053b052b3a086505320b21053b7b073b3a2a3726372a072b0526052b2a7b2a5ba756572) = box30328_22_gram138_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x70636372607232707260762063b8607386b0b3a08650652063b860738053b05286506520b21063b853b7b073607380538052b3a08650823063b853b782b68053b052b3a086505320b21053b7b073b3a2a3726372a072b0526052b2a7b2a5ba756572 box30328_22_gram138_run0_eq (box30328_22_gram138_run32_eq)

def box30328_22_gram138 : Tree 12 := .close 49 0x70636372607232707260762063b8607386b0b3a08650652063b860738053b05286506520b21063b853b7b073607380538052b3a08650823063b853b782b68053b052b3a086505320b21053b7b073b3a2a3726372a072b0526052b2a7b2a5ba756572
private theorem box30328_22_gram138_checked : box30328_22_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram137_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram138_run (by decide +kernel)

private def box30328_22_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram137_right.bind (run row30328Orientation.signs 32 0x652060b8658780b687656583b07360738753805363726072b352b052653286b072a08650a23065205320b210321063b8a3b753b731b7b3a571a5b073607380536372b0528650532063b8a3b753b7a1b765a7b3a7b2a7b2a6b3a5ba75a3723270865053207120))).map Grid.toRows)
private def box30328_22_gram139_run0 : Option (Grid 12) := box30328_22_gram139_run0Rows.map Grid.ofRows
private theorem box30328_22_gram139_run0_eq : (box30328_22_gram137_right.bind (run row30328Orientation.signs 32 0x652060b8658780b687656583b07360738753805363726072b352b052653286b072a08650a23065205320b210321063b8a3b753b731b7b3a571a5b073607380536372b0528650532063b8a3b753b7a1b765a7b3a7b2a7b2a6b3a5ba75a3723270865053207120)) = box30328_22_gram139_run0 := by decide +kernel

private def box30328_22_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram139_run0.bind (run row30328Orientation.signs 19 0x652060b8658780b687656583b07360738753805363726072b352b052653286b072a08650a230))).map Grid.toRows)
private def box30328_22_gram139_run32 : Option (Grid 12) := box30328_22_gram139_run32Rows.map Grid.ofRows
private theorem box30328_22_gram139_run32_eq : (box30328_22_gram139_run0.bind (run row30328Orientation.signs 19 0x652060b8658780b687656583b07360738753805363726072b352b052653286b072a08650a230)) = box30328_22_gram139_run32 := by decide +kernel

private theorem box30328_22_gram139_run : box30328_22_gram137_right.bind (run row30328Orientation.signs 51 0x652060b8658780b687656583b07360738753805363726072b352b052653286b072a08650a23065205320b210321063b8a3b753b731b7b3a571a5b073607380536372b0528650532063b8a3b753b7a1b765a7b3a7b2a7b2a6b3a5ba75a3723270865053207120) = box30328_22_gram139_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x652060b8658780b687656583b07360738753805363726072b352b052653286b072a08650a23065205320b210321063b8a3b753b731b7b3a571a5b073607380536372b0528650532063b8a3b753b7a1b765a7b3a7b2a7b2a6b3a5ba75a3723270865053207120 box30328_22_gram139_run0_eq (box30328_22_gram139_run32_eq)

def box30328_22_gram139 : Tree 12 := .close 51 0x652060b8658780b687656583b07360738753805363726072b352b052653286b072a08650a23065205320b210321063b8a3b753b731b7b3a571a5b073607380536372b0528650532063b8a3b753b7a1b765a7b3a7b2a7b2a6b3a5ba75a3723270865053207120
private theorem box30328_22_gram139_checked : box30328_22_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram137_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram139_run (by decide +kernel)

def box30328_22_gram137 : Tree 12 := .split 23 0x72a032706572a072607272a053a7a07272a0a372a07272a03270a07272a0a07272a0a07272a6a0738073a6727230 5 7 (-145365376474197) box30328_22_gram138 box30328_22_gram139
private theorem box30328_22_gram137_checked : box30328_22_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram137_run box30328_22_gram137_left_eq box30328_22_gram137_right_eq box30328_22_gram138_checked box30328_22_gram139_checked

def box30328_22_gram127 : Tree 12 := .split 2 0x31202150 0 7 (139583736444561) box30328_22_gram128 box30328_22_gram137
private theorem box30328_22_gram127_checked : box30328_22_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram113_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram127_run box30328_22_gram127_left_eq box30328_22_gram127_right_eq box30328_22_gram128_checked box30328_22_gram137_checked

def box30328_22_gram113 : Tree 12 := .split 2 0x65a7ba75 0 5 (93948630028776) box30328_22_gram114 box30328_22_gram127
theorem box30328_22_gram113_checked : box30328_22_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram91_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram113_run box30328_22_gram113_left_eq box30328_22_gram113_right_eq box30328_22_gram114_checked box30328_22_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
