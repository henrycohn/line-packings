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
private theorem box30328_22_gram527_run : box30328_22_gram473_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram473_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram473_right

private def box30328_22_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram473_right 0 0 0 7 (162401289652454) false).map Grid.toRows)
private def box30328_22_gram527_left : Option (Grid 12) := box30328_22_gram527_leftRows.map Grid.ofRows
private theorem box30328_22_gram527_left_eq : splitChild? row30328Orientation.signs box30328_22_gram473_right 0 0 0 7 (162401289652454) false = box30328_22_gram527_left := by decide +kernel

private def box30328_22_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram473_right 0 0 0 7 (162401289652454) true).map Grid.toRows)
private def box30328_22_gram527_right : Option (Grid 12) := box30328_22_gram527_rightRows.map Grid.ofRows
private theorem box30328_22_gram527_right_eq : splitChild? row30328Orientation.signs box30328_22_gram473_right 0 0 0 7 (162401289652454) true = box30328_22_gram527_right := by decide +kernel

private theorem box30328_22_gram528_run : box30328_22_gram527_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram527_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram527_left

private def box30328_22_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram527_left 0 0 5 7 (-166255716338878) false).map Grid.toRows)
private def box30328_22_gram528_left : Option (Grid 12) := box30328_22_gram528_leftRows.map Grid.ofRows
private theorem box30328_22_gram528_left_eq : splitChild? row30328Orientation.signs box30328_22_gram527_left 0 0 5 7 (-166255716338878) false = box30328_22_gram528_left := by decide +kernel

private def box30328_22_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram527_left 0 0 5 7 (-166255716338878) true).map Grid.toRows)
private def box30328_22_gram528_right : Option (Grid 12) := box30328_22_gram528_rightRows.map Grid.ofRows
private theorem box30328_22_gram528_right_eq : splitChild? row30328Orientation.signs box30328_22_gram527_left 0 0 5 7 (-166255716338878) true = box30328_22_gram528_right := by decide +kernel

private def box30328_22_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram528_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram529_run0 : Option (Grid 12) := box30328_22_gram529_run0Rows.map Grid.ofRows
private theorem box30328_22_gram529_run0_eq : (box30328_22_gram528_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram529_run0 := by decide +kernel

private theorem box30328_22_gram529_run : box30328_22_gram528_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram529_run0 :=
  box30328_22_gram529_run0_eq

def box30328_22_gram529 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram529_checked : box30328_22_gram529.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram528_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram529_run (by decide +kernel)

private theorem box30328_22_gram530_run : box30328_22_gram528_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram528_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram528_right

private def box30328_22_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram528_right 0 0 0 5 (185218842860347) false).map Grid.toRows)
private def box30328_22_gram530_left : Option (Grid 12) := box30328_22_gram530_leftRows.map Grid.ofRows
private theorem box30328_22_gram530_left_eq : splitChild? row30328Orientation.signs box30328_22_gram528_right 0 0 0 5 (185218842860347) false = box30328_22_gram530_left := by decide +kernel

private def box30328_22_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram528_right 0 0 0 5 (185218842860347) true).map Grid.toRows)
private def box30328_22_gram530_right : Option (Grid 12) := box30328_22_gram530_rightRows.map Grid.ofRows
private theorem box30328_22_gram530_right_eq : splitChild? row30328Orientation.signs box30328_22_gram528_right 0 0 0 5 (185218842860347) true = box30328_22_gram530_right := by decide +kernel

private theorem box30328_22_gram531_run : box30328_22_gram530_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram530_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram530_left

private def box30328_22_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram530_left 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram531_left : Option (Grid 12) := box30328_22_gram531_leftRows.map Grid.ofRows
private theorem box30328_22_gram531_left_eq : splitChild? row30328Orientation.signs box30328_22_gram530_left 0 0 0 7 (139583736444561) false = box30328_22_gram531_left := by decide +kernel

private def box30328_22_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram530_left 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram531_right : Option (Grid 12) := box30328_22_gram531_rightRows.map Grid.ofRows
private theorem box30328_22_gram531_right_eq : splitChild? row30328Orientation.signs box30328_22_gram530_left 0 0 0 7 (139583736444561) true = box30328_22_gram531_right := by decide +kernel

private def box30328_22_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram531_left.bind (run row30328Orientation.signs 2 0xa0b5b0a5))).map Grid.toRows)
private def box30328_22_gram532_run0 : Option (Grid 12) := box30328_22_gram532_run0Rows.map Grid.ofRows
private theorem box30328_22_gram532_run0_eq : (box30328_22_gram531_left.bind (run row30328Orientation.signs 2 0xa0b5b0a5)) = box30328_22_gram532_run0 := by decide +kernel

private theorem box30328_22_gram532_run : box30328_22_gram531_left.bind (run row30328Orientation.signs 2 0xa0b5b0a5) = box30328_22_gram532_run0 :=
  box30328_22_gram532_run0_eq

private def box30328_22_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram532_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram532_left : Option (Grid 12) := box30328_22_gram532_leftRows.map Grid.ofRows
private theorem box30328_22_gram532_left_eq : splitChild? row30328Orientation.signs box30328_22_gram532_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram532_left := by decide +kernel

private def box30328_22_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram532_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram532_right : Option (Grid 12) := box30328_22_gram532_rightRows.map Grid.ofRows
private theorem box30328_22_gram532_right_eq : splitChild? row30328Orientation.signs box30328_22_gram532_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram532_right := by decide +kernel

private def box30328_22_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram532_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram533_run0 : Option (Grid 12) := box30328_22_gram533_run0Rows.map Grid.ofRows
private theorem box30328_22_gram533_run0_eq : (box30328_22_gram532_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram533_run0 := by decide +kernel

private theorem box30328_22_gram533_run : box30328_22_gram532_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram533_run0 :=
  box30328_22_gram533_run0_eq

def box30328_22_gram533 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram533_checked : box30328_22_gram533.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram532_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram533_run (by decide +kernel)

private def box30328_22_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram532_right.bind (run row30328Orientation.signs 32 0x7063605263b86587b38786728732873082b686736372805282a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a672a372b0526052a8b087b0b2a072a032a0a2b5a0b5b0a580736572a372b05287b0b2a072a032a0a37065a7b3a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_22_gram534_run0 : Option (Grid 12) := box30328_22_gram534_run0Rows.map Grid.ofRows
private theorem box30328_22_gram534_run0_eq : (box30328_22_gram532_right.bind (run row30328Orientation.signs 32 0x7063605263b86587b38786728732873082b686736372805282a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a672a372b0526052a8b087b0b2a072a032a0a2b5a0b5b0a580736572a372b05287b0b2a072a032a0a37065a7b3a7b0a7a0b5b0a5ba75b075)) = box30328_22_gram534_run0 := by decide +kernel

private def box30328_22_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram534_run0.bind (run row30328Orientation.signs 30 0x7063605263b86587b38786728732873082b686736372805282a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7))).map Grid.toRows)
private def box30328_22_gram534_run32 : Option (Grid 12) := box30328_22_gram534_run32Rows.map Grid.ofRows
private theorem box30328_22_gram534_run32_eq : (box30328_22_gram534_run0.bind (run row30328Orientation.signs 30 0x7063605263b86587b38786728732873082b686736372805282a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7)) = box30328_22_gram534_run32 := by decide +kernel

private theorem box30328_22_gram534_run : box30328_22_gram532_right.bind (run row30328Orientation.signs 62 0x7063605263b86587b38786728732873082b686736372805282a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a672a372b0526052a8b087b0b2a072a032a0a2b5a0b5b0a580736572a372b05287b0b2a072a032a0a37065a7b3a7b0a7a0b5b0a5ba75b075) = box30328_22_gram534_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x7063605263b86587b38786728732873082b686736372805282a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a672a372b0526052a8b087b0b2a072a032a0a2b5a0b5b0a580736572a372b05287b0b2a072a032a0a37065a7b3a7b0a7a0b5b0a5ba75b075 box30328_22_gram534_run0_eq (box30328_22_gram534_run32_eq)

def box30328_22_gram534 : Tree 12 := .close 62 0x7063605263b86587b38786728732873082b686736372805282a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a672a372b0526052a8b087b0b2a072a032a0a2b5a0b5b0a580736572a372b05287b0b2a072a032a0a37065a7b3a7b0a7a0b5b0a5ba75b075
private theorem box30328_22_gram534_checked : box30328_22_gram534.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram532_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram534_run (by decide +kernel)

def box30328_22_gram532 : Tree 12 := .split 2 0xa0b5b0a5 5 7 (-145365376474197) box30328_22_gram533 box30328_22_gram534
private theorem box30328_22_gram532_checked : box30328_22_gram532.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram531_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram532_run box30328_22_gram532_left_eq box30328_22_gram532_right_eq box30328_22_gram533_checked box30328_22_gram534_checked

private def box30328_22_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram531_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram535_run0 : Option (Grid 12) := box30328_22_gram535_run0Rows.map Grid.ofRows
private theorem box30328_22_gram535_run0_eq : (box30328_22_gram531_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram535_run0 := by decide +kernel

private theorem box30328_22_gram535_run : box30328_22_gram531_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram535_run0 :=
  box30328_22_gram535_run0_eq

def box30328_22_gram535 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram535_checked : box30328_22_gram535.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram531_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram535_run (by decide +kernel)

def box30328_22_gram531 : Tree 12 := .split 0 0x0 0 7 (139583736444561) box30328_22_gram532 box30328_22_gram535
private theorem box30328_22_gram531_checked : box30328_22_gram531.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram530_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram531_run box30328_22_gram531_left_eq box30328_22_gram531_right_eq box30328_22_gram532_checked box30328_22_gram535_checked

private def box30328_22_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram530_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram536_run0 : Option (Grid 12) := box30328_22_gram536_run0Rows.map Grid.ofRows
private theorem box30328_22_gram536_run0_eq : (box30328_22_gram530_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram536_run0 := by decide +kernel

private theorem box30328_22_gram536_run : box30328_22_gram530_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram536_run0 :=
  box30328_22_gram536_run0_eq

def box30328_22_gram536 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram536_checked : box30328_22_gram536.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram530_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram536_run (by decide +kernel)

def box30328_22_gram530 : Tree 12 := .split 0 0x0 0 5 (185218842860347) box30328_22_gram531 box30328_22_gram536
private theorem box30328_22_gram530_checked : box30328_22_gram530.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram528_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram530_run box30328_22_gram530_left_eq box30328_22_gram530_right_eq box30328_22_gram531_checked box30328_22_gram536_checked

def box30328_22_gram528 : Tree 12 := .split 0 0x0 5 7 (-166255716338878) box30328_22_gram529 box30328_22_gram530
private theorem box30328_22_gram528_checked : box30328_22_gram528.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram527_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram528_run box30328_22_gram528_left_eq box30328_22_gram528_right_eq box30328_22_gram529_checked box30328_22_gram530_checked

private def box30328_22_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram527_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram537_run0 : Option (Grid 12) := box30328_22_gram537_run0Rows.map Grid.ofRows
private theorem box30328_22_gram537_run0_eq : (box30328_22_gram527_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram537_run0 := by decide +kernel

private theorem box30328_22_gram537_run : box30328_22_gram527_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram537_run0 :=
  box30328_22_gram537_run0_eq

def box30328_22_gram537 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram537_checked : box30328_22_gram537.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram527_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram537_run (by decide +kernel)

def box30328_22_gram527 : Tree 12 := .split 0 0x0 0 7 (162401289652454) box30328_22_gram528 box30328_22_gram537
theorem box30328_22_gram527_checked : box30328_22_gram527.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram473_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram527_run box30328_22_gram527_left_eq box30328_22_gram527_right_eq box30328_22_gram528_checked box30328_22_gram537_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
