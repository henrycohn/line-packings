module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_24_gram575_run : box30328_24_gram521_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram521_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram521_right

private def box30328_24_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram521_right 0 0 0 7 (162951414352494) false).map Grid.toRows)
private def box30328_24_gram575_left : Option (Grid 12) := box30328_24_gram575_leftRows.map Grid.ofRows
private theorem box30328_24_gram575_left_eq : splitChild? row30328Orientation.signs box30328_24_gram521_right 0 0 0 7 (162951414352494) false = box30328_24_gram575_left := by decide +kernel

private def box30328_24_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram521_right 0 0 0 7 (162951414352494) true).map Grid.toRows)
private def box30328_24_gram575_right : Option (Grid 12) := box30328_24_gram575_rightRows.map Grid.ofRows
private theorem box30328_24_gram575_right_eq : splitChild? row30328Orientation.signs box30328_24_gram521_right 0 0 0 7 (162951414352494) true = box30328_24_gram575_right := by decide +kernel

private theorem box30328_24_gram576_run : box30328_24_gram575_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram575_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram575_left

private def box30328_24_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram575_left 0 0 5 7 (-167131380693633) false).map Grid.toRows)
private def box30328_24_gram576_left : Option (Grid 12) := box30328_24_gram576_leftRows.map Grid.ofRows
private theorem box30328_24_gram576_left_eq : splitChild? row30328Orientation.signs box30328_24_gram575_left 0 0 5 7 (-167131380693633) false = box30328_24_gram576_left := by decide +kernel

private def box30328_24_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram575_left 0 0 5 7 (-167131380693633) true).map Grid.toRows)
private def box30328_24_gram576_right : Option (Grid 12) := box30328_24_gram576_rightRows.map Grid.ofRows
private theorem box30328_24_gram576_right_eq : splitChild? row30328Orientation.signs box30328_24_gram575_left 0 0 5 7 (-167131380693633) true = box30328_24_gram576_right := by decide +kernel

private def box30328_24_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram576_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram577_run0 : Option (Grid 12) := box30328_24_gram577_run0Rows.map Grid.ofRows
private theorem box30328_24_gram577_run0_eq : (box30328_24_gram576_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram577_run0 := by decide +kernel

private theorem box30328_24_gram577_run : box30328_24_gram576_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram577_run0 :=
  box30328_24_gram577_run0_eq

def box30328_24_gram577 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram577_checked : box30328_24_gram577.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram576_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram577_run (by decide +kernel)

private def box30328_24_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram576_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_24_gram578_run0 : Option (Grid 12) := box30328_24_gram578_run0Rows.map Grid.ofRows
private theorem box30328_24_gram578_run0_eq : (box30328_24_gram576_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_24_gram578_run0 := by decide +kernel

private theorem box30328_24_gram578_run : box30328_24_gram576_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_24_gram578_run0 :=
  box30328_24_gram578_run0_eq

private def box30328_24_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram578_run0 0 0 0 5 (185678623163833) false).map Grid.toRows)
private def box30328_24_gram578_left : Option (Grid 12) := box30328_24_gram578_leftRows.map Grid.ofRows
private theorem box30328_24_gram578_left_eq : splitChild? row30328Orientation.signs box30328_24_gram578_run0 0 0 0 5 (185678623163833) false = box30328_24_gram578_left := by decide +kernel

private def box30328_24_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram578_run0 0 0 0 5 (185678623163833) true).map Grid.toRows)
private def box30328_24_gram578_right : Option (Grid 12) := box30328_24_gram578_rightRows.map Grid.ofRows
private theorem box30328_24_gram578_right_eq : splitChild? row30328Orientation.signs box30328_24_gram578_run0 0 0 0 5 (185678623163833) true = box30328_24_gram578_right := by decide +kernel

private theorem box30328_24_gram579_run : box30328_24_gram578_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram578_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram578_left

private def box30328_24_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram578_left 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram579_left : Option (Grid 12) := box30328_24_gram579_leftRows.map Grid.ofRows
private theorem box30328_24_gram579_left_eq : splitChild? row30328Orientation.signs box30328_24_gram578_left 0 0 0 7 (140224205541154) false = box30328_24_gram579_left := by decide +kernel

private def box30328_24_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram578_left 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram579_right : Option (Grid 12) := box30328_24_gram579_rightRows.map Grid.ofRows
private theorem box30328_24_gram579_right_eq : splitChild? row30328Orientation.signs box30328_24_gram578_left 0 0 0 7 (140224205541154) true = box30328_24_gram579_right := by decide +kernel

private def box30328_24_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram579_left.bind (run row30328Orientation.signs 5 0x657272a0a0b5b0a5b0a7))).map Grid.toRows)
private def box30328_24_gram580_run0 : Option (Grid 12) := box30328_24_gram580_run0Rows.map Grid.ofRows
private theorem box30328_24_gram580_run0_eq : (box30328_24_gram579_left.bind (run row30328Orientation.signs 5 0x657272a0a0b5b0a5b0a7)) = box30328_24_gram580_run0 := by decide +kernel

private theorem box30328_24_gram580_run : box30328_24_gram579_left.bind (run row30328Orientation.signs 5 0x657272a0a0b5b0a5b0a7) = box30328_24_gram580_run0 :=
  box30328_24_gram580_run0_eq

private def box30328_24_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram580_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram580_left : Option (Grid 12) := box30328_24_gram580_leftRows.map Grid.ofRows
private theorem box30328_24_gram580_left_eq : splitChild? row30328Orientation.signs box30328_24_gram580_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram580_left := by decide +kernel

private def box30328_24_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram580_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram580_right : Option (Grid 12) := box30328_24_gram580_rightRows.map Grid.ofRows
private theorem box30328_24_gram580_right_eq : splitChild? row30328Orientation.signs box30328_24_gram580_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram580_right := by decide +kernel

private def box30328_24_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram580_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram581_run0 : Option (Grid 12) := box30328_24_gram581_run0Rows.map Grid.ofRows
private theorem box30328_24_gram581_run0_eq : (box30328_24_gram580_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram581_run0 := by decide +kernel

private theorem box30328_24_gram581_run : box30328_24_gram580_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram581_run0 :=
  box30328_24_gram581_run0_eq

def box30328_24_gram581 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram581_checked : box30328_24_gram581.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram580_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram581_run (by decide +kernel)

private def box30328_24_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram580_right.bind (run row30328Orientation.signs 32 0x506265876073873287b032a0873063b882b6b3a2a372805286a082a072a032a0a8b782b6a2b5a0b58073a3726372b0526052a8b087b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a0a37065a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_24_gram582_run0 : Option (Grid 12) := box30328_24_gram582_run0Rows.map Grid.ofRows
private theorem box30328_24_gram582_run0_eq : (box30328_24_gram580_right.bind (run row30328Orientation.signs 32 0x506265876073873287b032a0873063b882b6b3a2a372805286a082a072a032a0a8b782b6a2b5a0b58073a3726372b0526052a8b087b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a0a37065a7b0a7a0b5b0a5ba75b075)) = box30328_24_gram582_run0 := by decide +kernel

private def box30328_24_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram582_run0.bind (run row30328Orientation.signs 22 0x506265876073873287b032a0873063b882b6b3a2a372805286a082a072a032a0a8b782b6a2b5a0b58073a372))).map Grid.toRows)
private def box30328_24_gram582_run32 : Option (Grid 12) := box30328_24_gram582_run32Rows.map Grid.ofRows
private theorem box30328_24_gram582_run32_eq : (box30328_24_gram582_run0.bind (run row30328Orientation.signs 22 0x506265876073873287b032a0873063b882b6b3a2a372805286a082a072a032a0a8b782b6a2b5a0b58073a372)) = box30328_24_gram582_run32 := by decide +kernel

private theorem box30328_24_gram582_run : box30328_24_gram580_right.bind (run row30328Orientation.signs 54 0x506265876073873287b032a0873063b882b6b3a2a372805286a082a072a032a0a8b782b6a2b5a0b58073a3726372b0526052a8b087b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a0a37065a7b0a7a0b5b0a5ba75b075) = box30328_24_gram582_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x506265876073873287b032a0873063b882b6b3a2a372805286a082a072a032a0a8b782b6a2b5a0b58073a3726372b0526052a8b087b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a0a37065a7b0a7a0b5b0a5ba75b075 box30328_24_gram582_run0_eq (box30328_24_gram582_run32_eq)

def box30328_24_gram582 : Tree 12 := .close 54 0x506265876073873287b032a0873063b882b6b3a2a372805286a082a072a032a0a8b782b6a2b5a0b58073a3726372b0526052a8b087b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a0a37065a7b0a7a0b5b0a5ba75b075
private theorem box30328_24_gram582_checked : box30328_24_gram582.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram580_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram582_run (by decide +kernel)

def box30328_24_gram580 : Tree 12 := .split 5 0x657272a0a0b5b0a5b0a7 5 7 (-146494155052863) box30328_24_gram581 box30328_24_gram582
private theorem box30328_24_gram580_checked : box30328_24_gram580.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram579_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram580_run box30328_24_gram580_left_eq box30328_24_gram580_right_eq box30328_24_gram581_checked box30328_24_gram582_checked

private def box30328_24_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram579_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram583_run0 : Option (Grid 12) := box30328_24_gram583_run0Rows.map Grid.ofRows
private theorem box30328_24_gram583_run0_eq : (box30328_24_gram579_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram583_run0 := by decide +kernel

private theorem box30328_24_gram583_run : box30328_24_gram579_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram583_run0 :=
  box30328_24_gram583_run0_eq

def box30328_24_gram583 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram583_checked : box30328_24_gram583.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram579_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram583_run (by decide +kernel)

def box30328_24_gram579 : Tree 12 := .split 0 0x0 0 7 (140224205541154) box30328_24_gram580 box30328_24_gram583
private theorem box30328_24_gram579_checked : box30328_24_gram579.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram578_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram579_run box30328_24_gram579_left_eq box30328_24_gram579_right_eq box30328_24_gram580_checked box30328_24_gram583_checked

private def box30328_24_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram578_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram584_run0 : Option (Grid 12) := box30328_24_gram584_run0Rows.map Grid.ofRows
private theorem box30328_24_gram584_run0_eq : (box30328_24_gram578_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram584_run0 := by decide +kernel

private theorem box30328_24_gram584_run : box30328_24_gram578_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram584_run0 :=
  box30328_24_gram584_run0_eq

def box30328_24_gram584 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram584_checked : box30328_24_gram584.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram578_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram584_run (by decide +kernel)

def box30328_24_gram578 : Tree 12 := .split 1 0xba75 0 5 (185678623163833) box30328_24_gram579 box30328_24_gram584
private theorem box30328_24_gram578_checked : box30328_24_gram578.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram576_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram578_run box30328_24_gram578_left_eq box30328_24_gram578_right_eq box30328_24_gram579_checked box30328_24_gram584_checked

def box30328_24_gram576 : Tree 12 := .split 0 0x0 5 7 (-167131380693633) box30328_24_gram577 box30328_24_gram578
private theorem box30328_24_gram576_checked : box30328_24_gram576.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram575_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram576_run box30328_24_gram576_left_eq box30328_24_gram576_right_eq box30328_24_gram577_checked box30328_24_gram578_checked

private def box30328_24_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram575_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram585_run0 : Option (Grid 12) := box30328_24_gram585_run0Rows.map Grid.ofRows
private theorem box30328_24_gram585_run0_eq : (box30328_24_gram575_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram585_run0 := by decide +kernel

private theorem box30328_24_gram585_run : box30328_24_gram575_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram585_run0 :=
  box30328_24_gram585_run0_eq

def box30328_24_gram585 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram585_checked : box30328_24_gram585.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram575_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram585_run (by decide +kernel)

def box30328_24_gram575 : Tree 12 := .split 0 0x0 0 7 (162951414352494) box30328_24_gram576 box30328_24_gram585
theorem box30328_24_gram575_checked : box30328_24_gram575.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram521_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram575_run box30328_24_gram575_left_eq box30328_24_gram575_right_eq box30328_24_gram576_checked box30328_24_gram585_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
