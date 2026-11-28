module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_26_gram639_run : box30328_26_gram585_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram585_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram585_right

private def box30328_26_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram585_right 0 0 0 7 (162670856470786) false).map Grid.toRows)
private def box30328_26_gram639_left : Option (Grid 12) := box30328_26_gram639_leftRows.map Grid.ofRows
private theorem box30328_26_gram639_left_eq : splitChild? row30328Orientation.signs box30328_26_gram585_right 0 0 0 7 (162670856470786) false = box30328_26_gram639_left := by decide +kernel

private def box30328_26_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram585_right 0 0 0 7 (162670856470786) true).map Grid.toRows)
private def box30328_26_gram639_right : Option (Grid 12) := box30328_26_gram639_rightRows.map Grid.ofRows
private theorem box30328_26_gram639_right_eq : splitChild? row30328Orientation.signs box30328_26_gram585_right 0 0 0 7 (162670856470786) true = box30328_26_gram639_right := by decide +kernel

private theorem box30328_26_gram640_run : box30328_26_gram639_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram639_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram639_left

private def box30328_26_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram639_left 0 0 5 7 (-168022305513772) false).map Grid.toRows)
private def box30328_26_gram640_left : Option (Grid 12) := box30328_26_gram640_leftRows.map Grid.ofRows
private theorem box30328_26_gram640_left_eq : splitChild? row30328Orientation.signs box30328_26_gram639_left 0 0 5 7 (-168022305513772) false = box30328_26_gram640_left := by decide +kernel

private def box30328_26_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram639_left 0 0 5 7 (-168022305513772) true).map Grid.toRows)
private def box30328_26_gram640_right : Option (Grid 12) := box30328_26_gram640_rightRows.map Grid.ofRows
private theorem box30328_26_gram640_right_eq : splitChild? row30328Orientation.signs box30328_26_gram639_left 0 0 5 7 (-168022305513772) true = box30328_26_gram640_right := by decide +kernel

private def box30328_26_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram640_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram641_run0 : Option (Grid 12) := box30328_26_gram641_run0Rows.map Grid.ofRows
private theorem box30328_26_gram641_run0_eq : (box30328_26_gram640_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram641_run0 := by decide +kernel

private theorem box30328_26_gram641_run : box30328_26_gram640_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram641_run0 :=
  box30328_26_gram641_run0_eq

def box30328_26_gram641 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram641_checked : box30328_26_gram641.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram640_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram641_run (by decide +kernel)

private def box30328_26_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram640_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_26_gram642_run0 : Option (Grid 12) := box30328_26_gram642_run0Rows.map Grid.ofRows
private theorem box30328_26_gram642_run0_eq : (box30328_26_gram640_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_26_gram642_run0 := by decide +kernel

private theorem box30328_26_gram642_run : box30328_26_gram640_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_26_gram642_run0 :=
  box30328_26_gram642_run0_eq

private def box30328_26_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram642_run0 0 0 0 5 (186138645909633) false).map Grid.toRows)
private def box30328_26_gram642_left : Option (Grid 12) := box30328_26_gram642_leftRows.map Grid.ofRows
private theorem box30328_26_gram642_left_eq : splitChild? row30328Orientation.signs box30328_26_gram642_run0 0 0 0 5 (186138645909633) false = box30328_26_gram642_left := by decide +kernel

private def box30328_26_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram642_run0 0 0 0 5 (186138645909633) true).map Grid.toRows)
private def box30328_26_gram642_right : Option (Grid 12) := box30328_26_gram642_rightRows.map Grid.ofRows
private theorem box30328_26_gram642_right_eq : splitChild? row30328Orientation.signs box30328_26_gram642_run0 0 0 0 5 (186138645909633) true = box30328_26_gram642_right := by decide +kernel

private theorem box30328_26_gram643_run : box30328_26_gram642_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram642_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram642_left

private def box30328_26_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram642_left 0 0 0 7 (140449818231501) false).map Grid.toRows)
private def box30328_26_gram643_left : Option (Grid 12) := box30328_26_gram643_leftRows.map Grid.ofRows
private theorem box30328_26_gram643_left_eq : splitChild? row30328Orientation.signs box30328_26_gram642_left 0 0 0 7 (140449818231501) false = box30328_26_gram643_left := by decide +kernel

private def box30328_26_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram642_left 0 0 0 7 (140449818231501) true).map Grid.toRows)
private def box30328_26_gram643_right : Option (Grid 12) := box30328_26_gram643_rightRows.map Grid.ofRows
private theorem box30328_26_gram643_right_eq : splitChild? row30328Orientation.signs box30328_26_gram642_left 0 0 0 7 (140449818231501) true = box30328_26_gram643_right := by decide +kernel

private def box30328_26_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram643_left.bind (run row30328Orientation.signs 6 0xa0b5b0a5657272a0a0b5b0a7))).map Grid.toRows)
private def box30328_26_gram644_run0 : Option (Grid 12) := box30328_26_gram644_run0Rows.map Grid.ofRows
private theorem box30328_26_gram644_run0_eq : (box30328_26_gram643_left.bind (run row30328Orientation.signs 6 0xa0b5b0a5657272a0a0b5b0a7)) = box30328_26_gram644_run0 := by decide +kernel

private theorem box30328_26_gram644_run : box30328_26_gram643_left.bind (run row30328Orientation.signs 6 0xa0b5b0a5657272a0a0b5b0a7) = box30328_26_gram644_run0 :=
  box30328_26_gram644_run0_eq

private def box30328_26_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram644_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram644_left : Option (Grid 12) := box30328_26_gram644_leftRows.map Grid.ofRows
private theorem box30328_26_gram644_left_eq : splitChild? row30328Orientation.signs box30328_26_gram644_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram644_left := by decide +kernel

private def box30328_26_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram644_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram644_right : Option (Grid 12) := box30328_26_gram644_rightRows.map Grid.ofRows
private theorem box30328_26_gram644_right_eq : splitChild? row30328Orientation.signs box30328_26_gram644_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram644_right := by decide +kernel

private def box30328_26_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram644_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram645_run0 : Option (Grid 12) := box30328_26_gram645_run0Rows.map Grid.ofRows
private theorem box30328_26_gram645_run0_eq : (box30328_26_gram644_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram645_run0 := by decide +kernel

private theorem box30328_26_gram645_run : box30328_26_gram644_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram645_run0 :=
  box30328_26_gram645_run0_eq

def box30328_26_gram645 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram645_checked : box30328_26_gram645.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram644_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram645_run (by decide +kernel)

private def box30328_26_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram644_right.bind (run row30328Orientation.signs 32 0x652060b865878073b0528052605287b0b2a08250873082b6a2b5b0a56572b052805286a0b2a082a072a0a8b782b6a2b5a0b58073a672b0526052a8b087b086a0b2a072a0a8b7a2b5a0b5b0a58073a6726572b0526052a8b087b0b2a072a065a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_26_gram646_run0 : Option (Grid 12) := box30328_26_gram646_run0Rows.map Grid.ofRows
private theorem box30328_26_gram646_run0_eq : (box30328_26_gram644_right.bind (run row30328Orientation.signs 32 0x652060b865878073b0528052605287b0b2a08250873082b6a2b5b0a56572b052805286a0b2a082a072a0a8b782b6a2b5a0b58073a672b0526052a8b087b086a0b2a072a0a8b7a2b5a0b5b0a58073a6726572b0526052a8b087b0b2a072a065a7b0a7a0b5b0a5ba75b075)) = box30328_26_gram646_run0 := by decide +kernel

private def box30328_26_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram646_run0.bind (run row30328Orientation.signs 21 0x652060b865878073b0528052605287b0b2a08250873082b6a2b5b0a56572b052805286a0b2a082a072a0))).map Grid.toRows)
private def box30328_26_gram646_run32 : Option (Grid 12) := box30328_26_gram646_run32Rows.map Grid.ofRows
private theorem box30328_26_gram646_run32_eq : (box30328_26_gram646_run0.bind (run row30328Orientation.signs 21 0x652060b865878073b0528052605287b0b2a08250873082b6a2b5b0a56572b052805286a0b2a082a072a0)) = box30328_26_gram646_run32 := by decide +kernel

private theorem box30328_26_gram646_run : box30328_26_gram644_right.bind (run row30328Orientation.signs 53 0x652060b865878073b0528052605287b0b2a08250873082b6a2b5b0a56572b052805286a0b2a082a072a0a8b782b6a2b5a0b58073a672b0526052a8b087b086a0b2a072a0a8b7a2b5a0b5b0a58073a6726572b0526052a8b087b0b2a072a065a7b0a7a0b5b0a5ba75b075) = box30328_26_gram646_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x652060b865878073b0528052605287b0b2a08250873082b6a2b5b0a56572b052805286a0b2a082a072a0a8b782b6a2b5a0b58073a672b0526052a8b087b086a0b2a072a0a8b7a2b5a0b5b0a58073a6726572b0526052a8b087b0b2a072a065a7b0a7a0b5b0a5ba75b075 box30328_26_gram646_run0_eq (box30328_26_gram646_run32_eq)

def box30328_26_gram646 : Tree 12 := .close 53 0x652060b865878073b0528052605287b0b2a08250873082b6a2b5b0a56572b052805286a0b2a082a072a0a8b782b6a2b5a0b58073a672b0526052a8b087b086a0b2a072a0a8b7a2b5a0b5b0a58073a6726572b0526052a8b087b0b2a072a065a7b0a7a0b5b0a5ba75b075
private theorem box30328_26_gram646_checked : box30328_26_gram646.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram644_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram646_run (by decide +kernel)

def box30328_26_gram644 : Tree 12 := .split 6 0xa0b5b0a5657272a0a0b5b0a7 5 7 (-147645824329605) box30328_26_gram645 box30328_26_gram646
private theorem box30328_26_gram644_checked : box30328_26_gram644.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram643_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram644_run box30328_26_gram644_left_eq box30328_26_gram644_right_eq box30328_26_gram645_checked box30328_26_gram646_checked

private def box30328_26_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram643_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram647_run0 : Option (Grid 12) := box30328_26_gram647_run0Rows.map Grid.ofRows
private theorem box30328_26_gram647_run0_eq : (box30328_26_gram643_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram647_run0 := by decide +kernel

private theorem box30328_26_gram647_run : box30328_26_gram643_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram647_run0 :=
  box30328_26_gram647_run0_eq

def box30328_26_gram647 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram647_checked : box30328_26_gram647.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram643_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram647_run (by decide +kernel)

def box30328_26_gram643 : Tree 12 := .split 0 0x0 0 7 (140449818231501) box30328_26_gram644 box30328_26_gram647
private theorem box30328_26_gram643_checked : box30328_26_gram643.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram642_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram643_run box30328_26_gram643_left_eq box30328_26_gram643_right_eq box30328_26_gram644_checked box30328_26_gram647_checked

private def box30328_26_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram642_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram648_run0 : Option (Grid 12) := box30328_26_gram648_run0Rows.map Grid.ofRows
private theorem box30328_26_gram648_run0_eq : (box30328_26_gram642_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram648_run0 := by decide +kernel

private theorem box30328_26_gram648_run : box30328_26_gram642_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram648_run0 :=
  box30328_26_gram648_run0_eq

def box30328_26_gram648 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram648_checked : box30328_26_gram648.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram642_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram648_run (by decide +kernel)

def box30328_26_gram642 : Tree 12 := .split 1 0xba75 0 5 (186138645909633) box30328_26_gram643 box30328_26_gram648
private theorem box30328_26_gram642_checked : box30328_26_gram642.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram640_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram642_run box30328_26_gram642_left_eq box30328_26_gram642_right_eq box30328_26_gram643_checked box30328_26_gram648_checked

def box30328_26_gram640 : Tree 12 := .split 0 0x0 5 7 (-168022305513772) box30328_26_gram641 box30328_26_gram642
private theorem box30328_26_gram640_checked : box30328_26_gram640.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram639_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram640_run box30328_26_gram640_left_eq box30328_26_gram640_right_eq box30328_26_gram641_checked box30328_26_gram642_checked

private def box30328_26_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram639_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram649_run0 : Option (Grid 12) := box30328_26_gram649_run0Rows.map Grid.ofRows
private theorem box30328_26_gram649_run0_eq : (box30328_26_gram639_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram649_run0 := by decide +kernel

private theorem box30328_26_gram649_run : box30328_26_gram639_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram649_run0 :=
  box30328_26_gram649_run0_eq

def box30328_26_gram649 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram649_checked : box30328_26_gram649.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram639_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram649_run (by decide +kernel)

def box30328_26_gram639 : Tree 12 := .split 0 0x0 0 7 (162670856470786) box30328_26_gram640 box30328_26_gram649
theorem box30328_26_gram639_checked : box30328_26_gram639.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram585_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram639_run box30328_26_gram639_left_eq box30328_26_gram639_right_eq box30328_26_gram640_checked box30328_26_gram649_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
