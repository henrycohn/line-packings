module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram105_right.bind (run row30328Orientation.signs 2 0x65b765a7))).map Grid.toRows)
private def box30328_17_gram311_run0 : Option (Grid 12) := box30328_17_gram311_run0Rows.map Grid.ofRows
private theorem box30328_17_gram311_run0_eq : (box30328_17_gram105_right.bind (run row30328Orientation.signs 2 0x65b765a7)) = box30328_17_gram311_run0 := by decide +kernel

private theorem box30328_17_gram311_run : box30328_17_gram105_right.bind (run row30328Orientation.signs 2 0x65b765a7) = box30328_17_gram311_run0 :=
  box30328_17_gram311_run0_eq

private def box30328_17_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram311_run0 0 0 0 5 (161028099272603) false).map Grid.toRows)
private def box30328_17_gram311_left : Option (Grid 12) := box30328_17_gram311_leftRows.map Grid.ofRows
private theorem box30328_17_gram311_left_eq : splitChild? row30328Orientation.signs box30328_17_gram311_run0 0 0 0 5 (161028099272603) false = box30328_17_gram311_left := by decide +kernel

private def box30328_17_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram311_run0 0 0 0 5 (161028099272603) true).map Grid.toRows)
private def box30328_17_gram311_right : Option (Grid 12) := box30328_17_gram311_rightRows.map Grid.ofRows
private theorem box30328_17_gram311_right_eq : splitChild? row30328Orientation.signs box30328_17_gram311_run0 0 0 0 5 (161028099272603) true = box30328_17_gram311_right := by decide +kernel

private def box30328_17_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram311_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_17_gram312_run0 : Option (Grid 12) := box30328_17_gram312_run0Rows.map Grid.ofRows
private theorem box30328_17_gram312_run0_eq : (box30328_17_gram311_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_17_gram312_run0 := by decide +kernel

private theorem box30328_17_gram312_run : box30328_17_gram311_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_17_gram312_run0 :=
  box30328_17_gram312_run0_eq

private def box30328_17_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram312_run0 0 0 0 7 (68858685215994) false).map Grid.toRows)
private def box30328_17_gram312_left : Option (Grid 12) := box30328_17_gram312_leftRows.map Grid.ofRows
private theorem box30328_17_gram312_left_eq : splitChild? row30328Orientation.signs box30328_17_gram312_run0 0 0 0 7 (68858685215994) false = box30328_17_gram312_left := by decide +kernel

private def box30328_17_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram312_run0 0 0 0 7 (68858685215994) true).map Grid.toRows)
private def box30328_17_gram312_right : Option (Grid 12) := box30328_17_gram312_rightRows.map Grid.ofRows
private theorem box30328_17_gram312_right_eq : splitChild? row30328Orientation.signs box30328_17_gram312_run0 0 0 0 7 (68858685215994) true = box30328_17_gram312_right := by decide +kernel

private def box30328_17_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram312_left.bind (run row30328Orientation.signs 3 0x706565707650))).map Grid.toRows)
private def box30328_17_gram313_run0 : Option (Grid 12) := box30328_17_gram313_run0Rows.map Grid.ofRows
private theorem box30328_17_gram313_run0_eq : (box30328_17_gram312_left.bind (run row30328Orientation.signs 3 0x706565707650)) = box30328_17_gram313_run0 := by decide +kernel

private theorem box30328_17_gram313_run : box30328_17_gram312_left.bind (run row30328Orientation.signs 3 0x706565707650) = box30328_17_gram313_run0 :=
  box30328_17_gram313_run0_eq

def box30328_17_gram313 : Tree 12 := .close 3 0x706565707650
private theorem box30328_17_gram313_checked : box30328_17_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram312_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram313_run (by decide +kernel)

private theorem box30328_17_gram314_run : box30328_17_gram312_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram312_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram312_right

private def box30328_17_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram312_right 0 0 5 7 (-81796091322116) false).map Grid.toRows)
private def box30328_17_gram314_left : Option (Grid 12) := box30328_17_gram314_leftRows.map Grid.ofRows
private theorem box30328_17_gram314_left_eq : splitChild? row30328Orientation.signs box30328_17_gram312_right 0 0 5 7 (-81796091322116) false = box30328_17_gram314_left := by decide +kernel

private def box30328_17_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram312_right 0 0 5 7 (-81796091322116) true).map Grid.toRows)
private def box30328_17_gram314_right : Option (Grid 12) := box30328_17_gram314_rightRows.map Grid.ofRows
private theorem box30328_17_gram314_right_eq : splitChild? row30328Orientation.signs box30328_17_gram312_right 0 0 5 7 (-81796091322116) true = box30328_17_gram314_right := by decide +kernel

private def box30328_17_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram314_left.bind (run row30328Orientation.signs 8 0xa07272b5605265b7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_17_gram315_run0 : Option (Grid 12) := box30328_17_gram315_run0Rows.map Grid.ofRows
private theorem box30328_17_gram315_run0_eq : (box30328_17_gram314_left.bind (run row30328Orientation.signs 8 0xa07272b5605265b7b2a687b5a6b5ba75)) = box30328_17_gram315_run0 := by decide +kernel

private theorem box30328_17_gram315_run : box30328_17_gram314_left.bind (run row30328Orientation.signs 8 0xa07272b5605265b7b2a687b5a6b5ba75) = box30328_17_gram315_run0 :=
  box30328_17_gram315_run0_eq

private def box30328_17_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram315_run0 0 0 0 7 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram315_left : Option (Grid 12) := box30328_17_gram315_leftRows.map Grid.ofRows
private theorem box30328_17_gram315_left_eq : splitChild? row30328Orientation.signs box30328_17_gram315_run0 0 0 0 7 (91901038730146) false = box30328_17_gram315_left := by decide +kernel

private def box30328_17_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram315_run0 0 0 0 7 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram315_right : Option (Grid 12) := box30328_17_gram315_rightRows.map Grid.ofRows
private theorem box30328_17_gram315_right_eq : splitChild? row30328Orientation.signs box30328_17_gram315_run0 0 0 0 7 (91901038730146) true = box30328_17_gram315_right := by decide +kernel

private def box30328_17_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram315_left.bind (run row30328Orientation.signs 11 0x5170756071507120507671a560757265a16561526570))).map Grid.toRows)
private def box30328_17_gram316_run0 : Option (Grid 12) := box30328_17_gram316_run0Rows.map Grid.ofRows
private theorem box30328_17_gram316_run0_eq : (box30328_17_gram315_left.bind (run row30328Orientation.signs 11 0x5170756071507120507671a560757265a16561526570)) = box30328_17_gram316_run0 := by decide +kernel

private theorem box30328_17_gram316_run : box30328_17_gram315_left.bind (run row30328Orientation.signs 11 0x5170756071507120507671a560757265a16561526570) = box30328_17_gram316_run0 :=
  box30328_17_gram316_run0_eq

def box30328_17_gram316 : Tree 12 := .close 11 0x5170756071507120507671a560757265a16561526570
private theorem box30328_17_gram316_checked : box30328_17_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram315_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram316_run (by decide +kernel)

private def box30328_17_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram315_right.bind (run row30328Orientation.signs 3 0xb0a7a0738073))).map Grid.toRows)
private def box30328_17_gram317_run0 : Option (Grid 12) := box30328_17_gram317_run0Rows.map Grid.ofRows
private theorem box30328_17_gram317_run0_eq : (box30328_17_gram315_right.bind (run row30328Orientation.signs 3 0xb0a7a0738073)) = box30328_17_gram317_run0 := by decide +kernel

private theorem box30328_17_gram317_run : box30328_17_gram315_right.bind (run row30328Orientation.signs 3 0xb0a7a0738073) = box30328_17_gram317_run0 :=
  box30328_17_gram317_run0_eq

private def box30328_17_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram317_run0 0 0 0 5 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram317_left : Option (Grid 12) := box30328_17_gram317_leftRows.map Grid.ofRows
private theorem box30328_17_gram317_left_eq : splitChild? row30328Orientation.signs box30328_17_gram317_run0 0 0 0 5 (137985745758451) false = box30328_17_gram317_left := by decide +kernel

private def box30328_17_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram317_run0 0 0 0 5 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram317_right : Option (Grid 12) := box30328_17_gram317_rightRows.map Grid.ofRows
private theorem box30328_17_gram317_right_eq : splitChild? row30328Orientation.signs box30328_17_gram317_run0 0 0 0 5 (137985745758451) true = box30328_17_gram317_right := by decide +kernel

private def box30328_17_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram317_left.bind (run row30328Orientation.signs 3 0x706565707650))).map Grid.toRows)
private def box30328_17_gram318_run0 : Option (Grid 12) := box30328_17_gram318_run0Rows.map Grid.ofRows
private theorem box30328_17_gram318_run0_eq : (box30328_17_gram317_left.bind (run row30328Orientation.signs 3 0x706565707650)) = box30328_17_gram318_run0 := by decide +kernel

private theorem box30328_17_gram318_run : box30328_17_gram317_left.bind (run row30328Orientation.signs 3 0x706565707650) = box30328_17_gram318_run0 :=
  box30328_17_gram318_run0_eq

def box30328_17_gram318 : Tree 12 := .close 3 0x706565707650
private theorem box30328_17_gram318_checked : box30328_17_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram317_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram318_run (by decide +kernel)

private def box30328_17_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram317_right.bind (run row30328Orientation.signs 10 0x87608650873080b68675b06560526570b0526052))).map Grid.toRows)
private def box30328_17_gram319_run0 : Option (Grid 12) := box30328_17_gram319_run0Rows.map Grid.ofRows
private theorem box30328_17_gram319_run0_eq : (box30328_17_gram317_right.bind (run row30328Orientation.signs 10 0x87608650873080b68675b06560526570b0526052)) = box30328_17_gram319_run0 := by decide +kernel

private theorem box30328_17_gram319_run : box30328_17_gram317_right.bind (run row30328Orientation.signs 10 0x87608650873080b68675b06560526570b0526052) = box30328_17_gram319_run0 :=
  box30328_17_gram319_run0_eq

def box30328_17_gram319 : Tree 12 := .close 10 0x87608650873080b68675b06560526570b0526052
private theorem box30328_17_gram319_checked : box30328_17_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram319_run (by decide +kernel)

def box30328_17_gram317 : Tree 12 := .split 3 0xb0a7a0738073 0 5 (137985745758451) box30328_17_gram318 box30328_17_gram319
private theorem box30328_17_gram317_checked : box30328_17_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram315_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram317_run box30328_17_gram317_left_eq box30328_17_gram317_right_eq box30328_17_gram318_checked box30328_17_gram319_checked

def box30328_17_gram315 : Tree 12 := .split 8 0xa07272b5605265b7b2a687b5a6b5ba75 0 7 (91901038730146) box30328_17_gram316 box30328_17_gram317
private theorem box30328_17_gram315_checked : box30328_17_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram314_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram315_run box30328_17_gram315_left_eq box30328_17_gram315_right_eq box30328_17_gram316_checked box30328_17_gram317_checked

private def box30328_17_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram314_right.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_17_gram320_run0 : Option (Grid 12) := box30328_17_gram320_run0Rows.map Grid.ofRows
private theorem box30328_17_gram320_run0_eq : (box30328_17_gram314_right.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_17_gram320_run0 := by decide +kernel

private theorem box30328_17_gram320_run : box30328_17_gram314_right.bind (run row30328Orientation.signs 2 0x60756570) = box30328_17_gram320_run0 :=
  box30328_17_gram320_run0_eq

def box30328_17_gram320 : Tree 12 := .close 2 0x60756570
private theorem box30328_17_gram320_checked : box30328_17_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram314_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram320_run (by decide +kernel)

def box30328_17_gram314 : Tree 12 := .split 0 0x0 5 7 (-81796091322116) box30328_17_gram315 box30328_17_gram320
private theorem box30328_17_gram314_checked : box30328_17_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram312_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram314_run box30328_17_gram314_left_eq box30328_17_gram314_right_eq box30328_17_gram315_checked box30328_17_gram320_checked

def box30328_17_gram312 : Tree 12 := .split 2 0x60522150 0 7 (68858685215994) box30328_17_gram313 box30328_17_gram314
private theorem box30328_17_gram312_checked : box30328_17_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram311_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram312_run box30328_17_gram312_left_eq box30328_17_gram312_right_eq box30328_17_gram313_checked box30328_17_gram314_checked

private def box30328_17_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram311_right.bind (run row30328Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box30328_17_gram321_run0 : Option (Grid 12) := box30328_17_gram321_run0Rows.map Grid.ofRows
private theorem box30328_17_gram321_run0_eq : (box30328_17_gram311_right.bind (run row30328Orientation.signs 2 0xa0526052)) = box30328_17_gram321_run0 := by decide +kernel

private theorem box30328_17_gram321_run : box30328_17_gram311_right.bind (run row30328Orientation.signs 2 0xa0526052) = box30328_17_gram321_run0 :=
  box30328_17_gram321_run0_eq

private def box30328_17_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram321_run0 0 0 0 7 (68858685215994) false).map Grid.toRows)
private def box30328_17_gram321_left : Option (Grid 12) := box30328_17_gram321_leftRows.map Grid.ofRows
private theorem box30328_17_gram321_left_eq : splitChild? row30328Orientation.signs box30328_17_gram321_run0 0 0 0 7 (68858685215994) false = box30328_17_gram321_left := by decide +kernel

private def box30328_17_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram321_run0 0 0 0 7 (68858685215994) true).map Grid.toRows)
private def box30328_17_gram321_right : Option (Grid 12) := box30328_17_gram321_rightRows.map Grid.ofRows
private theorem box30328_17_gram321_right_eq : splitChild? row30328Orientation.signs box30328_17_gram321_run0 0 0 0 7 (68858685215994) true = box30328_17_gram321_right := by decide +kernel

private theorem box30328_17_gram322_run : box30328_17_gram321_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram321_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram321_left

private def box30328_17_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram321_left 0 0 5 7 (-81796091322116) false).map Grid.toRows)
private def box30328_17_gram322_left : Option (Grid 12) := box30328_17_gram322_leftRows.map Grid.ofRows
private theorem box30328_17_gram322_left_eq : splitChild? row30328Orientation.signs box30328_17_gram321_left 0 0 5 7 (-81796091322116) false = box30328_17_gram322_left := by decide +kernel

private def box30328_17_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram321_left 0 0 5 7 (-81796091322116) true).map Grid.toRows)
private def box30328_17_gram322_right : Option (Grid 12) := box30328_17_gram322_rightRows.map Grid.ofRows
private theorem box30328_17_gram322_right_eq : splitChild? row30328Orientation.signs box30328_17_gram321_left 0 0 5 7 (-81796091322116) true = box30328_17_gram322_right := by decide +kernel

private def box30328_17_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram322_left.bind (run row30328Orientation.signs 6 0x72b565b7b2a672a6a6b5ba75))).map Grid.toRows)
private def box30328_17_gram323_run0 : Option (Grid 12) := box30328_17_gram323_run0Rows.map Grid.ofRows
private theorem box30328_17_gram323_run0_eq : (box30328_17_gram322_left.bind (run row30328Orientation.signs 6 0x72b565b7b2a672a6a6b5ba75)) = box30328_17_gram323_run0 := by decide +kernel

private theorem box30328_17_gram323_run : box30328_17_gram322_left.bind (run row30328Orientation.signs 6 0x72b565b7b2a672a6a6b5ba75) = box30328_17_gram323_run0 :=
  box30328_17_gram323_run0_eq

private def box30328_17_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram323_run0 0 0 0 5 (184070452786755) false).map Grid.toRows)
private def box30328_17_gram323_left : Option (Grid 12) := box30328_17_gram323_leftRows.map Grid.ofRows
private theorem box30328_17_gram323_left_eq : splitChild? row30328Orientation.signs box30328_17_gram323_run0 0 0 0 5 (184070452786755) false = box30328_17_gram323_left := by decide +kernel

private def box30328_17_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram323_run0 0 0 0 5 (184070452786755) true).map Grid.toRows)
private def box30328_17_gram323_right : Option (Grid 12) := box30328_17_gram323_rightRows.map Grid.ofRows
private theorem box30328_17_gram323_right_eq : splitChild? row30328Orientation.signs box30328_17_gram323_run0 0 0 0 5 (184070452786755) true = box30328_17_gram323_right := by decide +kernel

private def box30328_17_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram323_left.bind (run row30328Orientation.signs 11 0x7150712072a6a6b571a5a16570655062615265702150))).map Grid.toRows)
private def box30328_17_gram324_run0 : Option (Grid 12) := box30328_17_gram324_run0Rows.map Grid.ofRows
private theorem box30328_17_gram324_run0_eq : (box30328_17_gram323_left.bind (run row30328Orientation.signs 11 0x7150712072a6a6b571a5a16570655062615265702150)) = box30328_17_gram324_run0 := by decide +kernel

private theorem box30328_17_gram324_run : box30328_17_gram323_left.bind (run row30328Orientation.signs 11 0x7150712072a6a6b571a5a16570655062615265702150) = box30328_17_gram324_run0 :=
  box30328_17_gram324_run0_eq

def box30328_17_gram324 : Tree 12 := .close 11 0x7150712072a6a6b571a5a16570655062615265702150
private theorem box30328_17_gram324_checked : box30328_17_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram323_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram324_run (by decide +kernel)

private def box30328_17_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram323_right.bind (run row30328Orientation.signs 5 0x6052612071a5a1522150))).map Grid.toRows)
private def box30328_17_gram325_run0 : Option (Grid 12) := box30328_17_gram325_run0Rows.map Grid.ofRows
private theorem box30328_17_gram325_run0_eq : (box30328_17_gram323_right.bind (run row30328Orientation.signs 5 0x6052612071a5a1522150)) = box30328_17_gram325_run0 := by decide +kernel

private theorem box30328_17_gram325_run : box30328_17_gram323_right.bind (run row30328Orientation.signs 5 0x6052612071a5a1522150) = box30328_17_gram325_run0 :=
  box30328_17_gram325_run0_eq

private def box30328_17_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram325_run0 0 0 0 7 (45816331701842) false).map Grid.toRows)
private def box30328_17_gram325_left : Option (Grid 12) := box30328_17_gram325_leftRows.map Grid.ofRows
private theorem box30328_17_gram325_left_eq : splitChild? row30328Orientation.signs box30328_17_gram325_run0 0 0 0 7 (45816331701842) false = box30328_17_gram325_left := by decide +kernel

private def box30328_17_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram325_run0 0 0 0 7 (45816331701842) true).map Grid.toRows)
private def box30328_17_gram325_right : Option (Grid 12) := box30328_17_gram325_rightRows.map Grid.ofRows
private theorem box30328_17_gram325_right_eq : splitChild? row30328Orientation.signs box30328_17_gram325_run0 0 0 0 7 (45816331701842) true = box30328_17_gram325_right := by decide +kernel

private def box30328_17_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram325_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120))).map Grid.toRows)
private def box30328_17_gram326_run0 : Option (Grid 12) := box30328_17_gram326_run0Rows.map Grid.ofRows
private theorem box30328_17_gram326_run0_eq : (box30328_17_gram325_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120)) = box30328_17_gram326_run0 := by decide +kernel

private theorem box30328_17_gram326_run : box30328_17_gram325_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120) = box30328_17_gram326_run0 :=
  box30328_17_gram326_run0_eq

def box30328_17_gram326 : Tree 12 := .close 6 0x506250216570217072507120
private theorem box30328_17_gram326_checked : box30328_17_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram325_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram326_run (by decide +kernel)

private def box30328_17_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram325_right.bind (run row30328Orientation.signs 1 0x6520))).map Grid.toRows)
private def box30328_17_gram327_run0 : Option (Grid 12) := box30328_17_gram327_run0Rows.map Grid.ofRows
private theorem box30328_17_gram327_run0_eq : (box30328_17_gram325_right.bind (run row30328Orientation.signs 1 0x6520)) = box30328_17_gram327_run0 := by decide +kernel

private theorem box30328_17_gram327_run : box30328_17_gram325_right.bind (run row30328Orientation.signs 1 0x6520) = box30328_17_gram327_run0 :=
  box30328_17_gram327_run0_eq

private def box30328_17_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram327_run0 0 0 5 7 (-101473667330707) false).map Grid.toRows)
private def box30328_17_gram327_left : Option (Grid 12) := box30328_17_gram327_leftRows.map Grid.ofRows
private theorem box30328_17_gram327_left_eq : splitChild? row30328Orientation.signs box30328_17_gram327_run0 0 0 5 7 (-101473667330707) false = box30328_17_gram327_left := by decide +kernel

private def box30328_17_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram327_run0 0 0 5 7 (-101473667330707) true).map Grid.toRows)
private def box30328_17_gram327_right : Option (Grid 12) := box30328_17_gram327_rightRows.map Grid.ofRows
private theorem box30328_17_gram327_right_eq : splitChild? row30328Orientation.signs box30328_17_gram327_run0 0 0 5 7 (-101473667330707) true = box30328_17_gram327_right := by decide +kernel

private def box30328_17_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram327_left.bind (run row30328Orientation.signs 25 0x7650761061b771b6607565726172607276b1725161702170715071a5a15221707120a2b572b571a5a152b2a6a6b5a2b5ba75))).map Grid.toRows)
private def box30328_17_gram328_run0 : Option (Grid 12) := box30328_17_gram328_run0Rows.map Grid.ofRows
private theorem box30328_17_gram328_run0_eq : (box30328_17_gram327_left.bind (run row30328Orientation.signs 25 0x7650761061b771b6607565726172607276b1725161702170715071a5a15221707120a2b572b571a5a152b2a6a6b5a2b5ba75)) = box30328_17_gram328_run0 := by decide +kernel

private theorem box30328_17_gram328_run : box30328_17_gram327_left.bind (run row30328Orientation.signs 25 0x7650761061b771b6607565726172607276b1725161702170715071a5a15221707120a2b572b571a5a152b2a6a6b5a2b5ba75) = box30328_17_gram328_run0 :=
  box30328_17_gram328_run0_eq

def box30328_17_gram328 : Tree 12 := .close 25 0x7650761061b771b6607565726172607276b1725161702170715071a5a15221707120a2b572b571a5a152b2a6a6b5a2b5ba75
private theorem box30328_17_gram328_checked : box30328_17_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram327_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram328_run (by decide +kernel)

private def box30328_17_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram327_right.bind (run row30328Orientation.signs 3 0x607550626570))).map Grid.toRows)
private def box30328_17_gram329_run0 : Option (Grid 12) := box30328_17_gram329_run0Rows.map Grid.ofRows
private theorem box30328_17_gram329_run0_eq : (box30328_17_gram327_right.bind (run row30328Orientation.signs 3 0x607550626570)) = box30328_17_gram329_run0 := by decide +kernel

private theorem box30328_17_gram329_run : box30328_17_gram327_right.bind (run row30328Orientation.signs 3 0x607550626570) = box30328_17_gram329_run0 :=
  box30328_17_gram329_run0_eq

def box30328_17_gram329 : Tree 12 := .close 3 0x607550626570
private theorem box30328_17_gram329_checked : box30328_17_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram327_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram329_run (by decide +kernel)

def box30328_17_gram327 : Tree 12 := .split 1 0x6520 5 7 (-101473667330707) box30328_17_gram328 box30328_17_gram329
private theorem box30328_17_gram327_checked : box30328_17_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram325_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram327_run box30328_17_gram327_left_eq box30328_17_gram327_right_eq box30328_17_gram328_checked box30328_17_gram329_checked

def box30328_17_gram325 : Tree 12 := .split 5 0x6052612071a5a1522150 0 7 (45816331701842) box30328_17_gram326 box30328_17_gram327
private theorem box30328_17_gram325_checked : box30328_17_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram323_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram325_run box30328_17_gram325_left_eq box30328_17_gram325_right_eq box30328_17_gram326_checked box30328_17_gram327_checked

def box30328_17_gram323 : Tree 12 := .split 6 0x72b565b7b2a672a6a6b5ba75 0 5 (184070452786755) box30328_17_gram324 box30328_17_gram325
private theorem box30328_17_gram323_checked : box30328_17_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram322_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram323_run box30328_17_gram323_left_eq box30328_17_gram323_right_eq box30328_17_gram324_checked box30328_17_gram325_checked

private def box30328_17_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram322_right.bind (run row30328Orientation.signs 3 0x706550626570))).map Grid.toRows)
private def box30328_17_gram330_run0 : Option (Grid 12) := box30328_17_gram330_run0Rows.map Grid.ofRows
private theorem box30328_17_gram330_run0_eq : (box30328_17_gram322_right.bind (run row30328Orientation.signs 3 0x706550626570)) = box30328_17_gram330_run0 := by decide +kernel

private theorem box30328_17_gram330_run : box30328_17_gram322_right.bind (run row30328Orientation.signs 3 0x706550626570) = box30328_17_gram330_run0 :=
  box30328_17_gram330_run0_eq

def box30328_17_gram330 : Tree 12 := .close 3 0x706550626570
private theorem box30328_17_gram330_checked : box30328_17_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram322_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram330_run (by decide +kernel)

def box30328_17_gram322 : Tree 12 := .split 0 0x0 5 7 (-81796091322116) box30328_17_gram323 box30328_17_gram330
private theorem box30328_17_gram322_checked : box30328_17_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram321_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram322_run box30328_17_gram322_left_eq box30328_17_gram322_right_eq box30328_17_gram323_checked box30328_17_gram330_checked

private def box30328_17_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram321_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_17_gram331_run0 : Option (Grid 12) := box30328_17_gram331_run0Rows.map Grid.ofRows
private theorem box30328_17_gram331_run0_eq : (box30328_17_gram321_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_17_gram331_run0 := by decide +kernel

private theorem box30328_17_gram331_run : box30328_17_gram321_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_17_gram331_run0 :=
  box30328_17_gram331_run0_eq

private def box30328_17_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram331_run0 0 0 5 7 (-81796091322116) false).map Grid.toRows)
private def box30328_17_gram331_left : Option (Grid 12) := box30328_17_gram331_leftRows.map Grid.ofRows
private theorem box30328_17_gram331_left_eq : splitChild? row30328Orientation.signs box30328_17_gram331_run0 0 0 5 7 (-81796091322116) false = box30328_17_gram331_left := by decide +kernel

private def box30328_17_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram331_run0 0 0 5 7 (-81796091322116) true).map Grid.toRows)
private def box30328_17_gram331_right : Option (Grid 12) := box30328_17_gram331_rightRows.map Grid.ofRows
private theorem box30328_17_gram331_right_eq : splitChild? row30328Orientation.signs box30328_17_gram331_run0 0 0 5 7 (-81796091322116) true = box30328_17_gram331_right := by decide +kernel

private def box30328_17_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram331_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75))).map Grid.toRows)
private def box30328_17_gram332_run0 : Option (Grid 12) := box30328_17_gram332_run0Rows.map Grid.ofRows
private theorem box30328_17_gram332_run0_eq : (box30328_17_gram331_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75)) = box30328_17_gram332_run0 := by decide +kernel

private theorem box30328_17_gram332_run : box30328_17_gram331_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75) = box30328_17_gram332_run0 :=
  box30328_17_gram332_run0_eq

private def box30328_17_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram332_run0 0 0 0 5 (184070452786755) false).map Grid.toRows)
private def box30328_17_gram332_left : Option (Grid 12) := box30328_17_gram332_leftRows.map Grid.ofRows
private theorem box30328_17_gram332_left_eq : splitChild? row30328Orientation.signs box30328_17_gram332_run0 0 0 0 5 (184070452786755) false = box30328_17_gram332_left := by decide +kernel

private def box30328_17_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram332_run0 0 0 0 5 (184070452786755) true).map Grid.toRows)
private def box30328_17_gram332_right : Option (Grid 12) := box30328_17_gram332_rightRows.map Grid.ofRows
private theorem box30328_17_gram332_right_eq : splitChild? row30328Orientation.signs box30328_17_gram332_run0 0 0 0 5 (184070452786755) true = box30328_17_gram332_right := by decide +kernel

private def box30328_17_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram332_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_17_gram333_run0 : Option (Grid 12) := box30328_17_gram333_run0Rows.map Grid.ofRows
private theorem box30328_17_gram333_run0_eq : (box30328_17_gram332_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_17_gram333_run0 := by decide +kernel

private theorem box30328_17_gram333_run : box30328_17_gram332_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_17_gram333_run0 :=
  box30328_17_gram333_run0_eq

private def box30328_17_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram333_run0 0 0 0 7 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram333_left : Option (Grid 12) := box30328_17_gram333_leftRows.map Grid.ofRows
private theorem box30328_17_gram333_left_eq : splitChild? row30328Orientation.signs box30328_17_gram333_run0 0 0 0 7 (91901038730146) false = box30328_17_gram333_left := by decide +kernel

private def box30328_17_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram333_run0 0 0 0 7 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram333_right : Option (Grid 12) := box30328_17_gram333_rightRows.map Grid.ofRows
private theorem box30328_17_gram333_right_eq : splitChild? row30328Orientation.signs box30328_17_gram333_run0 0 0 0 7 (91901038730146) true = box30328_17_gram333_right := by decide +kernel

private def box30328_17_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram333_left.bind (run row30328Orientation.signs 12 0x705272a072507265a05165706520a120a076a6b560526570))).map Grid.toRows)
private def box30328_17_gram334_run0 : Option (Grid 12) := box30328_17_gram334_run0Rows.map Grid.ofRows
private theorem box30328_17_gram334_run0_eq : (box30328_17_gram333_left.bind (run row30328Orientation.signs 12 0x705272a072507265a05165706520a120a076a6b560526570)) = box30328_17_gram334_run0 := by decide +kernel

private theorem box30328_17_gram334_run : box30328_17_gram333_left.bind (run row30328Orientation.signs 12 0x705272a072507265a05165706520a120a076a6b560526570) = box30328_17_gram334_run0 :=
  box30328_17_gram334_run0_eq

def box30328_17_gram334 : Tree 12 := .close 12 0x705272a072507265a05165706520a120a076a6b560526570
private theorem box30328_17_gram334_checked : box30328_17_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram333_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram334_run (by decide +kernel)

private def box30328_17_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram333_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073))).map Grid.toRows)
private def box30328_17_gram335_run0 : Option (Grid 12) := box30328_17_gram335_run0Rows.map Grid.ofRows
private theorem box30328_17_gram335_run0_eq : (box30328_17_gram333_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073)) = box30328_17_gram335_run0 := by decide +kernel

private theorem box30328_17_gram335_run : box30328_17_gram333_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073) = box30328_17_gram335_run0 :=
  box30328_17_gram335_run0_eq

private def box30328_17_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram335_run0 0 0 5 7 (-101473667330707) false).map Grid.toRows)
private def box30328_17_gram335_left : Option (Grid 12) := box30328_17_gram335_leftRows.map Grid.ofRows
private theorem box30328_17_gram335_left_eq : splitChild? row30328Orientation.signs box30328_17_gram335_run0 0 0 5 7 (-101473667330707) false = box30328_17_gram335_left := by decide +kernel

private def box30328_17_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram335_run0 0 0 5 7 (-101473667330707) true).map Grid.toRows)
private def box30328_17_gram335_right : Option (Grid 12) := box30328_17_gram335_rightRows.map Grid.ofRows
private theorem box30328_17_gram335_right_eq : splitChild? row30328Orientation.signs box30328_17_gram335_run0 0 0 5 7 (-101473667330707) true = box30328_17_gram335_right := by decide +kernel

private def box30328_17_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram335_left.bind (run row30328Orientation.signs 32 0x875287327260326063b882b6b3768673607363b8b37672b5867582a06370873063b880736372a0528052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675))).map Grid.toRows)
private def box30328_17_gram336_run0 : Option (Grid 12) := box30328_17_gram336_run0Rows.map Grid.ofRows
private theorem box30328_17_gram336_run0_eq : (box30328_17_gram335_left.bind (run row30328Orientation.signs 32 0x875287327260326063b882b6b3768673607363b8b37672b5867582a06370873063b880736372a0528052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675)) = box30328_17_gram336_run0 := by decide +kernel

private def box30328_17_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram336_run0.bind (run row30328Orientation.signs 4 0x8752873272603260))).map Grid.toRows)
private def box30328_17_gram336_run32 : Option (Grid 12) := box30328_17_gram336_run32Rows.map Grid.ofRows
private theorem box30328_17_gram336_run32_eq : (box30328_17_gram336_run0.bind (run row30328Orientation.signs 4 0x8752873272603260)) = box30328_17_gram336_run32 := by decide +kernel

private theorem box30328_17_gram336_run : box30328_17_gram335_left.bind (run row30328Orientation.signs 36 0x875287327260326063b882b6b3768673607363b8b37672b5867582a06370873063b880736372a0528052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675) = box30328_17_gram336_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x875287327260326063b882b6b3768673607363b8b37672b5867582a06370873063b880736372a0528052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675 box30328_17_gram336_run0_eq (box30328_17_gram336_run32_eq)

def box30328_17_gram336 : Tree 12 := .close 36 0x875287327260326063b882b6b3768673607363b8b37672b5867582a06370873063b880736372a0528052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675
private theorem box30328_17_gram336_checked : box30328_17_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram335_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram336_run (by decide +kernel)

private def box30328_17_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram335_right.bind (run row30328Orientation.signs 18 0x60b88073b0528052605282a06570a8b765b765a7b0a782b6b2a6a07687b5a6b5ba758675))).map Grid.toRows)
private def box30328_17_gram337_run0 : Option (Grid 12) := box30328_17_gram337_run0Rows.map Grid.ofRows
private theorem box30328_17_gram337_run0_eq : (box30328_17_gram335_right.bind (run row30328Orientation.signs 18 0x60b88073b0528052605282a06570a8b765b765a7b0a782b6b2a6a07687b5a6b5ba758675)) = box30328_17_gram337_run0 := by decide +kernel

private theorem box30328_17_gram337_run : box30328_17_gram335_right.bind (run row30328Orientation.signs 18 0x60b88073b0528052605282a06570a8b765b765a7b0a782b6b2a6a07687b5a6b5ba758675) = box30328_17_gram337_run0 :=
  box30328_17_gram337_run0_eq

def box30328_17_gram337 : Tree 12 := .close 18 0x60b88073b0528052605282a06570a8b765b765a7b0a782b6b2a6a07687b5a6b5ba758675
private theorem box30328_17_gram337_checked : box30328_17_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram335_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram337_run (by decide +kernel)

def box30328_17_gram335 : Tree 12 := .split 6 0x8230327072a0b0a7a0738073 5 7 (-101473667330707) box30328_17_gram336 box30328_17_gram337
private theorem box30328_17_gram335_checked : box30328_17_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram333_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram335_run box30328_17_gram335_left_eq box30328_17_gram335_right_eq box30328_17_gram336_checked box30328_17_gram337_checked

def box30328_17_gram333 : Tree 12 := .split 3 0xb05260522150 0 7 (91901038730146) box30328_17_gram334 box30328_17_gram335
private theorem box30328_17_gram333_checked : box30328_17_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram332_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram333_run box30328_17_gram333_left_eq box30328_17_gram333_right_eq box30328_17_gram334_checked box30328_17_gram335_checked

private def box30328_17_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram332_right.bind (run row30328Orientation.signs 4 0x6052652060522150))).map Grid.toRows)
private def box30328_17_gram338_run0 : Option (Grid 12) := box30328_17_gram338_run0Rows.map Grid.ofRows
private theorem box30328_17_gram338_run0_eq : (box30328_17_gram332_right.bind (run row30328Orientation.signs 4 0x6052652060522150)) = box30328_17_gram338_run0 := by decide +kernel

private theorem box30328_17_gram338_run : box30328_17_gram332_right.bind (run row30328Orientation.signs 4 0x6052652060522150) = box30328_17_gram338_run0 :=
  box30328_17_gram338_run0_eq

private def box30328_17_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram338_run0 0 0 0 7 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram338_left : Option (Grid 12) := box30328_17_gram338_leftRows.map Grid.ofRows
private theorem box30328_17_gram338_left_eq : splitChild? row30328Orientation.signs box30328_17_gram338_run0 0 0 0 7 (91901038730146) false = box30328_17_gram338_left := by decide +kernel

private def box30328_17_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram338_run0 0 0 0 7 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram338_right : Option (Grid 12) := box30328_17_gram338_rightRows.map Grid.ofRows
private theorem box30328_17_gram338_right_eq : splitChild? row30328Orientation.signs box30328_17_gram338_run0 0 0 0 7 (91901038730146) true = box30328_17_gram338_right := by decide +kernel

private theorem box30328_17_gram339_run : box30328_17_gram338_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram338_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram338_left

private def box30328_17_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram338_left 0 0 5 7 (-101473667330707) false).map Grid.toRows)
private def box30328_17_gram339_left : Option (Grid 12) := box30328_17_gram339_leftRows.map Grid.ofRows
private theorem box30328_17_gram339_left_eq : splitChild? row30328Orientation.signs box30328_17_gram338_left 0 0 5 7 (-101473667330707) false = box30328_17_gram339_left := by decide +kernel

private def box30328_17_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram338_left 0 0 5 7 (-101473667330707) true).map Grid.toRows)
private def box30328_17_gram339_right : Option (Grid 12) := box30328_17_gram339_rightRows.map Grid.ofRows
private theorem box30328_17_gram339_right_eq : splitChild? row30328Orientation.signs box30328_17_gram338_left 0 0 5 7 (-101473667330707) true = box30328_17_gram339_right := by decide +kernel

private def box30328_17_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram339_left.bind (run row30328Orientation.signs 11 0xb1a5a15260526520a2b5605265b7b3a7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_17_gram340_run0 : Option (Grid 12) := box30328_17_gram340_run0Rows.map Grid.ofRows
private theorem box30328_17_gram340_run0_eq : (box30328_17_gram339_left.bind (run row30328Orientation.signs 11 0xb1a5a15260526520a2b5605265b7b3a7b2a6a6b5ba75)) = box30328_17_gram340_run0 := by decide +kernel

private theorem box30328_17_gram340_run : box30328_17_gram339_left.bind (run row30328Orientation.signs 11 0xb1a5a15260526520a2b5605265b7b3a7b2a6a6b5ba75) = box30328_17_gram340_run0 :=
  box30328_17_gram340_run0_eq

private def box30328_17_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram340_run0 0 0 0 5 (195591629543831) false).map Grid.toRows)
private def box30328_17_gram340_left : Option (Grid 12) := box30328_17_gram340_leftRows.map Grid.ofRows
private theorem box30328_17_gram340_left_eq : splitChild? row30328Orientation.signs box30328_17_gram340_run0 0 0 0 5 (195591629543831) false = box30328_17_gram340_left := by decide +kernel

private def box30328_17_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram340_run0 0 0 0 5 (195591629543831) true).map Grid.toRows)
private def box30328_17_gram340_right : Option (Grid 12) := box30328_17_gram340_rightRows.map Grid.ofRows
private theorem box30328_17_gram340_right_eq : splitChild? row30328Orientation.signs box30328_17_gram340_run0 0 0 0 5 (195591629543831) true = box30328_17_gram340_right := by decide +kernel

private def box30328_17_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram340_left.bind (run row30328Orientation.signs 32 0x76507620652060b87083807380a2b052a832b071a05171b082a08730a8b782b680b68675b275a175876580736572a372a0726072b052b271b071a051327071207210a2b572b5b1a571a58765a152b052b25121506520))).map Grid.toRows)
private def box30328_17_gram341_run0 : Option (Grid 12) := box30328_17_gram341_run0Rows.map Grid.ofRows
private theorem box30328_17_gram341_run0_eq : (box30328_17_gram340_left.bind (run row30328Orientation.signs 32 0x76507620652060b87083807380a2b052a832b071a05171b082a08730a8b782b680b68675b275a175876580736572a372a0726072b052b271b071a051327071207210a2b572b5b1a571a58765a152b052b25121506520)) = box30328_17_gram341_run0 := by decide +kernel

private def box30328_17_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram341_run0.bind (run row30328Orientation.signs 11 0x76507620652060b87083807380a2b052a832b071a051))).map Grid.toRows)
private def box30328_17_gram341_run32 : Option (Grid 12) := box30328_17_gram341_run32Rows.map Grid.ofRows
private theorem box30328_17_gram341_run32_eq : (box30328_17_gram341_run0.bind (run row30328Orientation.signs 11 0x76507620652060b87083807380a2b052a832b071a051)) = box30328_17_gram341_run32 := by decide +kernel

private theorem box30328_17_gram341_run : box30328_17_gram340_left.bind (run row30328Orientation.signs 43 0x76507620652060b87083807380a2b052a832b071a05171b082a08730a8b782b680b68675b275a175876580736572a372a0726072b052b271b071a051327071207210a2b572b5b1a571a58765a152b052b25121506520) = box30328_17_gram341_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x76507620652060b87083807380a2b052a832b071a05171b082a08730a8b782b680b68675b275a175876580736572a372a0726072b052b271b071a051327071207210a2b572b5b1a571a58765a152b052b25121506520 box30328_17_gram341_run0_eq (box30328_17_gram341_run32_eq)

def box30328_17_gram341 : Tree 12 := .close 43 0x76507620652060b87083807380a2b052a832b071a05171b082a08730a8b782b680b68675b275a175876580736572a372a0726072b052b271b071a051327071207210a2b572b5b1a571a58765a152b052b25121506520
private theorem box30328_17_gram341_checked : box30328_17_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram340_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram341_run (by decide +kernel)

private def box30328_17_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram340_right.bind (run row30328Orientation.signs 32 0x87658763637087307620652063b8b3767285867380736073805282a06370873063b8a8b782b6b3768765867380738052605282a063708730652063b8a8b7b3768765807380526052a05182a063706520a8b782b68675876580736372a072a1526052a051327065207210a2b572b571a58765a1526052b25121506520))).map Grid.toRows)
private def box30328_17_gram342_run0 : Option (Grid 12) := box30328_17_gram342_run0Rows.map Grid.ofRows
private theorem box30328_17_gram342_run0_eq : (box30328_17_gram340_right.bind (run row30328Orientation.signs 32 0x87658763637087307620652063b8b3767285867380736073805282a06370873063b8a8b782b6b3768765867380738052605282a063708730652063b8a8b7b3768765807380526052a05182a063706520a8b782b68675876580736372a072a1526052a051327065207210a2b572b571a58765a1526052b25121506520)) = box30328_17_gram342_run0 := by decide +kernel

private def box30328_17_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram342_run0.bind (run row30328Orientation.signs 30 0x87658763637087307620652063b8b3767285867380736073805282a06370873063b8a8b782b6b3768765867380738052605282a063708730652063b8))).map Grid.toRows)
private def box30328_17_gram342_run32 : Option (Grid 12) := box30328_17_gram342_run32Rows.map Grid.ofRows
private theorem box30328_17_gram342_run32_eq : (box30328_17_gram342_run0.bind (run row30328Orientation.signs 30 0x87658763637087307620652063b8b3767285867380736073805282a06370873063b8a8b782b6b3768765867380738052605282a063708730652063b8)) = box30328_17_gram342_run32 := by decide +kernel

private theorem box30328_17_gram342_run : box30328_17_gram340_right.bind (run row30328Orientation.signs 62 0x87658763637087307620652063b8b3767285867380736073805282a06370873063b8a8b782b6b3768765867380738052605282a063708730652063b8a8b7b3768765807380526052a05182a063706520a8b782b68675876580736372a072a1526052a051327065207210a2b572b571a58765a1526052b25121506520) = box30328_17_gram342_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x87658763637087307620652063b8b3767285867380736073805282a06370873063b8a8b782b6b3768765867380738052605282a063708730652063b8a8b7b3768765807380526052a05182a063706520a8b782b68675876580736372a072a1526052a051327065207210a2b572b571a58765a1526052b25121506520 box30328_17_gram342_run0_eq (box30328_17_gram342_run32_eq)

def box30328_17_gram342 : Tree 12 := .close 62 0x87658763637087307620652063b8b3767285867380736073805282a06370873063b8a8b782b6b3768765867380738052605282a063708730652063b8a8b7b3768765807380526052a05182a063706520a8b782b68675876580736372a072a1526052a051327065207210a2b572b571a58765a1526052b25121506520
private theorem box30328_17_gram342_checked : box30328_17_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram340_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram342_run (by decide +kernel)

def box30328_17_gram340 : Tree 12 := .split 11 0xb1a5a15260526520a2b5605265b7b3a7b2a6a6b5ba75 0 5 (195591629543831) box30328_17_gram341 box30328_17_gram342
private theorem box30328_17_gram340_checked : box30328_17_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram339_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram340_run box30328_17_gram340_left_eq box30328_17_gram340_right_eq box30328_17_gram341_checked box30328_17_gram342_checked

private def box30328_17_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram339_right.bind (run row30328Orientation.signs 29 0x807570838073805282a087608730a8b782b680b6867587658073b0526052657087606520b2a6a076a6b5867580736052657065b765a787b5ba75))).map Grid.toRows)
private def box30328_17_gram343_run0 : Option (Grid 12) := box30328_17_gram343_run0Rows.map Grid.ofRows
private theorem box30328_17_gram343_run0_eq : (box30328_17_gram339_right.bind (run row30328Orientation.signs 29 0x807570838073805282a087608730a8b782b680b6867587658073b0526052657087606520b2a6a076a6b5867580736052657065b765a787b5ba75)) = box30328_17_gram343_run0 := by decide +kernel

private theorem box30328_17_gram343_run : box30328_17_gram339_right.bind (run row30328Orientation.signs 29 0x807570838073805282a087608730a8b782b680b6867587658073b0526052657087606520b2a6a076a6b5867580736052657065b765a787b5ba75) = box30328_17_gram343_run0 :=
  box30328_17_gram343_run0_eq

def box30328_17_gram343 : Tree 12 := .close 29 0x807570838073805282a087608730a8b782b680b6867587658073b0526052657087606520b2a6a076a6b5867580736052657065b765a787b5ba75
private theorem box30328_17_gram343_checked : box30328_17_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram339_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram343_run (by decide +kernel)

def box30328_17_gram339 : Tree 12 := .split 0 0x0 5 7 (-101473667330707) box30328_17_gram340 box30328_17_gram343
private theorem box30328_17_gram339_checked : box30328_17_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram338_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram339_run box30328_17_gram339_left_eq box30328_17_gram339_right_eq box30328_17_gram340_checked box30328_17_gram343_checked

private def box30328_17_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram338_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_17_gram344_run0 : Option (Grid 12) := box30328_17_gram344_run0Rows.map Grid.ofRows
private theorem box30328_17_gram344_run0_eq : (box30328_17_gram338_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_17_gram344_run0 := by decide +kernel

private theorem box30328_17_gram344_run : box30328_17_gram338_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_17_gram344_run0 :=
  box30328_17_gram344_run0_eq

private def box30328_17_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram344_run0 0 0 5 7 (-101473667330707) false).map Grid.toRows)
private def box30328_17_gram344_left : Option (Grid 12) := box30328_17_gram344_leftRows.map Grid.ofRows
private theorem box30328_17_gram344_left_eq : splitChild? row30328Orientation.signs box30328_17_gram344_run0 0 0 5 7 (-101473667330707) false = box30328_17_gram344_left := by decide +kernel

private def box30328_17_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram344_run0 0 0 5 7 (-101473667330707) true).map Grid.toRows)
private def box30328_17_gram344_right : Option (Grid 12) := box30328_17_gram344_rightRows.map Grid.ofRows
private theorem box30328_17_gram344_right_eq : splitChild? row30328Orientation.signs box30328_17_gram344_run0 0 0 5 7 (-101473667330707) true = box30328_17_gram344_right := by decide +kernel

private def box30328_17_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram344_left.bind (run row30328Orientation.signs 28 0x7063605263707630652063b8b3768673607360526370652063b8b3768675876560526370652063b863726052327065b7b3a772b5ba758675))).map Grid.toRows)
private def box30328_17_gram345_run0 : Option (Grid 12) := box30328_17_gram345_run0Rows.map Grid.ofRows
private theorem box30328_17_gram345_run0_eq : (box30328_17_gram344_left.bind (run row30328Orientation.signs 28 0x7063605263707630652063b8b3768673607360526370652063b8b3768675876560526370652063b863726052327065b7b3a772b5ba758675)) = box30328_17_gram345_run0 := by decide +kernel

private theorem box30328_17_gram345_run : box30328_17_gram344_left.bind (run row30328Orientation.signs 28 0x7063605263707630652063b8b3768673607360526370652063b8b3768675876560526370652063b863726052327065b7b3a772b5ba758675) = box30328_17_gram345_run0 :=
  box30328_17_gram345_run0_eq

def box30328_17_gram345 : Tree 12 := .close 28 0x7063605263707630652063b8b3768673607360526370652063b8b3768675876560526370652063b863726052327065b7b3a772b5ba758675
private theorem box30328_17_gram345_checked : box30328_17_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram344_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram345_run (by decide +kernel)

private def box30328_17_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram344_right.bind (run row30328Orientation.signs 16 0x8073805282a0876082b6b2a6a076a6b5867580736052a8b765b765a787b5ba75))).map Grid.toRows)
private def box30328_17_gram346_run0 : Option (Grid 12) := box30328_17_gram346_run0Rows.map Grid.ofRows
private theorem box30328_17_gram346_run0_eq : (box30328_17_gram344_right.bind (run row30328Orientation.signs 16 0x8073805282a0876082b6b2a6a076a6b5867580736052a8b765b765a787b5ba75)) = box30328_17_gram346_run0 := by decide +kernel

private theorem box30328_17_gram346_run : box30328_17_gram344_right.bind (run row30328Orientation.signs 16 0x8073805282a0876082b6b2a6a076a6b5867580736052a8b765b765a787b5ba75) = box30328_17_gram346_run0 :=
  box30328_17_gram346_run0_eq

def box30328_17_gram346 : Tree 12 := .close 16 0x8073805282a0876082b6b2a6a076a6b5867580736052a8b765b765a787b5ba75
private theorem box30328_17_gram346_checked : box30328_17_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram344_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram346_run (by decide +kernel)

def box30328_17_gram344 : Tree 12 := .split 2 0x72a0a073 5 7 (-101473667330707) box30328_17_gram345 box30328_17_gram346
private theorem box30328_17_gram344_checked : box30328_17_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram338_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram344_run box30328_17_gram344_left_eq box30328_17_gram344_right_eq box30328_17_gram345_checked box30328_17_gram346_checked

def box30328_17_gram338 : Tree 12 := .split 4 0x6052652060522150 0 7 (91901038730146) box30328_17_gram339 box30328_17_gram344
private theorem box30328_17_gram338_checked : box30328_17_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram332_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram338_run box30328_17_gram338_left_eq box30328_17_gram338_right_eq box30328_17_gram339_checked box30328_17_gram344_checked

def box30328_17_gram332 : Tree 12 := .split 6 0x72b5b2a6a6b765b787b5ba75 0 5 (184070452786755) box30328_17_gram333 box30328_17_gram338
private theorem box30328_17_gram332_checked : box30328_17_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram331_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram332_run box30328_17_gram332_left_eq box30328_17_gram332_right_eq box30328_17_gram333_checked box30328_17_gram338_checked

private def box30328_17_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram331_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_17_gram347_run0 : Option (Grid 12) := box30328_17_gram347_run0Rows.map Grid.ofRows
private theorem box30328_17_gram347_run0_eq : (box30328_17_gram331_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_17_gram347_run0 := by decide +kernel

private theorem box30328_17_gram347_run : box30328_17_gram331_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_17_gram347_run0 :=
  box30328_17_gram347_run0_eq

def box30328_17_gram347 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_17_gram347_checked : box30328_17_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram331_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram347_run (by decide +kernel)

def box30328_17_gram331 : Tree 12 := .split 1 0xa073 5 7 (-81796091322116) box30328_17_gram332 box30328_17_gram347
private theorem box30328_17_gram331_checked : box30328_17_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram321_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram331_run box30328_17_gram331_left_eq box30328_17_gram331_right_eq box30328_17_gram332_checked box30328_17_gram347_checked

def box30328_17_gram321 : Tree 12 := .split 2 0xa0526052 0 7 (68858685215994) box30328_17_gram322 box30328_17_gram331
private theorem box30328_17_gram321_checked : box30328_17_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram311_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram321_run box30328_17_gram321_left_eq box30328_17_gram321_right_eq box30328_17_gram322_checked box30328_17_gram331_checked

def box30328_17_gram311 : Tree 12 := .split 2 0x65b765a7 0 5 (161028099272603) box30328_17_gram312 box30328_17_gram321
theorem box30328_17_gram311_checked : box30328_17_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram105_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram311_run box30328_17_gram311_left_eq box30328_17_gram311_right_eq box30328_17_gram312_checked box30328_17_gram321_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
