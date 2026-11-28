module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram111_right.bind (run row30328Orientation.signs 3 0x75a665b765a7))).map Grid.toRows)
private def box30328_18_gram335_run0 : Option (Grid 12) := box30328_18_gram335_run0Rows.map Grid.ofRows
private theorem box30328_18_gram335_run0_eq : (box30328_18_gram111_right.bind (run row30328Orientation.signs 3 0x75a665b765a7)) = box30328_18_gram335_run0 := by decide +kernel

private theorem box30328_18_gram335_run : box30328_18_gram111_right.bind (run row30328Orientation.signs 3 0x75a665b765a7) = box30328_18_gram335_run0 :=
  box30328_18_gram335_run0_eq

private def box30328_18_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram335_run0 0 0 0 5 (161302494906259) false).map Grid.toRows)
private def box30328_18_gram335_left : Option (Grid 12) := box30328_18_gram335_leftRows.map Grid.ofRows
private theorem box30328_18_gram335_left_eq : splitChild? row30328Orientation.signs box30328_18_gram335_run0 0 0 0 5 (161302494906259) false = box30328_18_gram335_left := by decide +kernel

private def box30328_18_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram335_run0 0 0 0 5 (161302494906259) true).map Grid.toRows)
private def box30328_18_gram335_right : Option (Grid 12) := box30328_18_gram335_rightRows.map Grid.ofRows
private theorem box30328_18_gram335_right_eq : splitChild? row30328Orientation.signs box30328_18_gram335_run0 0 0 0 5 (161302494906259) true = box30328_18_gram335_right := by decide +kernel

private def box30328_18_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram335_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_18_gram336_run0 : Option (Grid 12) := box30328_18_gram336_run0Rows.map Grid.ofRows
private theorem box30328_18_gram336_run0_eq : (box30328_18_gram335_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_18_gram336_run0 := by decide +kernel

private theorem box30328_18_gram336_run : box30328_18_gram335_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_18_gram336_run0 :=
  box30328_18_gram336_run0_eq

private def box30328_18_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram336_run0 0 0 0 7 (69312436210029) false).map Grid.toRows)
private def box30328_18_gram336_left : Option (Grid 12) := box30328_18_gram336_leftRows.map Grid.ofRows
private theorem box30328_18_gram336_left_eq : splitChild? row30328Orientation.signs box30328_18_gram336_run0 0 0 0 7 (69312436210029) false = box30328_18_gram336_left := by decide +kernel

private def box30328_18_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram336_run0 0 0 0 7 (69312436210029) true).map Grid.toRows)
private def box30328_18_gram336_right : Option (Grid 12) := box30328_18_gram336_rightRows.map Grid.ofRows
private theorem box30328_18_gram336_right_eq : splitChild? row30328Orientation.signs box30328_18_gram336_run0 0 0 0 7 (69312436210029) true = box30328_18_gram336_right := by decide +kernel

private def box30328_18_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram336_left.bind (run row30328Orientation.signs 3 0x706565707650))).map Grid.toRows)
private def box30328_18_gram337_run0 : Option (Grid 12) := box30328_18_gram337_run0Rows.map Grid.ofRows
private theorem box30328_18_gram337_run0_eq : (box30328_18_gram336_left.bind (run row30328Orientation.signs 3 0x706565707650)) = box30328_18_gram337_run0 := by decide +kernel

private theorem box30328_18_gram337_run : box30328_18_gram336_left.bind (run row30328Orientation.signs 3 0x706565707650) = box30328_18_gram337_run0 :=
  box30328_18_gram337_run0_eq

def box30328_18_gram337 : Tree 12 := .close 3 0x706565707650
private theorem box30328_18_gram337_checked : box30328_18_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram336_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram337_run (by decide +kernel)

private theorem box30328_18_gram338_run : box30328_18_gram336_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram336_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram336_right

private def box30328_18_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram336_right 0 0 5 7 (-82637645565363) false).map Grid.toRows)
private def box30328_18_gram338_left : Option (Grid 12) := box30328_18_gram338_leftRows.map Grid.ofRows
private theorem box30328_18_gram338_left_eq : splitChild? row30328Orientation.signs box30328_18_gram336_right 0 0 5 7 (-82637645565363) false = box30328_18_gram338_left := by decide +kernel

private def box30328_18_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram336_right 0 0 5 7 (-82637645565363) true).map Grid.toRows)
private def box30328_18_gram338_right : Option (Grid 12) := box30328_18_gram338_rightRows.map Grid.ofRows
private theorem box30328_18_gram338_right_eq : splitChild? row30328Orientation.signs box30328_18_gram336_right 0 0 5 7 (-82637645565363) true = box30328_18_gram338_right := by decide +kernel

private def box30328_18_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram338_left.bind (run row30328Orientation.signs 2 0x65b7ba75))).map Grid.toRows)
private def box30328_18_gram339_run0 : Option (Grid 12) := box30328_18_gram339_run0Rows.map Grid.ofRows
private theorem box30328_18_gram339_run0_eq : (box30328_18_gram338_left.bind (run row30328Orientation.signs 2 0x65b7ba75)) = box30328_18_gram339_run0 := by decide +kernel

private theorem box30328_18_gram339_run : box30328_18_gram338_left.bind (run row30328Orientation.signs 2 0x65b7ba75) = box30328_18_gram339_run0 :=
  box30328_18_gram339_run0_eq

private def box30328_18_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram339_run0 0 0 0 5 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram339_left : Option (Grid 12) := box30328_18_gram339_leftRows.map Grid.ofRows
private theorem box30328_18_gram339_left_eq : splitChild? row30328Orientation.signs box30328_18_gram339_run0 0 0 0 5 (138304980232201) false = box30328_18_gram339_left := by decide +kernel

private def box30328_18_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram339_run0 0 0 0 5 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram339_right : Option (Grid 12) := box30328_18_gram339_rightRows.map Grid.ofRows
private theorem box30328_18_gram339_right_eq : splitChild? row30328Orientation.signs box30328_18_gram339_run0 0 0 0 5 (138304980232201) true = box30328_18_gram339_right := by decide +kernel

private def box30328_18_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram339_left.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_18_gram340_run0 : Option (Grid 12) := box30328_18_gram340_run0Rows.map Grid.ofRows
private theorem box30328_18_gram340_run0_eq : (box30328_18_gram339_left.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_18_gram340_run0 := by decide +kernel

private theorem box30328_18_gram340_run : box30328_18_gram339_left.bind (run row30328Orientation.signs 2 0x60756570) = box30328_18_gram340_run0 :=
  box30328_18_gram340_run0_eq

def box30328_18_gram340 : Tree 12 := .close 2 0x60756570
private theorem box30328_18_gram340_checked : box30328_18_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram339_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram340_run (by decide +kernel)

private def box30328_18_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram339_right.bind (run row30328Orientation.signs 19 0x70657562765265b072a0b0a7b0a5b0526052a0516570a120a076a6b5a0626052657060522150))).map Grid.toRows)
private def box30328_18_gram341_run0 : Option (Grid 12) := box30328_18_gram341_run0Rows.map Grid.ofRows
private theorem box30328_18_gram341_run0_eq : (box30328_18_gram339_right.bind (run row30328Orientation.signs 19 0x70657562765265b072a0b0a7b0a5b0526052a0516570a120a076a6b5a0626052657060522150)) = box30328_18_gram341_run0 := by decide +kernel

private theorem box30328_18_gram341_run : box30328_18_gram339_right.bind (run row30328Orientation.signs 19 0x70657562765265b072a0b0a7b0a5b0526052a0516570a120a076a6b5a0626052657060522150) = box30328_18_gram341_run0 :=
  box30328_18_gram341_run0_eq

def box30328_18_gram341 : Tree 12 := .close 19 0x70657562765265b072a0b0a7b0a5b0526052a0516570a120a076a6b5a0626052657060522150
private theorem box30328_18_gram341_checked : box30328_18_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram339_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram341_run (by decide +kernel)

def box30328_18_gram339 : Tree 12 := .split 2 0x65b7ba75 0 5 (138304980232201) box30328_18_gram340 box30328_18_gram341
private theorem box30328_18_gram339_checked : box30328_18_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram338_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram339_run box30328_18_gram339_left_eq box30328_18_gram339_right_eq box30328_18_gram340_checked box30328_18_gram341_checked

private def box30328_18_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram338_right.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_18_gram342_run0 : Option (Grid 12) := box30328_18_gram342_run0Rows.map Grid.ofRows
private theorem box30328_18_gram342_run0_eq : (box30328_18_gram338_right.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_18_gram342_run0 := by decide +kernel

private theorem box30328_18_gram342_run : box30328_18_gram338_right.bind (run row30328Orientation.signs 2 0x60756570) = box30328_18_gram342_run0 :=
  box30328_18_gram342_run0_eq

def box30328_18_gram342 : Tree 12 := .close 2 0x60756570
private theorem box30328_18_gram342_checked : box30328_18_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram338_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram342_run (by decide +kernel)

def box30328_18_gram338 : Tree 12 := .split 0 0x0 5 7 (-82637645565363) box30328_18_gram339 box30328_18_gram342
private theorem box30328_18_gram338_checked : box30328_18_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram336_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram338_run box30328_18_gram338_left_eq box30328_18_gram338_right_eq box30328_18_gram339_checked box30328_18_gram342_checked

def box30328_18_gram336 : Tree 12 := .split 1 0x6052 0 7 (69312436210029) box30328_18_gram337 box30328_18_gram338
private theorem box30328_18_gram336_checked : box30328_18_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram335_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram336_run box30328_18_gram336_left_eq box30328_18_gram336_right_eq box30328_18_gram337_checked box30328_18_gram338_checked

private def box30328_18_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram335_right.bind (run row30328Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box30328_18_gram343_run0 : Option (Grid 12) := box30328_18_gram343_run0Rows.map Grid.ofRows
private theorem box30328_18_gram343_run0_eq : (box30328_18_gram335_right.bind (run row30328Orientation.signs 2 0xa0526052)) = box30328_18_gram343_run0 := by decide +kernel

private theorem box30328_18_gram343_run : box30328_18_gram335_right.bind (run row30328Orientation.signs 2 0xa0526052) = box30328_18_gram343_run0 :=
  box30328_18_gram343_run0_eq

private def box30328_18_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram343_run0 0 0 0 7 (69312436210029) false).map Grid.toRows)
private def box30328_18_gram343_left : Option (Grid 12) := box30328_18_gram343_leftRows.map Grid.ofRows
private theorem box30328_18_gram343_left_eq : splitChild? row30328Orientation.signs box30328_18_gram343_run0 0 0 0 7 (69312436210029) false = box30328_18_gram343_left := by decide +kernel

private def box30328_18_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram343_run0 0 0 0 7 (69312436210029) true).map Grid.toRows)
private def box30328_18_gram343_right : Option (Grid 12) := box30328_18_gram343_rightRows.map Grid.ofRows
private theorem box30328_18_gram343_right_eq : splitChild? row30328Orientation.signs box30328_18_gram343_run0 0 0 0 7 (69312436210029) true = box30328_18_gram343_right := by decide +kernel

private theorem box30328_18_gram344_run : box30328_18_gram343_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram343_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram343_left

private def box30328_18_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram343_left 0 0 5 7 (-82637645565363) false).map Grid.toRows)
private def box30328_18_gram344_left : Option (Grid 12) := box30328_18_gram344_leftRows.map Grid.ofRows
private theorem box30328_18_gram344_left_eq : splitChild? row30328Orientation.signs box30328_18_gram343_left 0 0 5 7 (-82637645565363) false = box30328_18_gram344_left := by decide +kernel

private def box30328_18_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram343_left 0 0 5 7 (-82637645565363) true).map Grid.toRows)
private def box30328_18_gram344_right : Option (Grid 12) := box30328_18_gram344_rightRows.map Grid.ofRows
private theorem box30328_18_gram344_right_eq : splitChild? row30328Orientation.signs box30328_18_gram343_left 0 0 5 7 (-82637645565363) true = box30328_18_gram344_right := by decide +kernel

private def box30328_18_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram344_left.bind (run row30328Orientation.signs 6 0x72b565b7b2a672a6a6b5ba75))).map Grid.toRows)
private def box30328_18_gram345_run0 : Option (Grid 12) := box30328_18_gram345_run0Rows.map Grid.ofRows
private theorem box30328_18_gram345_run0_eq : (box30328_18_gram344_left.bind (run row30328Orientation.signs 6 0x72b565b7b2a672a6a6b5ba75)) = box30328_18_gram345_run0 := by decide +kernel

private theorem box30328_18_gram345_run : box30328_18_gram344_left.bind (run row30328Orientation.signs 6 0x72b565b7b2a672a6a6b5ba75) = box30328_18_gram345_run0 :=
  box30328_18_gram345_run0_eq

private def box30328_18_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram345_run0 0 0 0 5 (184300009580316) false).map Grid.toRows)
private def box30328_18_gram345_left : Option (Grid 12) := box30328_18_gram345_leftRows.map Grid.ofRows
private theorem box30328_18_gram345_left_eq : splitChild? row30328Orientation.signs box30328_18_gram345_run0 0 0 0 5 (184300009580316) false = box30328_18_gram345_left := by decide +kernel

private def box30328_18_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram345_run0 0 0 0 5 (184300009580316) true).map Grid.toRows)
private def box30328_18_gram345_right : Option (Grid 12) := box30328_18_gram345_rightRows.map Grid.ofRows
private theorem box30328_18_gram345_right_eq : splitChild? row30328Orientation.signs box30328_18_gram345_run0 0 0 0 5 (184300009580316) true = box30328_18_gram345_right := by decide +kernel

private def box30328_18_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram345_left.bind (run row30328Orientation.signs 9 0x7150712071a57265a1655062615265702150))).map Grid.toRows)
private def box30328_18_gram346_run0 : Option (Grid 12) := box30328_18_gram346_run0Rows.map Grid.ofRows
private theorem box30328_18_gram346_run0_eq : (box30328_18_gram345_left.bind (run row30328Orientation.signs 9 0x7150712071a57265a1655062615265702150)) = box30328_18_gram346_run0 := by decide +kernel

private theorem box30328_18_gram346_run : box30328_18_gram345_left.bind (run row30328Orientation.signs 9 0x7150712071a57265a1655062615265702150) = box30328_18_gram346_run0 :=
  box30328_18_gram346_run0_eq

def box30328_18_gram346 : Tree 12 := .close 9 0x7150712071a57265a1655062615265702150
private theorem box30328_18_gram346_checked : box30328_18_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram345_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram346_run (by decide +kernel)

private def box30328_18_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram345_right.bind (run row30328Orientation.signs 8 0x605265207120612071a5a15260522150))).map Grid.toRows)
private def box30328_18_gram347_run0 : Option (Grid 12) := box30328_18_gram347_run0Rows.map Grid.ofRows
private theorem box30328_18_gram347_run0_eq : (box30328_18_gram345_right.bind (run row30328Orientation.signs 8 0x605265207120612071a5a15260522150)) = box30328_18_gram347_run0 := by decide +kernel

private theorem box30328_18_gram347_run : box30328_18_gram345_right.bind (run row30328Orientation.signs 8 0x605265207120612071a5a15260522150) = box30328_18_gram347_run0 :=
  box30328_18_gram347_run0_eq

private def box30328_18_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram347_run0 0 0 0 7 (46314921535971) false).map Grid.toRows)
private def box30328_18_gram347_left : Option (Grid 12) := box30328_18_gram347_leftRows.map Grid.ofRows
private theorem box30328_18_gram347_left_eq : splitChild? row30328Orientation.signs box30328_18_gram347_run0 0 0 0 7 (46314921535971) false = box30328_18_gram347_left := by decide +kernel

private def box30328_18_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram347_run0 0 0 0 7 (46314921535971) true).map Grid.toRows)
private def box30328_18_gram347_right : Option (Grid 12) := box30328_18_gram347_rightRows.map Grid.ofRows
private theorem box30328_18_gram347_right_eq : splitChild? row30328Orientation.signs box30328_18_gram347_run0 0 0 0 7 (46314921535971) true = box30328_18_gram347_right := by decide +kernel

private def box30328_18_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram347_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120))).map Grid.toRows)
private def box30328_18_gram348_run0 : Option (Grid 12) := box30328_18_gram348_run0Rows.map Grid.ofRows
private theorem box30328_18_gram348_run0_eq : (box30328_18_gram347_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120)) = box30328_18_gram348_run0 := by decide +kernel

private theorem box30328_18_gram348_run : box30328_18_gram347_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120) = box30328_18_gram348_run0 :=
  box30328_18_gram348_run0_eq

def box30328_18_gram348 : Tree 12 := .close 6 0x506250216570217072507120
private theorem box30328_18_gram348_checked : box30328_18_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram347_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram348_run (by decide +kernel)

private def box30328_18_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram347_right.bind (run row30328Orientation.signs 1 0x6170))).map Grid.toRows)
private def box30328_18_gram349_run0 : Option (Grid 12) := box30328_18_gram349_run0Rows.map Grid.ofRows
private theorem box30328_18_gram349_run0_eq : (box30328_18_gram347_right.bind (run row30328Orientation.signs 1 0x6170)) = box30328_18_gram349_run0 := by decide +kernel

private theorem box30328_18_gram349_run : box30328_18_gram347_right.bind (run row30328Orientation.signs 1 0x6170) = box30328_18_gram349_run0 :=
  box30328_18_gram349_run0_eq

private def box30328_18_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram349_run0 0 0 5 7 (-102219438186402) false).map Grid.toRows)
private def box30328_18_gram349_left : Option (Grid 12) := box30328_18_gram349_leftRows.map Grid.ofRows
private theorem box30328_18_gram349_left_eq : splitChild? row30328Orientation.signs box30328_18_gram349_run0 0 0 5 7 (-102219438186402) false = box30328_18_gram349_left := by decide +kernel

private def box30328_18_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram349_run0 0 0 5 7 (-102219438186402) true).map Grid.toRows)
private def box30328_18_gram349_right : Option (Grid 12) := box30328_18_gram349_rightRows.map Grid.ofRows
private theorem box30328_18_gram349_right_eq : splitChild? row30328Orientation.signs box30328_18_gram349_run0 0 0 5 7 (-102219438186402) true = box30328_18_gram349_right := by decide +kernel

private def box30328_18_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram349_left.bind (run row30328Orientation.signs 32 0x807380a2a8728752705282a072a0a270a86072508730a8b782b680b6a6b58675b2657265b065807365726052a05172a06570a17587656572a0726072a05171b072a072b5a152b052b071b251a05121707120a0b7b1a571a5a1522170a2b572b571a5a152b052b2a6a6b5a2b5ba75))).map Grid.toRows)
private def box30328_18_gram350_run0 : Option (Grid 12) := box30328_18_gram350_run0Rows.map Grid.ofRows
private theorem box30328_18_gram350_run0_eq : (box30328_18_gram349_left.bind (run row30328Orientation.signs 32 0x807380a2a8728752705282a072a0a270a86072508730a8b782b680b6a6b58675b2657265b065807365726052a05172a06570a17587656572a0726072a05171b072a072b5a152b052b071b251a05121707120a0b7b1a571a5a1522170a2b572b571a5a152b052b2a6a6b5a2b5ba75)) = box30328_18_gram350_run0 := by decide +kernel

private def box30328_18_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram350_run0.bind (run row30328Orientation.signs 23 0x807380a2a8728752705282a072a0a270a86072508730a8b782b680b6a6b58675b2657265b065807365726052a051))).map Grid.toRows)
private def box30328_18_gram350_run32 : Option (Grid 12) := box30328_18_gram350_run32Rows.map Grid.ofRows
private theorem box30328_18_gram350_run32_eq : (box30328_18_gram350_run0.bind (run row30328Orientation.signs 23 0x807380a2a8728752705282a072a0a270a86072508730a8b782b680b6a6b58675b2657265b065807365726052a051)) = box30328_18_gram350_run32 := by decide +kernel

private theorem box30328_18_gram350_run : box30328_18_gram349_left.bind (run row30328Orientation.signs 55 0x807380a2a8728752705282a072a0a270a86072508730a8b782b680b6a6b58675b2657265b065807365726052a05172a06570a17587656572a0726072a05171b072a072b5a152b052b071b251a05121707120a0b7b1a571a5a1522170a2b572b571a5a152b052b2a6a6b5a2b5ba75) = box30328_18_gram350_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x807380a2a8728752705282a072a0a270a86072508730a8b782b680b6a6b58675b2657265b065807365726052a05172a06570a17587656572a0726072a05171b072a072b5a152b052b071b251a05121707120a0b7b1a571a5a1522170a2b572b571a5a152b052b2a6a6b5a2b5ba75 box30328_18_gram350_run0_eq (box30328_18_gram350_run32_eq)

def box30328_18_gram350 : Tree 12 := .close 55 0x807380a2a8728752705282a072a0a270a86072508730a8b782b680b6a6b58675b2657265b065807365726052a05172a06570a17587656572a0726072a05171b072a072b5a152b052b071b251a05121707120a0b7b1a571a5a1522170a2b572b571a5a152b052b2a6a6b5a2b5ba75
private theorem box30328_18_gram350_checked : box30328_18_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram349_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram350_run (by decide +kernel)

private def box30328_18_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram349_right.bind (run row30328Orientation.signs 15 0xa610a0b7a0b6b0a6a076a6b5ba756175b0756075a165b065b06250626570))).map Grid.toRows)
private def box30328_18_gram351_run0 : Option (Grid 12) := box30328_18_gram351_run0Rows.map Grid.ofRows
private theorem box30328_18_gram351_run0_eq : (box30328_18_gram349_right.bind (run row30328Orientation.signs 15 0xa610a0b7a0b6b0a6a076a6b5ba756175b0756075a165b065b06250626570)) = box30328_18_gram351_run0 := by decide +kernel

private theorem box30328_18_gram351_run : box30328_18_gram349_right.bind (run row30328Orientation.signs 15 0xa610a0b7a0b6b0a6a076a6b5ba756175b0756075a165b065b06250626570) = box30328_18_gram351_run0 :=
  box30328_18_gram351_run0_eq

def box30328_18_gram351 : Tree 12 := .close 15 0xa610a0b7a0b6b0a6a076a6b5ba756175b0756075a165b065b06250626570
private theorem box30328_18_gram351_checked : box30328_18_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram349_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram351_run (by decide +kernel)

def box30328_18_gram349 : Tree 12 := .split 1 0x6170 5 7 (-102219438186402) box30328_18_gram350 box30328_18_gram351
private theorem box30328_18_gram349_checked : box30328_18_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram347_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram349_run box30328_18_gram349_left_eq box30328_18_gram349_right_eq box30328_18_gram350_checked box30328_18_gram351_checked

def box30328_18_gram347 : Tree 12 := .split 8 0x605265207120612071a5a15260522150 0 7 (46314921535971) box30328_18_gram348 box30328_18_gram349
private theorem box30328_18_gram347_checked : box30328_18_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram345_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram347_run box30328_18_gram347_left_eq box30328_18_gram347_right_eq box30328_18_gram348_checked box30328_18_gram349_checked

def box30328_18_gram345 : Tree 12 := .split 6 0x72b565b7b2a672a6a6b5ba75 0 5 (184300009580316) box30328_18_gram346 box30328_18_gram347
private theorem box30328_18_gram345_checked : box30328_18_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram344_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram345_run box30328_18_gram345_left_eq box30328_18_gram345_right_eq box30328_18_gram346_checked box30328_18_gram347_checked

private def box30328_18_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram344_right.bind (run row30328Orientation.signs 3 0x706550626570))).map Grid.toRows)
private def box30328_18_gram352_run0 : Option (Grid 12) := box30328_18_gram352_run0Rows.map Grid.ofRows
private theorem box30328_18_gram352_run0_eq : (box30328_18_gram344_right.bind (run row30328Orientation.signs 3 0x706550626570)) = box30328_18_gram352_run0 := by decide +kernel

private theorem box30328_18_gram352_run : box30328_18_gram344_right.bind (run row30328Orientation.signs 3 0x706550626570) = box30328_18_gram352_run0 :=
  box30328_18_gram352_run0_eq

def box30328_18_gram352 : Tree 12 := .close 3 0x706550626570
private theorem box30328_18_gram352_checked : box30328_18_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram344_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram352_run (by decide +kernel)

def box30328_18_gram344 : Tree 12 := .split 0 0x0 5 7 (-82637645565363) box30328_18_gram345 box30328_18_gram352
private theorem box30328_18_gram344_checked : box30328_18_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram343_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram344_run box30328_18_gram344_left_eq box30328_18_gram344_right_eq box30328_18_gram345_checked box30328_18_gram352_checked

private def box30328_18_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram343_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_18_gram353_run0 : Option (Grid 12) := box30328_18_gram353_run0Rows.map Grid.ofRows
private theorem box30328_18_gram353_run0_eq : (box30328_18_gram343_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_18_gram353_run0 := by decide +kernel

private theorem box30328_18_gram353_run : box30328_18_gram343_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_18_gram353_run0 :=
  box30328_18_gram353_run0_eq

private def box30328_18_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram353_run0 0 0 5 7 (-82637645565363) false).map Grid.toRows)
private def box30328_18_gram353_left : Option (Grid 12) := box30328_18_gram353_leftRows.map Grid.ofRows
private theorem box30328_18_gram353_left_eq : splitChild? row30328Orientation.signs box30328_18_gram353_run0 0 0 5 7 (-82637645565363) false = box30328_18_gram353_left := by decide +kernel

private def box30328_18_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram353_run0 0 0 5 7 (-82637645565363) true).map Grid.toRows)
private def box30328_18_gram353_right : Option (Grid 12) := box30328_18_gram353_rightRows.map Grid.ofRows
private theorem box30328_18_gram353_right_eq : splitChild? row30328Orientation.signs box30328_18_gram353_run0 0 0 5 7 (-82637645565363) true = box30328_18_gram353_right := by decide +kernel

private def box30328_18_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram353_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75))).map Grid.toRows)
private def box30328_18_gram354_run0 : Option (Grid 12) := box30328_18_gram354_run0Rows.map Grid.ofRows
private theorem box30328_18_gram354_run0_eq : (box30328_18_gram353_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75)) = box30328_18_gram354_run0 := by decide +kernel

private theorem box30328_18_gram354_run : box30328_18_gram353_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75) = box30328_18_gram354_run0 :=
  box30328_18_gram354_run0_eq

private def box30328_18_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram354_run0 0 0 0 5 (184300009580316) false).map Grid.toRows)
private def box30328_18_gram354_left : Option (Grid 12) := box30328_18_gram354_leftRows.map Grid.ofRows
private theorem box30328_18_gram354_left_eq : splitChild? row30328Orientation.signs box30328_18_gram354_run0 0 0 0 5 (184300009580316) false = box30328_18_gram354_left := by decide +kernel

private def box30328_18_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram354_run0 0 0 0 5 (184300009580316) true).map Grid.toRows)
private def box30328_18_gram354_right : Option (Grid 12) := box30328_18_gram354_rightRows.map Grid.ofRows
private theorem box30328_18_gram354_right_eq : splitChild? row30328Orientation.signs box30328_18_gram354_run0 0 0 0 5 (184300009580316) true = box30328_18_gram354_right := by decide +kernel

private def box30328_18_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram354_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_18_gram355_run0 : Option (Grid 12) := box30328_18_gram355_run0Rows.map Grid.ofRows
private theorem box30328_18_gram355_run0_eq : (box30328_18_gram354_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_18_gram355_run0 := by decide +kernel

private theorem box30328_18_gram355_run : box30328_18_gram354_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_18_gram355_run0 :=
  box30328_18_gram355_run0_eq

private def box30328_18_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram355_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram355_left : Option (Grid 12) := box30328_18_gram355_leftRows.map Grid.ofRows
private theorem box30328_18_gram355_left_eq : splitChild? row30328Orientation.signs box30328_18_gram355_run0 0 0 0 7 (92309950884086) false = box30328_18_gram355_left := by decide +kernel

private def box30328_18_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram355_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram355_right : Option (Grid 12) := box30328_18_gram355_rightRows.map Grid.ofRows
private theorem box30328_18_gram355_right_eq : splitChild? row30328Orientation.signs box30328_18_gram355_run0 0 0 0 7 (92309950884086) true = box30328_18_gram355_right := by decide +kernel

private def box30328_18_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram355_left.bind (run row30328Orientation.signs 16 0x706565727562765272a0657072656052a05165706520a120a076a6b560526570))).map Grid.toRows)
private def box30328_18_gram356_run0 : Option (Grid 12) := box30328_18_gram356_run0Rows.map Grid.ofRows
private theorem box30328_18_gram356_run0_eq : (box30328_18_gram355_left.bind (run row30328Orientation.signs 16 0x706565727562765272a0657072656052a05165706520a120a076a6b560526570)) = box30328_18_gram356_run0 := by decide +kernel

private theorem box30328_18_gram356_run : box30328_18_gram355_left.bind (run row30328Orientation.signs 16 0x706565727562765272a0657072656052a05165706520a120a076a6b560526570) = box30328_18_gram356_run0 :=
  box30328_18_gram356_run0_eq

def box30328_18_gram356 : Tree 12 := .close 16 0x706565727562765272a0657072656052a05165706520a120a076a6b560526570
private theorem box30328_18_gram356_checked : box30328_18_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram355_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram356_run (by decide +kernel)

private def box30328_18_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram355_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073))).map Grid.toRows)
private def box30328_18_gram357_run0 : Option (Grid 12) := box30328_18_gram357_run0Rows.map Grid.ofRows
private theorem box30328_18_gram357_run0_eq : (box30328_18_gram355_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073)) = box30328_18_gram357_run0 := by decide +kernel

private theorem box30328_18_gram357_run : box30328_18_gram355_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073) = box30328_18_gram357_run0 :=
  box30328_18_gram357_run0_eq

private def box30328_18_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram357_run0 0 0 5 7 (-102219438186402) false).map Grid.toRows)
private def box30328_18_gram357_left : Option (Grid 12) := box30328_18_gram357_leftRows.map Grid.ofRows
private theorem box30328_18_gram357_left_eq : splitChild? row30328Orientation.signs box30328_18_gram357_run0 0 0 5 7 (-102219438186402) false = box30328_18_gram357_left := by decide +kernel

private def box30328_18_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram357_run0 0 0 5 7 (-102219438186402) true).map Grid.toRows)
private def box30328_18_gram357_right : Option (Grid 12) := box30328_18_gram357_rightRows.map Grid.ofRows
private theorem box30328_18_gram357_right_eq : splitChild? row30328Orientation.signs box30328_18_gram357_run0 0 0 5 7 (-102219438186402) true = box30328_18_gram357_right := by decide +kernel

private def box30328_18_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram357_left.bind (run row30328Orientation.signs 32 0x87528732327072608250763063b882b6b37686736073805263b882b6b37672b5867563a282a063708730b2a680736372a0728052605282a0a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675))).map Grid.toRows)
private def box30328_18_gram358_run0 : Option (Grid 12) := box30328_18_gram358_run0Rows.map Grid.ofRows
private theorem box30328_18_gram358_run0_eq : (box30328_18_gram357_left.bind (run row30328Orientation.signs 32 0x87528732327072608250763063b882b6b37686736073805263b882b6b37672b5867563a282a063708730b2a680736372a0728052605282a0a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675)) = box30328_18_gram358_run0 := by decide +kernel

private def box30328_18_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram358_run0.bind (run row30328Orientation.signs 10 0x87528732327072608250763063b882b6b3768673))).map Grid.toRows)
private def box30328_18_gram358_run32 : Option (Grid 12) := box30328_18_gram358_run32Rows.map Grid.ofRows
private theorem box30328_18_gram358_run32_eq : (box30328_18_gram358_run0.bind (run row30328Orientation.signs 10 0x87528732327072608250763063b882b6b3768673)) = box30328_18_gram358_run32 := by decide +kernel

private theorem box30328_18_gram358_run : box30328_18_gram357_left.bind (run row30328Orientation.signs 42 0x87528732327072608250763063b882b6b37686736073805263b882b6b37672b5867563a282a063708730b2a680736372a0728052605282a0a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675) = box30328_18_gram358_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x87528732327072608250763063b882b6b37686736073805263b882b6b37672b5867563a282a063708730b2a680736372a0728052605282a0a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675 box30328_18_gram358_run0_eq (box30328_18_gram358_run32_eq)

def box30328_18_gram358 : Tree 12 := .close 42 0x87528732327072608250763063b882b6b37686736073805263b882b6b37672b5867563a282a063708730b2a680736372a0728052605282a0a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675
private theorem box30328_18_gram358_checked : box30328_18_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram357_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram358_run (by decide +kernel)

private def box30328_18_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram357_right.bind (run row30328Orientation.signs 13 0x60b8b0a780b686758073b0526052657065b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_18_gram359_run0 : Option (Grid 12) := box30328_18_gram359_run0Rows.map Grid.ofRows
private theorem box30328_18_gram359_run0_eq : (box30328_18_gram357_right.bind (run row30328Orientation.signs 13 0x60b8b0a780b686758073b0526052657065b765a7b2a687b5ba75)) = box30328_18_gram359_run0 := by decide +kernel

private theorem box30328_18_gram359_run : box30328_18_gram357_right.bind (run row30328Orientation.signs 13 0x60b8b0a780b686758073b0526052657065b765a7b2a687b5ba75) = box30328_18_gram359_run0 :=
  box30328_18_gram359_run0_eq

def box30328_18_gram359 : Tree 12 := .close 13 0x60b8b0a780b686758073b0526052657065b765a7b2a687b5ba75
private theorem box30328_18_gram359_checked : box30328_18_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram357_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram359_run (by decide +kernel)

def box30328_18_gram357 : Tree 12 := .split 6 0x8230327072a0b0a7a0738073 5 7 (-102219438186402) box30328_18_gram358 box30328_18_gram359
private theorem box30328_18_gram357_checked : box30328_18_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram355_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram357_run box30328_18_gram357_left_eq box30328_18_gram357_right_eq box30328_18_gram358_checked box30328_18_gram359_checked

def box30328_18_gram355 : Tree 12 := .split 3 0xb05260522150 0 7 (92309950884086) box30328_18_gram356 box30328_18_gram357
private theorem box30328_18_gram355_checked : box30328_18_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram354_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram355_run box30328_18_gram355_left_eq box30328_18_gram355_right_eq box30328_18_gram356_checked box30328_18_gram357_checked

private def box30328_18_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram354_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram360_run0 : Option (Grid 12) := box30328_18_gram360_run0Rows.map Grid.ofRows
private theorem box30328_18_gram360_run0_eq : (box30328_18_gram354_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram360_run0 := by decide +kernel

private theorem box30328_18_gram360_run : box30328_18_gram354_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram360_run0 :=
  box30328_18_gram360_run0_eq

private def box30328_18_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram360_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram360_left : Option (Grid 12) := box30328_18_gram360_leftRows.map Grid.ofRows
private theorem box30328_18_gram360_left_eq : splitChild? row30328Orientation.signs box30328_18_gram360_run0 0 0 0 7 (92309950884086) false = box30328_18_gram360_left := by decide +kernel

private def box30328_18_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram360_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram360_right : Option (Grid 12) := box30328_18_gram360_rightRows.map Grid.ofRows
private theorem box30328_18_gram360_right_eq : splitChild? row30328Orientation.signs box30328_18_gram360_run0 0 0 0 7 (92309950884086) true = box30328_18_gram360_right := by decide +kernel

private theorem box30328_18_gram361_run : box30328_18_gram360_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram360_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram360_left

private def box30328_18_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram360_left 0 0 5 7 (-102219438186402) false).map Grid.toRows)
private def box30328_18_gram361_left : Option (Grid 12) := box30328_18_gram361_leftRows.map Grid.ofRows
private theorem box30328_18_gram361_left_eq : splitChild? row30328Orientation.signs box30328_18_gram360_left 0 0 5 7 (-102219438186402) false = box30328_18_gram361_left := by decide +kernel

private def box30328_18_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram360_left 0 0 5 7 (-102219438186402) true).map Grid.toRows)
private def box30328_18_gram361_right : Option (Grid 12) := box30328_18_gram361_rightRows.map Grid.ofRows
private theorem box30328_18_gram361_right_eq : splitChild? row30328Orientation.signs box30328_18_gram360_left 0 0 5 7 (-102219438186402) true = box30328_18_gram361_right := by decide +kernel

private def box30328_18_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram361_left.bind (run row30328Orientation.signs 13 0xb1a5a15260526520a2b560526520b2a66052a6b765b7b3a7ba75))).map Grid.toRows)
private def box30328_18_gram362_run0 : Option (Grid 12) := box30328_18_gram362_run0Rows.map Grid.ofRows
private theorem box30328_18_gram362_run0_eq : (box30328_18_gram361_left.bind (run row30328Orientation.signs 13 0xb1a5a15260526520a2b560526520b2a66052a6b765b7b3a7ba75)) = box30328_18_gram362_run0 := by decide +kernel

private theorem box30328_18_gram362_run : box30328_18_gram361_left.bind (run row30328Orientation.signs 13 0xb1a5a15260526520a2b560526520b2a66052a6b765b7b3a7ba75) = box30328_18_gram362_run0 :=
  box30328_18_gram362_run0_eq

private def box30328_18_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram362_run0 0 0 0 5 (195798766917345) false).map Grid.toRows)
private def box30328_18_gram362_left : Option (Grid 12) := box30328_18_gram362_leftRows.map Grid.ofRows
private theorem box30328_18_gram362_left_eq : splitChild? row30328Orientation.signs box30328_18_gram362_run0 0 0 0 5 (195798766917345) false = box30328_18_gram362_left := by decide +kernel

private def box30328_18_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram362_run0 0 0 0 5 (195798766917345) true).map Grid.toRows)
private def box30328_18_gram362_right : Option (Grid 12) := box30328_18_gram362_rightRows.map Grid.ofRows
private theorem box30328_18_gram362_right_eq : splitChild? row30328Orientation.signs box30328_18_gram362_run0 0 0 0 5 (195798766917345) true = box30328_18_gram362_right := by decide +kernel

private def box30328_18_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram362_left.bind (run row30328Orientation.signs 32 0x8763876282a072a07680a870a8608760873063b8807380a2a832a05182a06370b310a8b782b68675a175876580736572a37263723172a0726072b051a051327071207210a2b572b5b1a571a58765a152b052b25121506520))).map Grid.toRows)
private def box30328_18_gram363_run0 : Option (Grid 12) := box30328_18_gram363_run0Rows.map Grid.ofRows
private theorem box30328_18_gram363_run0_eq : (box30328_18_gram362_left.bind (run row30328Orientation.signs 32 0x8763876282a072a07680a870a8608760873063b8807380a2a832a05182a06370b310a8b782b68675a175876580736572a37263723172a0726072b051a051327071207210a2b572b5b1a571a58765a152b052b25121506520)) = box30328_18_gram363_run0 := by decide +kernel

private def box30328_18_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram363_run0.bind (run row30328Orientation.signs 12 0x8763876282a072a07680a870a8608760873063b8807380a2))).map Grid.toRows)
private def box30328_18_gram363_run32 : Option (Grid 12) := box30328_18_gram363_run32Rows.map Grid.ofRows
private theorem box30328_18_gram363_run32_eq : (box30328_18_gram363_run0.bind (run row30328Orientation.signs 12 0x8763876282a072a07680a870a8608760873063b8807380a2)) = box30328_18_gram363_run32 := by decide +kernel

private theorem box30328_18_gram363_run : box30328_18_gram362_left.bind (run row30328Orientation.signs 44 0x8763876282a072a07680a870a8608760873063b8807380a2a832a05182a06370b310a8b782b68675a175876580736572a37263723172a0726072b051a051327071207210a2b572b5b1a571a58765a152b052b25121506520) = box30328_18_gram363_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x8763876282a072a07680a870a8608760873063b8807380a2a832a05182a06370b310a8b782b68675a175876580736572a37263723172a0726072b051a051327071207210a2b572b5b1a571a58765a152b052b25121506520 box30328_18_gram363_run0_eq (box30328_18_gram363_run32_eq)

def box30328_18_gram363 : Tree 12 := .close 44 0x8763876282a072a07680a870a8608760873063b8807380a2a832a05182a06370b310a8b782b68675a175876580736572a37263723172a0726072b051a051327071207210a2b572b5b1a571a58765a152b052b25121506520
private theorem box30328_18_gram363_checked : box30328_18_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram362_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram363_run (by decide +kernel)

private def box30328_18_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram362_right.bind (run row30328Orientation.signs 32 0x75b676b576858675876587306520807360738052605282a0652063b8a8b782b6b376876586738073605263708730652063b8b37686758765807380526052a05182a063706520a8b782b686758765807363a26372a152a0526052a051327065207210a2b572b571a58765a1526052b25121506520))).map Grid.toRows)
private def box30328_18_gram364_run0 : Option (Grid 12) := box30328_18_gram364_run0Rows.map Grid.ofRows
private theorem box30328_18_gram364_run0_eq : (box30328_18_gram362_right.bind (run row30328Orientation.signs 32 0x75b676b576858675876587306520807360738052605282a0652063b8a8b782b6b376876586738073605263708730652063b8b37686758765807380526052a05182a063706520a8b782b686758765807363a26372a152a0526052a051327065207210a2b572b571a58765a1526052b25121506520)) = box30328_18_gram364_run0 := by decide +kernel

private def box30328_18_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram364_run0.bind (run row30328Orientation.signs 26 0x75b676b576858675876587306520807360738052605282a0652063b8a8b782b6b376876586738073605263708730652063b8b376))).map Grid.toRows)
private def box30328_18_gram364_run32 : Option (Grid 12) := box30328_18_gram364_run32Rows.map Grid.ofRows
private theorem box30328_18_gram364_run32_eq : (box30328_18_gram364_run0.bind (run row30328Orientation.signs 26 0x75b676b576858675876587306520807360738052605282a0652063b8a8b782b6b376876586738073605263708730652063b8b376)) = box30328_18_gram364_run32 := by decide +kernel

private theorem box30328_18_gram364_run : box30328_18_gram362_right.bind (run row30328Orientation.signs 58 0x75b676b576858675876587306520807360738052605282a0652063b8a8b782b6b376876586738073605263708730652063b8b37686758765807380526052a05182a063706520a8b782b686758765807363a26372a152a0526052a051327065207210a2b572b571a58765a1526052b25121506520) = box30328_18_gram364_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x75b676b576858675876587306520807360738052605282a0652063b8a8b782b6b376876586738073605263708730652063b8b37686758765807380526052a05182a063706520a8b782b686758765807363a26372a152a0526052a051327065207210a2b572b571a58765a1526052b25121506520 box30328_18_gram364_run0_eq (box30328_18_gram364_run32_eq)

def box30328_18_gram364 : Tree 12 := .close 58 0x75b676b576858675876587306520807360738052605282a0652063b8a8b782b6b376876586738073605263708730652063b8b37686758765807380526052a05182a063706520a8b782b686758765807363a26372a152a0526052a051327065207210a2b572b571a58765a1526052b25121506520
private theorem box30328_18_gram364_checked : box30328_18_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram362_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram364_run (by decide +kernel)

def box30328_18_gram362 : Tree 12 := .split 13 0xb1a5a15260526520a2b560526520b2a66052a6b765b7b3a7ba75 0 5 (195798766917345) box30328_18_gram363 box30328_18_gram364
private theorem box30328_18_gram362_checked : box30328_18_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram361_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram362_run box30328_18_gram362_left_eq box30328_18_gram362_right_eq box30328_18_gram363_checked box30328_18_gram364_checked

private def box30328_18_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram361_right.bind (run row30328Orientation.signs 29 0x652060b880b6b0868073b0526052867087608730652080738052605282a06570a8b782b6b2a6a0768675876580736052a6b765b765a787b5ba75))).map Grid.toRows)
private def box30328_18_gram365_run0 : Option (Grid 12) := box30328_18_gram365_run0Rows.map Grid.ofRows
private theorem box30328_18_gram365_run0_eq : (box30328_18_gram361_right.bind (run row30328Orientation.signs 29 0x652060b880b6b0868073b0526052867087608730652080738052605282a06570a8b782b6b2a6a0768675876580736052a6b765b765a787b5ba75)) = box30328_18_gram365_run0 := by decide +kernel

private theorem box30328_18_gram365_run : box30328_18_gram361_right.bind (run row30328Orientation.signs 29 0x652060b880b6b0868073b0526052867087608730652080738052605282a06570a8b782b6b2a6a0768675876580736052a6b765b765a787b5ba75) = box30328_18_gram365_run0 :=
  box30328_18_gram365_run0_eq

def box30328_18_gram365 : Tree 12 := .close 29 0x652060b880b6b0868073b0526052867087608730652080738052605282a06570a8b782b6b2a6a0768675876580736052a6b765b765a787b5ba75
private theorem box30328_18_gram365_checked : box30328_18_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram361_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram365_run (by decide +kernel)

def box30328_18_gram361 : Tree 12 := .split 0 0x0 5 7 (-102219438186402) box30328_18_gram362 box30328_18_gram365
private theorem box30328_18_gram361_checked : box30328_18_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram360_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram361_run box30328_18_gram361_left_eq box30328_18_gram361_right_eq box30328_18_gram362_checked box30328_18_gram365_checked

private def box30328_18_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram360_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_18_gram366_run0 : Option (Grid 12) := box30328_18_gram366_run0Rows.map Grid.ofRows
private theorem box30328_18_gram366_run0_eq : (box30328_18_gram360_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_18_gram366_run0 := by decide +kernel

private theorem box30328_18_gram366_run : box30328_18_gram360_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_18_gram366_run0 :=
  box30328_18_gram366_run0_eq

private def box30328_18_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram366_run0 0 0 5 7 (-102219438186402) false).map Grid.toRows)
private def box30328_18_gram366_left : Option (Grid 12) := box30328_18_gram366_leftRows.map Grid.ofRows
private theorem box30328_18_gram366_left_eq : splitChild? row30328Orientation.signs box30328_18_gram366_run0 0 0 5 7 (-102219438186402) false = box30328_18_gram366_left := by decide +kernel

private def box30328_18_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram366_run0 0 0 5 7 (-102219438186402) true).map Grid.toRows)
private def box30328_18_gram366_right : Option (Grid 12) := box30328_18_gram366_rightRows.map Grid.ofRows
private theorem box30328_18_gram366_right_eq : splitChild? row30328Orientation.signs box30328_18_gram366_run0 0 0 5 7 (-102219438186402) true = box30328_18_gram366_right := by decide +kernel

private def box30328_18_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram366_left.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6b376a2b586758765b26560736370652063b8b37686736073637063b8b376867563a260526370652063726052327065b7b3a7a2b572b5ba75))).map Grid.toRows)
private def box30328_18_gram367_run0 : Option (Grid 12) := box30328_18_gram367_run0Rows.map Grid.ofRows
private theorem box30328_18_gram367_run0_eq : (box30328_18_gram366_left.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6b376a2b586758765b26560736370652063b8b37686736073637063b8b376867563a260526370652063726052327065b7b3a7a2b572b5ba75)) = box30328_18_gram367_run0 := by decide +kernel

private def box30328_18_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram367_run0.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
private def box30328_18_gram367_run32 : Option (Grid 12) := box30328_18_gram367_run32Rows.map Grid.ofRows
private theorem box30328_18_gram367_run32_eq : (box30328_18_gram367_run0.bind (run row30328Orientation.signs 1 0x6320)) = box30328_18_gram367_run32 := by decide +kernel

private theorem box30328_18_gram367_run : box30328_18_gram366_left.bind (run row30328Orientation.signs 33 0x632032a8a8b7a3b782b6b376a2b586758765b26560736370652063b8b37686736073637063b8b376867563a260526370652063726052327065b7b3a7a2b572b5ba75) = box30328_18_gram367_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x632032a8a8b7a3b782b6b376a2b586758765b26560736370652063b8b37686736073637063b8b376867563a260526370652063726052327065b7b3a7a2b572b5ba75 box30328_18_gram367_run0_eq (box30328_18_gram367_run32_eq)

def box30328_18_gram367 : Tree 12 := .close 33 0x632032a8a8b7a3b782b6b376a2b586758765b26560736370652063b8b37686736073637063b8b376867563a260526370652063726052327065b7b3a7a2b572b5ba75
private theorem box30328_18_gram367_checked : box30328_18_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram366_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram367_run (by decide +kernel)

private def box30328_18_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram366_right.bind (run row30328Orientation.signs 18 0x8073805282a0a8608760a8b782b6b2a6a076a6b5867587658073605265b765a787b5ba75))).map Grid.toRows)
private def box30328_18_gram368_run0 : Option (Grid 12) := box30328_18_gram368_run0Rows.map Grid.ofRows
private theorem box30328_18_gram368_run0_eq : (box30328_18_gram366_right.bind (run row30328Orientation.signs 18 0x8073805282a0a8608760a8b782b6b2a6a076a6b5867587658073605265b765a787b5ba75)) = box30328_18_gram368_run0 := by decide +kernel

private theorem box30328_18_gram368_run : box30328_18_gram366_right.bind (run row30328Orientation.signs 18 0x8073805282a0a8608760a8b782b6b2a6a076a6b5867587658073605265b765a787b5ba75) = box30328_18_gram368_run0 :=
  box30328_18_gram368_run0_eq

def box30328_18_gram368 : Tree 12 := .close 18 0x8073805282a0a8608760a8b782b6b2a6a076a6b5867587658073605265b765a787b5ba75
private theorem box30328_18_gram368_checked : box30328_18_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram366_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram368_run (by decide +kernel)

def box30328_18_gram366 : Tree 12 := .split 2 0x72a0a073 5 7 (-102219438186402) box30328_18_gram367 box30328_18_gram368
private theorem box30328_18_gram366_checked : box30328_18_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram360_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram366_run box30328_18_gram366_left_eq box30328_18_gram366_right_eq box30328_18_gram367_checked box30328_18_gram368_checked

def box30328_18_gram360 : Tree 12 := .split 1 0x2150 0 7 (92309950884086) box30328_18_gram361 box30328_18_gram366
private theorem box30328_18_gram360_checked : box30328_18_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram354_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram360_run box30328_18_gram360_left_eq box30328_18_gram360_right_eq box30328_18_gram361_checked box30328_18_gram366_checked

def box30328_18_gram354 : Tree 12 := .split 6 0x72b5b2a6a6b765b787b5ba75 0 5 (184300009580316) box30328_18_gram355 box30328_18_gram360
private theorem box30328_18_gram354_checked : box30328_18_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram353_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram354_run box30328_18_gram354_left_eq box30328_18_gram354_right_eq box30328_18_gram355_checked box30328_18_gram360_checked

private def box30328_18_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram353_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_18_gram369_run0 : Option (Grid 12) := box30328_18_gram369_run0Rows.map Grid.ofRows
private theorem box30328_18_gram369_run0_eq : (box30328_18_gram353_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_18_gram369_run0 := by decide +kernel

private theorem box30328_18_gram369_run : box30328_18_gram353_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_18_gram369_run0 :=
  box30328_18_gram369_run0_eq

def box30328_18_gram369 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_18_gram369_checked : box30328_18_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram353_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram369_run (by decide +kernel)

def box30328_18_gram353 : Tree 12 := .split 1 0xa073 5 7 (-82637645565363) box30328_18_gram354 box30328_18_gram369
private theorem box30328_18_gram353_checked : box30328_18_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram343_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram353_run box30328_18_gram353_left_eq box30328_18_gram353_right_eq box30328_18_gram354_checked box30328_18_gram369_checked

def box30328_18_gram343 : Tree 12 := .split 2 0xa0526052 0 7 (69312436210029) box30328_18_gram344 box30328_18_gram353
private theorem box30328_18_gram343_checked : box30328_18_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram335_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram343_run box30328_18_gram343_left_eq box30328_18_gram343_right_eq box30328_18_gram344_checked box30328_18_gram353_checked

def box30328_18_gram335 : Tree 12 := .split 3 0x75a665b765a7 0 5 (161302494906259) box30328_18_gram336 box30328_18_gram343
theorem box30328_18_gram335_checked : box30328_18_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram111_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram335_run box30328_18_gram335_left_eq box30328_18_gram335_right_eq box30328_18_gram336_checked box30328_18_gram343_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
