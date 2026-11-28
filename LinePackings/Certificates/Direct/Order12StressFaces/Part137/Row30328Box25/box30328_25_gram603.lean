module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_25_gram603_run : box30328_25_gram549_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram549_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram549_right

private def box30328_25_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram549_right 0 0 0 7 (163226658534249) false).map Grid.toRows)
private def box30328_25_gram603_left : Option (Grid 12) := box30328_25_gram603_leftRows.map Grid.ofRows
private theorem box30328_25_gram603_left_eq : splitChild? row30328Orientation.signs box30328_25_gram549_right 0 0 0 7 (163226658534249) false = box30328_25_gram603_left := by decide +kernel

private def box30328_25_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram549_right 0 0 0 7 (163226658534249) true).map Grid.toRows)
private def box30328_25_gram603_right : Option (Grid 12) := box30328_25_gram603_rightRows.map Grid.ofRows
private theorem box30328_25_gram603_right_eq : splitChild? row30328Orientation.signs box30328_25_gram549_right 0 0 0 7 (163226658534249) true = box30328_25_gram603_right := by decide +kernel

private def box30328_25_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram603_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_25_gram604_run0 : Option (Grid 12) := box30328_25_gram604_run0Rows.map Grid.ofRows
private theorem box30328_25_gram604_run0_eq : (box30328_25_gram603_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_25_gram604_run0 := by decide +kernel

private theorem box30328_25_gram604_run : box30328_25_gram603_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_25_gram604_run0 :=
  box30328_25_gram604_run0_eq

private def box30328_25_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram604_run0 0 0 5 7 (-167574922948755) false).map Grid.toRows)
private def box30328_25_gram604_left : Option (Grid 12) := box30328_25_gram604_leftRows.map Grid.ofRows
private theorem box30328_25_gram604_left_eq : splitChild? row30328Orientation.signs box30328_25_gram604_run0 0 0 5 7 (-167574922948755) false = box30328_25_gram604_left := by decide +kernel

private def box30328_25_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram604_run0 0 0 5 7 (-167574922948755) true).map Grid.toRows)
private def box30328_25_gram604_right : Option (Grid 12) := box30328_25_gram604_rightRows.map Grid.ofRows
private theorem box30328_25_gram604_right_eq : splitChild? row30328Orientation.signs box30328_25_gram604_run0 0 0 5 7 (-167574922948755) true = box30328_25_gram604_right := by decide +kernel

private def box30328_25_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram604_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram605_run0 : Option (Grid 12) := box30328_25_gram605_run0Rows.map Grid.ofRows
private theorem box30328_25_gram605_run0_eq : (box30328_25_gram604_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram605_run0 := by decide +kernel

private theorem box30328_25_gram605_run : box30328_25_gram604_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram605_run0 :=
  box30328_25_gram605_run0_eq

def box30328_25_gram605 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram605_checked : box30328_25_gram605.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram604_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram605_run (by decide +kernel)

private def box30328_25_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram604_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_25_gram606_run0 : Option (Grid 12) := box30328_25_gram606_run0Rows.map Grid.ofRows
private theorem box30328_25_gram606_run0_eq : (box30328_25_gram604_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_25_gram606_run0 := by decide +kernel

private theorem box30328_25_gram606_run : box30328_25_gram604_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_25_gram606_run0 :=
  box30328_25_gram606_run0_eq

private def box30328_25_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram606_run0 0 0 0 5 (185908604231444) false).map Grid.toRows)
private def box30328_25_gram606_left : Option (Grid 12) := box30328_25_gram606_leftRows.map Grid.ofRows
private theorem box30328_25_gram606_left_eq : splitChild? row30328Orientation.signs box30328_25_gram606_run0 0 0 0 5 (185908604231444) false = box30328_25_gram606_left := by decide +kernel

private def box30328_25_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram606_run0 0 0 0 5 (185908604231444) true).map Grid.toRows)
private def box30328_25_gram606_right : Option (Grid 12) := box30328_25_gram606_rightRows.map Grid.ofRows
private theorem box30328_25_gram606_right_eq : splitChild? row30328Orientation.signs box30328_25_gram606_run0 0 0 0 5 (185908604231444) true = box30328_25_gram606_right := by decide +kernel

private theorem box30328_25_gram607_run : box30328_25_gram606_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram606_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram606_left

private def box30328_25_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram606_left 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram607_left : Option (Grid 12) := box30328_25_gram607_leftRows.map Grid.ofRows
private theorem box30328_25_gram607_left_eq : splitChild? row30328Orientation.signs box30328_25_gram606_left 0 0 0 7 (140544712837054) false = box30328_25_gram607_left := by decide +kernel

private def box30328_25_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram606_left 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram607_right : Option (Grid 12) := box30328_25_gram607_rightRows.map Grid.ofRows
private theorem box30328_25_gram607_right_eq : splitChild? row30328Orientation.signs box30328_25_gram606_left 0 0 0 7 (140544712837054) true = box30328_25_gram607_right := by decide +kernel

private def box30328_25_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram607_left.bind (run row30328Orientation.signs 4 0x657272a0a0b5b0a7))).map Grid.toRows)
private def box30328_25_gram608_run0 : Option (Grid 12) := box30328_25_gram608_run0Rows.map Grid.ofRows
private theorem box30328_25_gram608_run0_eq : (box30328_25_gram607_left.bind (run row30328Orientation.signs 4 0x657272a0a0b5b0a7)) = box30328_25_gram608_run0 := by decide +kernel

private theorem box30328_25_gram608_run : box30328_25_gram607_left.bind (run row30328Orientation.signs 4 0x657272a0a0b5b0a7) = box30328_25_gram608_run0 :=
  box30328_25_gram608_run0_eq

private def box30328_25_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram608_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram608_left : Option (Grid 12) := box30328_25_gram608_leftRows.map Grid.ofRows
private theorem box30328_25_gram608_left_eq : splitChild? row30328Orientation.signs box30328_25_gram608_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram608_left := by decide +kernel

private def box30328_25_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram608_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram608_right : Option (Grid 12) := box30328_25_gram608_rightRows.map Grid.ofRows
private theorem box30328_25_gram608_right_eq : splitChild? row30328Orientation.signs box30328_25_gram608_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram608_right := by decide +kernel

private def box30328_25_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram608_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram609_run0 : Option (Grid 12) := box30328_25_gram609_run0Rows.map Grid.ofRows
private theorem box30328_25_gram609_run0_eq : (box30328_25_gram608_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram609_run0 := by decide +kernel

private theorem box30328_25_gram609_run : box30328_25_gram608_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram609_run0 :=
  box30328_25_gram609_run0_eq

def box30328_25_gram609 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram609_checked : box30328_25_gram609.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram608_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram609_run (by decide +kernel)

private def box30328_25_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram608_right.bind (run row30328Orientation.signs 32 0x8520827682738073726363728052873287b086a032a08250873063b882b6a3728052a83286a0b3a082a072a032a0a8b782b6a2b5a0b5b0a58073a672a372b0526052a8b087b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a0a37065a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_25_gram610_run0 : Option (Grid 12) := box30328_25_gram610_run0Rows.map Grid.ofRows
private theorem box30328_25_gram610_run0_eq : (box30328_25_gram608_right.bind (run row30328Orientation.signs 32 0x8520827682738073726363728052873287b086a032a08250873063b882b6a3728052a83286a0b3a082a072a032a0a8b782b6a2b5a0b5b0a58073a672a372b0526052a8b087b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a0a37065a7b0a7a0b5b0a5ba75b075)) = box30328_25_gram610_run0 := by decide +kernel

private def box30328_25_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram610_run0.bind (run row30328Orientation.signs 30 0x8520827682738073726363728052873287b086a032a08250873063b882b6a3728052a83286a0b3a082a072a032a0a8b782b6a2b5a0b5b0a58073a672))).map Grid.toRows)
private def box30328_25_gram610_run32 : Option (Grid 12) := box30328_25_gram610_run32Rows.map Grid.ofRows
private theorem box30328_25_gram610_run32_eq : (box30328_25_gram610_run0.bind (run row30328Orientation.signs 30 0x8520827682738073726363728052873287b086a032a08250873063b882b6a3728052a83286a0b3a082a072a032a0a8b782b6a2b5a0b5b0a58073a672)) = box30328_25_gram610_run32 := by decide +kernel

private theorem box30328_25_gram610_run : box30328_25_gram608_right.bind (run row30328Orientation.signs 62 0x8520827682738073726363728052873287b086a032a08250873063b882b6a3728052a83286a0b3a082a072a032a0a8b782b6a2b5a0b5b0a58073a672a372b0526052a8b087b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a0a37065a7b0a7a0b5b0a5ba75b075) = box30328_25_gram610_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x8520827682738073726363728052873287b086a032a08250873063b882b6a3728052a83286a0b3a082a072a032a0a8b782b6a2b5a0b5b0a58073a672a372b0526052a8b087b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a0a37065a7b0a7a0b5b0a5ba75b075 box30328_25_gram610_run0_eq (box30328_25_gram610_run32_eq)

def box30328_25_gram610 : Tree 12 := .close 62 0x8520827682738073726363728052873287b086a032a08250873063b882b6a3728052a83286a0b3a082a072a032a0a8b782b6a2b5a0b5b0a58073a672a372b0526052a8b087b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a0a37065a7b0a7a0b5b0a5ba75b075
private theorem box30328_25_gram610_checked : box30328_25_gram610.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram608_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram610_run (by decide +kernel)

def box30328_25_gram608 : Tree 12 := .split 4 0x657272a0a0b5b0a7 5 7 (-147067109458813) box30328_25_gram609 box30328_25_gram610
private theorem box30328_25_gram608_checked : box30328_25_gram608.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram607_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram608_run box30328_25_gram608_left_eq box30328_25_gram608_right_eq box30328_25_gram609_checked box30328_25_gram610_checked

private def box30328_25_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram607_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram611_run0 : Option (Grid 12) := box30328_25_gram611_run0Rows.map Grid.ofRows
private theorem box30328_25_gram611_run0_eq : (box30328_25_gram607_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram611_run0 := by decide +kernel

private theorem box30328_25_gram611_run : box30328_25_gram607_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram611_run0 :=
  box30328_25_gram611_run0_eq

def box30328_25_gram611 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram611_checked : box30328_25_gram611.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram607_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram611_run (by decide +kernel)

def box30328_25_gram607 : Tree 12 := .split 0 0x0 0 7 (140544712837054) box30328_25_gram608 box30328_25_gram611
private theorem box30328_25_gram607_checked : box30328_25_gram607.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram606_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram607_run box30328_25_gram607_left_eq box30328_25_gram607_right_eq box30328_25_gram608_checked box30328_25_gram611_checked

private def box30328_25_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram606_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram612_run0 : Option (Grid 12) := box30328_25_gram612_run0Rows.map Grid.ofRows
private theorem box30328_25_gram612_run0_eq : (box30328_25_gram606_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram612_run0 := by decide +kernel

private theorem box30328_25_gram612_run : box30328_25_gram606_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram612_run0 :=
  box30328_25_gram612_run0_eq

def box30328_25_gram612 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram612_checked : box30328_25_gram612.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram606_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram612_run (by decide +kernel)

def box30328_25_gram606 : Tree 12 := .split 1 0xba75 0 5 (185908604231444) box30328_25_gram607 box30328_25_gram612
private theorem box30328_25_gram606_checked : box30328_25_gram606.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram604_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram606_run box30328_25_gram606_left_eq box30328_25_gram606_right_eq box30328_25_gram607_checked box30328_25_gram612_checked

def box30328_25_gram604 : Tree 12 := .split 1 0x8073 5 7 (-167574922948755) box30328_25_gram605 box30328_25_gram606
private theorem box30328_25_gram604_checked : box30328_25_gram604.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram603_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram604_run box30328_25_gram604_left_eq box30328_25_gram604_right_eq box30328_25_gram605_checked box30328_25_gram606_checked

private def box30328_25_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram603_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram613_run0 : Option (Grid 12) := box30328_25_gram613_run0Rows.map Grid.ofRows
private theorem box30328_25_gram613_run0_eq : (box30328_25_gram603_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram613_run0 := by decide +kernel

private theorem box30328_25_gram613_run : box30328_25_gram603_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram613_run0 :=
  box30328_25_gram613_run0_eq

def box30328_25_gram613 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram613_checked : box30328_25_gram613.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram603_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram613_run (by decide +kernel)

def box30328_25_gram603 : Tree 12 := .split 0 0x0 0 7 (163226658534249) box30328_25_gram604 box30328_25_gram613
theorem box30328_25_gram603_checked : box30328_25_gram603.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram549_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram603_run box30328_25_gram603_left_eq box30328_25_gram603_right_eq box30328_25_gram604_checked box30328_25_gram613_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
