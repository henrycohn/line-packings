module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram597_run : box17503_12_gram477_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram477_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram477_right

private def box17503_12_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram477_right 0 0 1 10 (50680265935300) false).map Grid.toRows)
private def box17503_12_gram597_left : Option (Grid 11) := box17503_12_gram597_leftRows.map Grid.ofRows
private theorem box17503_12_gram597_left_eq : splitChild? row17503Orientation.signs box17503_12_gram477_right 0 0 1 10 (50680265935300) false = box17503_12_gram597_left := by decide +kernel

private def box17503_12_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram477_right 0 0 1 10 (50680265935300) true).map Grid.toRows)
private def box17503_12_gram597_right : Option (Grid 11) := box17503_12_gram597_rightRows.map Grid.ofRows
private theorem box17503_12_gram597_right_eq : splitChild? row17503Orientation.signs box17503_12_gram477_right 0 0 1 10 (50680265935300) true = box17503_12_gram597_right := by decide +kernel

private def box17503_12_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram597_left.bind (run row17503Orientation.signs 8 0xa87387a1a381a831a38787a3a183a38787a1))).map Grid.toRows)
private def box17503_12_gram598_run0 : Option (Grid 11) := box17503_12_gram598_run0Rows.map Grid.ofRows
private theorem box17503_12_gram598_run0_eq : (box17503_12_gram597_left.bind (run row17503Orientation.signs 8 0xa87387a1a381a831a38787a3a183a38787a1)) = box17503_12_gram598_run0 := by decide +kernel

private def box17503_12_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram598_run0.bind (run row17503Orientation.signs 1 0xa873))).map Grid.toRows)
private def box17503_12_gram598_run8 : Option (Grid 11) := box17503_12_gram598_run8Rows.map Grid.ofRows
private theorem box17503_12_gram598_run8_eq : (box17503_12_gram598_run0.bind (run row17503Orientation.signs 1 0xa873)) = box17503_12_gram598_run8 := by decide +kernel

private theorem box17503_12_gram598_run : box17503_12_gram597_left.bind (run row17503Orientation.signs 9 0xa87387a1a381a831a38787a3a183a38787a1) = box17503_12_gram598_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa87387a1a381a831a38787a3a183a38787a1 box17503_12_gram598_run0_eq (box17503_12_gram598_run8_eq)

def box17503_12_gram598 : Tree 11 := .close 9 0xa87387a1a381a831a38787a3a183a38787a1
private theorem box17503_12_gram598_checked : box17503_12_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram597_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram598_run (by decide +kernel)

private theorem box17503_12_gram599_run : box17503_12_gram597_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram597_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram597_right

private def box17503_12_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram597_right 0 0 1 8 (151543329000110) false).map Grid.toRows)
private def box17503_12_gram599_left : Option (Grid 11) := box17503_12_gram599_leftRows.map Grid.ofRows
private theorem box17503_12_gram599_left_eq : splitChild? row17503Orientation.signs box17503_12_gram597_right 0 0 1 8 (151543329000110) false = box17503_12_gram599_left := by decide +kernel

private def box17503_12_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram597_right 0 0 1 8 (151543329000110) true).map Grid.toRows)
private def box17503_12_gram599_right : Option (Grid 11) := box17503_12_gram599_rightRows.map Grid.ofRows
private theorem box17503_12_gram599_right_eq : splitChild? row17503Orientation.signs box17503_12_gram597_right 0 0 1 8 (151543329000110) true = box17503_12_gram599_right := by decide +kernel

private theorem box17503_12_gram600_run : box17503_12_gram599_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram599_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram599_left

private def box17503_12_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram599_left 0 0 8 10 (-25825980293136) false).map Grid.toRows)
private def box17503_12_gram600_left : Option (Grid 11) := box17503_12_gram600_leftRows.map Grid.ofRows
private theorem box17503_12_gram600_left_eq : splitChild? row17503Orientation.signs box17503_12_gram599_left 0 0 8 10 (-25825980293136) false = box17503_12_gram600_left := by decide +kernel

private def box17503_12_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram599_left 0 0 8 10 (-25825980293136) true).map Grid.toRows)
private def box17503_12_gram600_right : Option (Grid 11) := box17503_12_gram600_rightRows.map Grid.ofRows
private theorem box17503_12_gram600_right_eq : splitChild? row17503Orientation.signs box17503_12_gram599_left 0 0 8 10 (-25825980293136) true = box17503_12_gram600_right := by decide +kernel

private theorem box17503_12_gram601_run : box17503_12_gram600_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram600_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram600_left

private def box17503_12_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram600_left 0 0 1 10 (75534551577465) false).map Grid.toRows)
private def box17503_12_gram601_left : Option (Grid 11) := box17503_12_gram601_leftRows.map Grid.ofRows
private theorem box17503_12_gram601_left_eq : splitChild? row17503Orientation.signs box17503_12_gram600_left 0 0 1 10 (75534551577465) false = box17503_12_gram601_left := by decide +kernel

private def box17503_12_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram600_left 0 0 1 10 (75534551577465) true).map Grid.toRows)
private def box17503_12_gram601_right : Option (Grid 11) := box17503_12_gram601_rightRows.map Grid.ofRows
private theorem box17503_12_gram601_right_eq : splitChild? row17503Orientation.signs box17503_12_gram600_left 0 0 1 10 (75534551577465) true = box17503_12_gram601_right := by decide +kernel

private def box17503_12_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram601_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_12_gram602_run0 : Option (Grid 11) := box17503_12_gram602_run0Rows.map Grid.ofRows
private theorem box17503_12_gram602_run0_eq : (box17503_12_gram601_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_12_gram602_run0 := by decide +kernel

private theorem box17503_12_gram602_run : box17503_12_gram601_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_12_gram602_run0 :=
  box17503_12_gram602_run0_eq

def box17503_12_gram602 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_12_gram602_checked : box17503_12_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram601_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram602_run (by decide +kernel)

private def box17503_12_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram601_right.bind (run row17503Orientation.signs 3 0x87a3a381a371))).map Grid.toRows)
private def box17503_12_gram603_run0 : Option (Grid 11) := box17503_12_gram603_run0Rows.map Grid.ofRows
private theorem box17503_12_gram603_run0_eq : (box17503_12_gram601_right.bind (run row17503Orientation.signs 3 0x87a3a381a371)) = box17503_12_gram603_run0 := by decide +kernel

private theorem box17503_12_gram603_run : box17503_12_gram601_right.bind (run row17503Orientation.signs 3 0x87a3a381a371) = box17503_12_gram603_run0 :=
  box17503_12_gram603_run0_eq

private def box17503_12_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram603_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram603_left : Option (Grid 11) := box17503_12_gram603_leftRows.map Grid.ofRows
private theorem box17503_12_gram603_left_eq : splitChild? row17503Orientation.signs box17503_12_gram603_run0 0 0 1 8 (127412003606019) false = box17503_12_gram603_left := by decide +kernel

private def box17503_12_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram603_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram603_right : Option (Grid 11) := box17503_12_gram603_rightRows.map Grid.ofRows
private theorem box17503_12_gram603_right_eq : splitChild? row17503Orientation.signs box17503_12_gram603_run0 0 0 1 8 (127412003606019) true = box17503_12_gram603_right := by decide +kernel

private def box17503_12_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram603_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_12_gram604_run0 : Option (Grid 11) := box17503_12_gram604_run0Rows.map Grid.ofRows
private theorem box17503_12_gram604_run0_eq : (box17503_12_gram603_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_12_gram604_run0 := by decide +kernel

private theorem box17503_12_gram604_run : box17503_12_gram603_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_12_gram604_run0 :=
  box17503_12_gram604_run0_eq

def box17503_12_gram604 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_12_gram604_checked : box17503_12_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram603_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram604_run (by decide +kernel)

private def box17503_12_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram603_right.bind (run row17503Orientation.signs 5 0x807387a187a3a3818031))).map Grid.toRows)
private def box17503_12_gram605_run0 : Option (Grid 11) := box17503_12_gram605_run0Rows.map Grid.ofRows
private theorem box17503_12_gram605_run0_eq : (box17503_12_gram603_right.bind (run row17503Orientation.signs 5 0x807387a187a3a3818031)) = box17503_12_gram605_run0 := by decide +kernel

private theorem box17503_12_gram605_run : box17503_12_gram603_right.bind (run row17503Orientation.signs 5 0x807387a187a3a3818031) = box17503_12_gram605_run0 :=
  box17503_12_gram605_run0_eq

def box17503_12_gram605 : Tree 11 := .close 5 0x807387a187a3a3818031
private theorem box17503_12_gram605_checked : box17503_12_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram603_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram605_run (by decide +kernel)

def box17503_12_gram603 : Tree 11 := .split 3 0x87a3a381a371 1 8 (127412003606019) box17503_12_gram604 box17503_12_gram605
private theorem box17503_12_gram603_checked : box17503_12_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram601_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram603_run box17503_12_gram603_left_eq box17503_12_gram603_right_eq box17503_12_gram604_checked box17503_12_gram605_checked

def box17503_12_gram601 : Tree 11 := .split 0 0x0 1 10 (75534551577465) box17503_12_gram602 box17503_12_gram603
private theorem box17503_12_gram601_checked : box17503_12_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram600_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram601_run box17503_12_gram601_left_eq box17503_12_gram601_right_eq box17503_12_gram602_checked box17503_12_gram603_checked

private def box17503_12_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram600_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_12_gram606_run0 : Option (Grid 11) := box17503_12_gram606_run0Rows.map Grid.ofRows
private theorem box17503_12_gram606_run0_eq : (box17503_12_gram600_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_12_gram606_run0 := by decide +kernel

private theorem box17503_12_gram606_run : box17503_12_gram600_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_12_gram606_run0 :=
  box17503_12_gram606_run0_eq

def box17503_12_gram606 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_12_gram606_checked : box17503_12_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram600_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram606_run (by decide +kernel)

def box17503_12_gram600 : Tree 11 := .split 0 0x0 8 10 (-25825980293136) box17503_12_gram601 box17503_12_gram606
private theorem box17503_12_gram600_checked : box17503_12_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram599_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram600_run box17503_12_gram600_left_eq box17503_12_gram600_right_eq box17503_12_gram601_checked box17503_12_gram606_checked

private theorem box17503_12_gram607_run : box17503_12_gram599_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram599_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram599_right

private def box17503_12_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram599_right 0 0 8 10 (-25825980293136) false).map Grid.toRows)
private def box17503_12_gram607_left : Option (Grid 11) := box17503_12_gram607_leftRows.map Grid.ofRows
private theorem box17503_12_gram607_left_eq : splitChild? row17503Orientation.signs box17503_12_gram599_right 0 0 8 10 (-25825980293136) false = box17503_12_gram607_left := by decide +kernel

private def box17503_12_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram599_right 0 0 8 10 (-25825980293136) true).map Grid.toRows)
private def box17503_12_gram607_right : Option (Grid 11) := box17503_12_gram607_rightRows.map Grid.ofRows
private theorem box17503_12_gram607_right_eq : splitChild? row17503Orientation.signs box17503_12_gram599_right 0 0 8 10 (-25825980293136) true = box17503_12_gram607_right := by decide +kernel

private theorem box17503_12_gram608_run : box17503_12_gram607_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram607_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram607_left

private def box17503_12_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram607_left 0 0 1 10 (75534551577465) false).map Grid.toRows)
private def box17503_12_gram608_left : Option (Grid 11) := box17503_12_gram608_leftRows.map Grid.ofRows
private theorem box17503_12_gram608_left_eq : splitChild? row17503Orientation.signs box17503_12_gram607_left 0 0 1 10 (75534551577465) false = box17503_12_gram608_left := by decide +kernel

private def box17503_12_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram607_left 0 0 1 10 (75534551577465) true).map Grid.toRows)
private def box17503_12_gram608_right : Option (Grid 11) := box17503_12_gram608_rightRows.map Grid.ofRows
private theorem box17503_12_gram608_right_eq : splitChild? row17503Orientation.signs box17503_12_gram607_left 0 0 1 10 (75534551577465) true = box17503_12_gram608_right := by decide +kernel

private theorem box17503_12_gram609_run : box17503_12_gram608_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram608_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram608_left

private def box17503_12_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram608_left 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram609_left : Option (Grid 11) := box17503_12_gram609_leftRows.map Grid.ofRows
private theorem box17503_12_gram609_left_eq : splitChild? row17503Orientation.signs box17503_12_gram608_left 0 0 1 8 (175674654394200) false = box17503_12_gram609_left := by decide +kernel

private def box17503_12_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram608_left 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram609_right : Option (Grid 11) := box17503_12_gram609_rightRows.map Grid.ofRows
private theorem box17503_12_gram609_right_eq : splitChild? row17503Orientation.signs box17503_12_gram608_left 0 0 1 8 (175674654394200) true = box17503_12_gram609_right := by decide +kernel

private def box17503_12_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram609_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_12_gram610_run0 : Option (Grid 11) := box17503_12_gram610_run0Rows.map Grid.ofRows
private theorem box17503_12_gram610_run0_eq : (box17503_12_gram609_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_12_gram610_run0 := by decide +kernel

private theorem box17503_12_gram610_run : box17503_12_gram609_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_12_gram610_run0 :=
  box17503_12_gram610_run0_eq

def box17503_12_gram610 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_12_gram610_checked : box17503_12_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram609_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram610_run (by decide +kernel)

private def box17503_12_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram609_right.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a021a0a25050a881a75187a08791a49184a974a08384a174a197817481a871a3718031703175a871a881a7a1879183708387a171a887a3a3818431))).map Grid.toRows)
private def box17503_12_gram611_run0 : Option (Grid 11) := box17503_12_gram611_run0Rows.map Grid.ofRows
private theorem box17503_12_gram611_run0_eq : (box17503_12_gram609_right.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a021a0a25050a881a75187a08791a49184a974a08384a174a197817481a871a3718031703175a871a881a7a1879183708387a171a887a3a3818431)) = box17503_12_gram611_run0 := by decide +kernel

private def box17503_12_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram611_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a021a0a25050a881a75187a08791a49184a974a08384a174a197817481a871a3718031703175a871a881a7))).map Grid.toRows)
private def box17503_12_gram611_run8 : Option (Grid 11) := box17503_12_gram611_run8Rows.map Grid.ofRows
private theorem box17503_12_gram611_run8_eq : (box17503_12_gram611_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a021a0a25050a881a75187a08791a49184a974a08384a174a197817481a871a3718031703175a871a881a7)) = box17503_12_gram611_run8 := by decide +kernel

private def box17503_12_gram611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram611_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a021a0a25050a881a75187a08791a49184a974a08384a174a19781))).map Grid.toRows)
private def box17503_12_gram611_run16 : Option (Grid 11) := box17503_12_gram611_run16Rows.map Grid.ofRows
private theorem box17503_12_gram611_run16_eq : (box17503_12_gram611_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a021a0a25050a881a75187a08791a49184a974a08384a174a19781)) = box17503_12_gram611_run16 := by decide +kernel

private def box17503_12_gram611_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram611_run16.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a021a0a25050a881a75187))).map Grid.toRows)
private def box17503_12_gram611_run24 : Option (Grid 11) := box17503_12_gram611_run24Rows.map Grid.ofRows
private theorem box17503_12_gram611_run24_eq : (box17503_12_gram611_run16.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a021a0a25050a881a75187)) = box17503_12_gram611_run24 := by decide +kernel

private def box17503_12_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram611_run24.bind (run row17503Orientation.signs 4 0x9276728575a192a1))).map Grid.toRows)
private def box17503_12_gram611_run32 : Option (Grid 11) := box17503_12_gram611_run32Rows.map Grid.ofRows
private theorem box17503_12_gram611_run32_eq : (box17503_12_gram611_run24.bind (run row17503Orientation.signs 4 0x9276728575a192a1)) = box17503_12_gram611_run32 := by decide +kernel

private theorem box17503_12_gram611_run : box17503_12_gram609_right.bind (run row17503Orientation.signs 36 0x9276728575a192a19781a25182a021a0a25050a881a75187a08791a49184a974a08384a174a197817481a871a3718031703175a871a881a7a1879183708387a171a887a3a3818431) = box17503_12_gram611_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9276728575a192a19781a25182a021a0a25050a881a75187a08791a49184a974a08384a174a197817481a871a3718031703175a871a881a7a1879183708387a171a887a3a3818431 box17503_12_gram611_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9276728575a192a19781a25182a021a0a25050a881a75187a08791a49184a974a08384a174a197817481a871a3718031703175a871a881a7 box17503_12_gram611_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9276728575a192a19781a25182a021a0a25050a881a75187a08791a49184a974a08384a174a19781 box17503_12_gram611_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9276728575a192a19781a25182a021a0a25050a881a75187 box17503_12_gram611_run24_eq (box17503_12_gram611_run32_eq))))

def box17503_12_gram611 : Tree 11 := .close 36 0x9276728575a192a19781a25182a021a0a25050a881a75187a08791a49184a974a08384a174a197817481a871a3718031703175a871a881a7a1879183708387a171a887a3a3818431
private theorem box17503_12_gram611_checked : box17503_12_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram609_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram611_run (by decide +kernel)

def box17503_12_gram609 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram610 box17503_12_gram611
private theorem box17503_12_gram609_checked : box17503_12_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram608_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram609_run box17503_12_gram609_left_eq box17503_12_gram609_right_eq box17503_12_gram610_checked box17503_12_gram611_checked

private theorem box17503_12_gram612_run : box17503_12_gram608_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram608_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram608_right

private def box17503_12_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram608_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram612_left : Option (Grid 11) := box17503_12_gram612_leftRows.map Grid.ofRows
private theorem box17503_12_gram612_left_eq : splitChild? row17503Orientation.signs box17503_12_gram608_right 0 0 1 8 (175674654394200) false = box17503_12_gram612_left := by decide +kernel

private def box17503_12_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram608_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram612_right : Option (Grid 11) := box17503_12_gram612_rightRows.map Grid.ofRows
private theorem box17503_12_gram612_right_eq : splitChild? row17503Orientation.signs box17503_12_gram608_right 0 0 1 8 (175674654394200) true = box17503_12_gram612_right := by decide +kernel

private def box17503_12_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram612_left.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a071a851a884a7a1875187a08787a174a140a17451a08787a575a154a151a870a85183a08175a853a887a3a083a3818031))).map Grid.toRows)
private def box17503_12_gram613_run0 : Option (Grid 11) := box17503_12_gram613_run0Rows.map Grid.ofRows
private theorem box17503_12_gram613_run0_eq : (box17503_12_gram612_left.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a071a851a884a7a1875187a08787a174a140a17451a08787a575a154a151a870a85183a08175a853a887a3a083a3818031)) = box17503_12_gram613_run0 := by decide +kernel

private def box17503_12_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram613_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a071a851a884a7a1875187a08787a174a140a17451a08787a575a154a151a870a8))).map Grid.toRows)
private def box17503_12_gram613_run8 : Option (Grid 11) := box17503_12_gram613_run8Rows.map Grid.ofRows
private theorem box17503_12_gram613_run8_eq : (box17503_12_gram613_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a071a851a884a7a1875187a08787a174a140a17451a08787a575a154a151a870a8)) = box17503_12_gram613_run8 := by decide +kernel

private def box17503_12_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram613_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a071a851a884a7a1875187a08787a174a1))).map Grid.toRows)
private def box17503_12_gram613_run16 : Option (Grid 11) := box17503_12_gram613_run16Rows.map Grid.ofRows
private theorem box17503_12_gram613_run16_eq : (box17503_12_gram613_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a071a851a884a7a1875187a08787a174a1)) = box17503_12_gram613_run16 := by decide +kernel

private def box17503_12_gram613_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram613_run16.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a0))).map Grid.toRows)
private def box17503_12_gram613_run24 : Option (Grid 11) := box17503_12_gram613_run24Rows.map Grid.ofRows
private theorem box17503_12_gram613_run24_eq : (box17503_12_gram613_run16.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a0)) = box17503_12_gram613_run24 := by decide +kernel

private def box17503_12_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram613_run24.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a087))).map Grid.toRows)
private def box17503_12_gram613_run32 : Option (Grid 11) := box17503_12_gram613_run32Rows.map Grid.ofRows
private theorem box17503_12_gram613_run32_eq : (box17503_12_gram613_run24.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a087)) = box17503_12_gram613_run32 := by decide +kernel

private def box17503_12_gram613_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram613_run32.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a1))).map Grid.toRows)
private def box17503_12_gram613_run40 : Option (Grid 11) := box17503_12_gram613_run40Rows.map Grid.ofRows
private theorem box17503_12_gram613_run40_eq : (box17503_12_gram613_run32.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a1)) = box17503_12_gram613_run40 := by decide +kernel

private def box17503_12_gram613_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram613_run40.bind (run row17503Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box17503_12_gram613_run48 : Option (Grid 11) := box17503_12_gram613_run48Rows.map Grid.ofRows
private theorem box17503_12_gram613_run48_eq : (box17503_12_gram613_run40.bind (run row17503Orientation.signs 3 0x932121303210)) = box17503_12_gram613_run48 := by decide +kernel

private theorem box17503_12_gram613_run : box17503_12_gram612_left.bind (run row17503Orientation.signs 51 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a071a851a884a7a1875187a08787a174a140a17451a08787a575a154a151a870a85183a08175a853a887a3a083a3818031) = box17503_12_gram613_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a071a851a884a7a1875187a08787a174a140a17451a08787a575a154a151a870a85183a08175a853a887a3a083a3818031 box17503_12_gram613_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a071a851a884a7a1875187a08787a174a140a17451a08787a575a154a151a870a8 box17503_12_gram613_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a071a851a884a7a1875187a08787a174a1 box17503_12_gram613_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a0 box17503_12_gram613_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a087 box17503_12_gram613_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x93212130321021a9927672859184a974918375a174a1 box17503_12_gram613_run40_eq (box17503_12_gram613_run48_eq))))))

def box17503_12_gram613 : Tree 11 := .close 51 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a021a05187a0879184918375a140a19381a251703184a071a851a884a7a1875187a08787a174a140a17451a08787a575a154a151a870a85183a08175a853a887a3a083a3818031
private theorem box17503_12_gram613_checked : box17503_12_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram612_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram613_run (by decide +kernel)

private def box17503_12_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram612_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_12_gram614_run0 : Option (Grid 11) := box17503_12_gram614_run0Rows.map Grid.ofRows
private theorem box17503_12_gram614_run0_eq : (box17503_12_gram612_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram614_run0 := by decide +kernel

private theorem box17503_12_gram614_run : box17503_12_gram612_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram614_run0 :=
  box17503_12_gram614_run0_eq

private def box17503_12_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram614_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram614_left : Option (Grid 11) := box17503_12_gram614_leftRows.map Grid.ofRows
private theorem box17503_12_gram614_left_eq : splitChild? row17503Orientation.signs box17503_12_gram614_run0 0 0 1 10 (87961694398547) false = box17503_12_gram614_left := by decide +kernel

private def box17503_12_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram614_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram614_right : Option (Grid 11) := box17503_12_gram614_rightRows.map Grid.ofRows
private theorem box17503_12_gram614_right_eq : splitChild? row17503Orientation.signs box17503_12_gram614_run0 0 0 1 10 (87961694398547) true = box17503_12_gram614_right := by decide +kernel

private def box17503_12_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram614_left.bind (run row17503Orientation.signs 7 0x9183518353a8918487a384a1a381))).map Grid.toRows)
private def box17503_12_gram615_run0 : Option (Grid 11) := box17503_12_gram615_run0Rows.map Grid.ofRows
private theorem box17503_12_gram615_run0_eq : (box17503_12_gram614_left.bind (run row17503Orientation.signs 7 0x9183518353a8918487a384a1a381)) = box17503_12_gram615_run0 := by decide +kernel

private theorem box17503_12_gram615_run : box17503_12_gram614_left.bind (run row17503Orientation.signs 7 0x9183518353a8918487a384a1a381) = box17503_12_gram615_run0 :=
  box17503_12_gram615_run0_eq

private def box17503_12_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram615_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram615_left : Option (Grid 11) := box17503_12_gram615_leftRows.map Grid.ofRows
private theorem box17503_12_gram615_left_eq : splitChild? row17503Orientation.signs box17503_12_gram615_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram615_left := by decide +kernel

private def box17503_12_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram615_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram615_right : Option (Grid 11) := box17503_12_gram615_rightRows.map Grid.ofRows
private theorem box17503_12_gram615_right_eq : splitChild? row17503Orientation.signs box17503_12_gram615_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram615_right := by decide +kernel

private def box17503_12_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram615_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183938182a084a7a08791849183a08375a174a19381a3717451a251703154a871a851a884a791849183708387a184a19381))).map Grid.toRows)
private def box17503_12_gram616_run0 : Option (Grid 11) := box17503_12_gram616_run0Rows.map Grid.ofRows
private theorem box17503_12_gram616_run0_eq : (box17503_12_gram615_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183938182a084a7a08791849183a08375a174a19381a3717451a251703154a871a851a884a791849183708387a184a19381)) = box17503_12_gram616_run0 := by decide +kernel

private def box17503_12_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram616_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183938182a084a7a08791849183a08375a174a19381a3717451a251703154a871a8))).map Grid.toRows)
private def box17503_12_gram616_run8 : Option (Grid 11) := box17503_12_gram616_run8Rows.map Grid.ofRows
private theorem box17503_12_gram616_run8_eq : (box17503_12_gram616_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183938182a084a7a08791849183a08375a174a19381a3717451a251703154a871a8)) = box17503_12_gram616_run8 := by decide +kernel

private def box17503_12_gram616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram616_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183938182a084a7a08791849183a08375a1))).map Grid.toRows)
private def box17503_12_gram616_run16 : Option (Grid 11) := box17503_12_gram616_run16Rows.map Grid.ofRows
private theorem box17503_12_gram616_run16_eq : (box17503_12_gram616_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183938182a084a7a08791849183a08375a1)) = box17503_12_gram616_run16 := by decide +kernel

private def box17503_12_gram616_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram616_run16.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183))).map Grid.toRows)
private def box17503_12_gram616_run24 : Option (Grid 11) := box17503_12_gram616_run24Rows.map Grid.ofRows
private theorem box17503_12_gram616_run24_eq : (box17503_12_gram616_run16.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183)) = box17503_12_gram616_run24 := by decide +kernel

private def box17503_12_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram616_run24.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_12_gram616_run32 : Option (Grid 11) := box17503_12_gram616_run32Rows.map Grid.ofRows
private theorem box17503_12_gram616_run32_eq : (box17503_12_gram616_run24.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285)) = box17503_12_gram616_run32 := by decide +kernel

private def box17503_12_gram616_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram616_run32.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a28572859183))).map Grid.toRows)
private def box17503_12_gram616_run40 : Option (Grid 11) := box17503_12_gram616_run40Rows.map Grid.ofRows
private theorem box17503_12_gram616_run40_eq : (box17503_12_gram616_run32.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a28572859183)) = box17503_12_gram616_run40 := by decide +kernel

private def box17503_12_gram616_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram616_run40.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a1))).map Grid.toRows)
private def box17503_12_gram616_run48 : Option (Grid 11) := box17503_12_gram616_run48Rows.map Grid.ofRows
private theorem box17503_12_gram616_run48_eq : (box17503_12_gram616_run40.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a4a97492a1)) = box17503_12_gram616_run48 := by decide +kernel

private def box17503_12_gram616_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram616_run48.bind (run row17503Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box17503_12_gram616_run56 : Option (Grid 11) := box17503_12_gram616_run56Rows.map Grid.ofRows
private theorem box17503_12_gram616_run56_eq : (box17503_12_gram616_run48.bind (run row17503Orientation.signs 3 0x932121303210)) = box17503_12_gram616_run56 := by decide +kernel

private theorem box17503_12_gram616_run : box17503_12_gram615_left.bind (run row17503Orientation.signs 59 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183938182a084a7a08791849183a08375a174a19381a3717451a251703154a871a851a884a791849183708387a184a19381) = box17503_12_gram616_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183938182a084a7a08791849183a08375a174a19381a3717451a251703154a871a851a884a791849183708387a184a19381 box17503_12_gram616_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183938182a084a7a08791849183a08375a174a19381a3717451a251703154a871a8 box17503_12_gram616_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183938182a084a7a08791849183a08375a1 box17503_12_gram616_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183 box17503_12_gram616_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285 box17503_12_gram616_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a28572859183 box17503_12_gram616_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x93212130321021a99276a285728597a491a4a97492a1 box17503_12_gram616_run48_eq (box17503_12_gram616_run56_eq)))))))

def box17503_12_gram616 : Tree 11 := .close 59 0x93212130321021a99276a285728597a491a4a97492a19781a92182a021a09276a285728591839781938182a0a2859183938182a0a285a97491839781938182a0a28591849183938182a084a7a08791849183a08375a174a19381a3717451a251703154a871a851a884a791849183708387a184a19381
private theorem box17503_12_gram616_checked : box17503_12_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram615_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram616_run (by decide +kernel)

private def box17503_12_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram615_right.bind (run row17503Orientation.signs 8 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a884a743a75187a087a974918375a184a174a154a1978174819381a3718031703171a851a881a7a3879184708387a184a1))).map Grid.toRows)
private def box17503_12_gram617_run0 : Option (Grid 11) := box17503_12_gram617_run0Rows.map Grid.ofRows
private theorem box17503_12_gram617_run0_eq : (box17503_12_gram615_right.bind (run row17503Orientation.signs 8 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a884a743a75187a087a974918375a184a174a154a1978174819381a3718031703171a851a881a7a3879184708387a184a1)) = box17503_12_gram617_run0 := by decide +kernel

private def box17503_12_gram617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram617_run0.bind (run row17503Orientation.signs 8 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a884a743a75187a087a974918375a184a174a154a1978174819381a37180317031))).map Grid.toRows)
private def box17503_12_gram617_run8 : Option (Grid 11) := box17503_12_gram617_run8Rows.map Grid.ofRows
private theorem box17503_12_gram617_run8_eq : (box17503_12_gram617_run0.bind (run row17503Orientation.signs 8 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a884a743a75187a087a974918375a184a174a154a1978174819381a37180317031)) = box17503_12_gram617_run8 := by decide +kernel

private def box17503_12_gram617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram617_run8.bind (run row17503Orientation.signs 8 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a884a743a75187a087a974918375a184a1))).map Grid.toRows)
private def box17503_12_gram617_run16 : Option (Grid 11) := box17503_12_gram617_run16Rows.map Grid.ofRows
private theorem box17503_12_gram617_run16_eq : (box17503_12_gram617_run8.bind (run row17503Orientation.signs 8 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a884a743a75187a087a974918375a184a1)) = box17503_12_gram617_run16 := by decide +kernel

private def box17503_12_gram617_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram617_run16.bind (run row17503Orientation.signs 8 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a8))).map Grid.toRows)
private def box17503_12_gram617_run24 : Option (Grid 11) := box17503_12_gram617_run24Rows.map Grid.ofRows
private theorem box17503_12_gram617_run24_eq : (box17503_12_gram617_run16.bind (run row17503Orientation.signs 8 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a8)) = box17503_12_gram617_run24 := by decide +kernel

private def box17503_12_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram617_run24.bind (run row17503Orientation.signs 8 0x92519231952121305120321021a9927672859184954375a192a1))).map Grid.toRows)
private def box17503_12_gram617_run32 : Option (Grid 11) := box17503_12_gram617_run32Rows.map Grid.ofRows
private theorem box17503_12_gram617_run32_eq : (box17503_12_gram617_run24.bind (run row17503Orientation.signs 8 0x92519231952121305120321021a9927672859184954375a192a1)) = box17503_12_gram617_run32 := by decide +kernel

private def box17503_12_gram617_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram617_run32.bind (run row17503Orientation.signs 5 0x92519231952121305120))).map Grid.toRows)
private def box17503_12_gram617_run40 : Option (Grid 11) := box17503_12_gram617_run40Rows.map Grid.ofRows
private theorem box17503_12_gram617_run40_eq : (box17503_12_gram617_run32.bind (run row17503Orientation.signs 5 0x92519231952121305120)) = box17503_12_gram617_run40 := by decide +kernel

private theorem box17503_12_gram617_run : box17503_12_gram615_right.bind (run row17503Orientation.signs 45 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a884a743a75187a087a974918375a184a174a154a1978174819381a3718031703171a851a881a7a3879184708387a184a1) = box17503_12_gram617_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a884a743a75187a087a974918375a184a174a154a1978174819381a3718031703171a851a881a7a3879184708387a184a1 box17503_12_gram617_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a884a743a75187a087a974918375a184a174a154a1978174819381a37180317031 box17503_12_gram617_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a884a743a75187a087a974918375a184a1 box17503_12_gram617_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a8 box17503_12_gram617_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x92519231952121305120321021a9927672859184954375a192a1 box17503_12_gram617_run32_eq (box17503_12_gram617_run40_eq)))))

def box17503_12_gram617 : Tree 11 := .close 45 0x92519231952121305120321021a9927672859184954375a192a19381a25182a0a250215097a853a850a884a743a75187a087a974918375a184a174a154a1978174819381a3718031703171a851a881a7a3879184708387a184a1
private theorem box17503_12_gram617_checked : box17503_12_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram615_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram617_run (by decide +kernel)

def box17503_12_gram615 : Tree 11 := .split 7 0x9183518353a8918487a384a1a381 8 10 (-38253123114219) box17503_12_gram616 box17503_12_gram617
private theorem box17503_12_gram615_checked : box17503_12_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram614_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram615_run box17503_12_gram615_left_eq box17503_12_gram615_right_eq box17503_12_gram616_checked box17503_12_gram617_checked

private def box17503_12_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram614_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_12_gram618_run0 : Option (Grid 11) := box17503_12_gram618_run0Rows.map Grid.ofRows
private theorem box17503_12_gram618_run0_eq : (box17503_12_gram614_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_12_gram618_run0 := by decide +kernel

private theorem box17503_12_gram618_run : box17503_12_gram614_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_12_gram618_run0 :=
  box17503_12_gram618_run0_eq

private def box17503_12_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram618_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram618_left : Option (Grid 11) := box17503_12_gram618_leftRows.map Grid.ofRows
private theorem box17503_12_gram618_left_eq : splitChild? row17503Orientation.signs box17503_12_gram618_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram618_left := by decide +kernel

private def box17503_12_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram618_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram618_right : Option (Grid 11) := box17503_12_gram618_rightRows.map Grid.ofRows
private theorem box17503_12_gram618_right_eq : splitChild? row17503Orientation.signs box17503_12_gram618_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram618_right := by decide +kernel

private def box17503_12_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram618_left.bind (run row17503Orientation.signs 8 0xa0879183708387a187a575a151a8918484a1))).map Grid.toRows)
private def box17503_12_gram619_run0 : Option (Grid 11) := box17503_12_gram619_run0Rows.map Grid.ofRows
private theorem box17503_12_gram619_run0_eq : (box17503_12_gram618_left.bind (run row17503Orientation.signs 8 0xa0879183708387a187a575a151a8918484a1)) = box17503_12_gram619_run0 := by decide +kernel

private def box17503_12_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram619_run0.bind (run row17503Orientation.signs 1 0xa087))).map Grid.toRows)
private def box17503_12_gram619_run8 : Option (Grid 11) := box17503_12_gram619_run8Rows.map Grid.ofRows
private theorem box17503_12_gram619_run8_eq : (box17503_12_gram619_run0.bind (run row17503Orientation.signs 1 0xa087)) = box17503_12_gram619_run8 := by decide +kernel

private theorem box17503_12_gram619_run : box17503_12_gram618_left.bind (run row17503Orientation.signs 9 0xa0879183708387a187a575a151a8918484a1) = box17503_12_gram619_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0879183708387a187a575a151a8918484a1 box17503_12_gram619_run0_eq (box17503_12_gram619_run8_eq)

private def box17503_12_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram619_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram619_left : Option (Grid 11) := box17503_12_gram619_leftRows.map Grid.ofRows
private theorem box17503_12_gram619_left_eq : splitChild? row17503Orientation.signs box17503_12_gram619_run8 0 0 1 8 (187740317091245) false = box17503_12_gram619_left := by decide +kernel

private def box17503_12_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram619_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram619_right : Option (Grid 11) := box17503_12_gram619_rightRows.map Grid.ofRows
private theorem box17503_12_gram619_right_eq : splitChild? row17503Orientation.signs box17503_12_gram619_run8 0 0 1 8 (187740317091245) true = box17503_12_gram619_right := by decide +kernel

private def box17503_12_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram619_left.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a9927640a197819381a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_12_gram620_run0 : Option (Grid 11) := box17503_12_gram620_run0Rows.map Grid.ofRows
private theorem box17503_12_gram620_run0_eq : (box17503_12_gram619_left.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a9927640a197819381a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031)) = box17503_12_gram620_run0 := by decide +kernel

private def box17503_12_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram620_run0.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a9927640a197819381a2517251a941215075a871a851a850a8))).map Grid.toRows)
private def box17503_12_gram620_run8 : Option (Grid 11) := box17503_12_gram620_run8Rows.map Grid.ofRows
private theorem box17503_12_gram620_run8_eq : (box17503_12_gram620_run0.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a9927640a197819381a2517251a941215075a871a851a850a8)) = box17503_12_gram620_run8 := by decide +kernel

private def box17503_12_gram620_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram620_run8.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a9927640a197819381))).map Grid.toRows)
private def box17503_12_gram620_run16 : Option (Grid 11) := box17503_12_gram620_run16Rows.map Grid.ofRows
private theorem box17503_12_gram620_run16_eq : (box17503_12_gram620_run8.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a9927640a197819381)) = box17503_12_gram620_run16 := by decide +kernel

private def box17503_12_gram620_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram620_run16.bind (run row17503Orientation.signs 6 0x943242a1a291329143819321))).map Grid.toRows)
private def box17503_12_gram620_run24 : Option (Grid 11) := box17503_12_gram620_run24Rows.map Grid.ofRows
private theorem box17503_12_gram620_run24_eq : (box17503_12_gram620_run16.bind (run row17503Orientation.signs 6 0x943242a1a291329143819321)) = box17503_12_gram620_run24 := by decide +kernel

private theorem box17503_12_gram620_run : box17503_12_gram619_left.bind (run row17503Orientation.signs 30 0x943242a1a29132914381932142a02130321021a9927640a197819381a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031) = box17503_12_gram620_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x943242a1a29132914381932142a02130321021a9927640a197819381a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031 box17503_12_gram620_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x943242a1a29132914381932142a02130321021a9927640a197819381a2517251a941215075a871a851a850a8 box17503_12_gram620_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x943242a1a29132914381932142a02130321021a9927640a197819381 box17503_12_gram620_run16_eq (box17503_12_gram620_run24_eq)))

def box17503_12_gram620 : Tree 11 := .close 30 0x943242a1a29132914381932142a02130321021a9927640a197819381a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_12_gram620_checked : box17503_12_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram619_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram620_run (by decide +kernel)

private def box17503_12_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram619_right.bind (run row17503Orientation.signs 8 0x93a8918397a1a94193a891839381a94191839381903151a89184918384a1a38193818031))).map Grid.toRows)
private def box17503_12_gram621_run0 : Option (Grid 11) := box17503_12_gram621_run0Rows.map Grid.ofRows
private theorem box17503_12_gram621_run0_eq : (box17503_12_gram619_right.bind (run row17503Orientation.signs 8 0x93a8918397a1a94193a891839381a94191839381903151a89184918384a1a38193818031)) = box17503_12_gram621_run0 := by decide +kernel

private def box17503_12_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram621_run0.bind (run row17503Orientation.signs 8 0x93a8918397a1a94193a891839381a94191839381))).map Grid.toRows)
private def box17503_12_gram621_run8 : Option (Grid 11) := box17503_12_gram621_run8Rows.map Grid.ofRows
private theorem box17503_12_gram621_run8_eq : (box17503_12_gram621_run0.bind (run row17503Orientation.signs 8 0x93a8918397a1a94193a891839381a94191839381)) = box17503_12_gram621_run8 := by decide +kernel

private def box17503_12_gram621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram621_run8.bind (run row17503Orientation.signs 2 0x93a89183))).map Grid.toRows)
private def box17503_12_gram621_run16 : Option (Grid 11) := box17503_12_gram621_run16Rows.map Grid.ofRows
private theorem box17503_12_gram621_run16_eq : (box17503_12_gram621_run8.bind (run row17503Orientation.signs 2 0x93a89183)) = box17503_12_gram621_run16 := by decide +kernel

private theorem box17503_12_gram621_run : box17503_12_gram619_right.bind (run row17503Orientation.signs 18 0x93a8918397a1a94193a891839381a94191839381903151a89184918384a1a38193818031) = box17503_12_gram621_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8918397a1a94193a891839381a94191839381903151a89184918384a1a38193818031 box17503_12_gram621_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8918397a1a94193a891839381a94191839381 box17503_12_gram621_run8_eq (box17503_12_gram621_run16_eq))

private def box17503_12_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram621_run16 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram621_left : Option (Grid 11) := box17503_12_gram621_leftRows.map Grid.ofRows
private theorem box17503_12_gram621_left_eq : splitChild? row17503Orientation.signs box17503_12_gram621_run16 0 0 1 10 (94175265809088) false = box17503_12_gram621_left := by decide +kernel

private def box17503_12_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram621_run16 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram621_right : Option (Grid 11) := box17503_12_gram621_rightRows.map Grid.ofRows
private theorem box17503_12_gram621_right_eq : splitChild? row17503Orientation.signs box17503_12_gram621_run16 0 0 1 10 (94175265809088) true = box17503_12_gram621_right := by decide +kernel

private def box17503_12_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram621_left.bind (run row17503Orientation.signs 8 0x312021a9a2877296927692a1a2517251a941215097a851a850a8a0879184918387a175a184a1a081a941))).map Grid.toRows)
private def box17503_12_gram622_run0 : Option (Grid 11) := box17503_12_gram622_run0Rows.map Grid.ofRows
private theorem box17503_12_gram622_run0_eq : (box17503_12_gram621_left.bind (run row17503Orientation.signs 8 0x312021a9a2877296927692a1a2517251a941215097a851a850a8a0879184918387a175a184a1a081a941)) = box17503_12_gram622_run0 := by decide +kernel

private def box17503_12_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram622_run0.bind (run row17503Orientation.signs 8 0x312021a9a2877296927692a1a2517251a941215097a851a850a8))).map Grid.toRows)
private def box17503_12_gram622_run8 : Option (Grid 11) := box17503_12_gram622_run8Rows.map Grid.ofRows
private theorem box17503_12_gram622_run8_eq : (box17503_12_gram622_run0.bind (run row17503Orientation.signs 8 0x312021a9a2877296927692a1a2517251a941215097a851a850a8)) = box17503_12_gram622_run8 := by decide +kernel

private def box17503_12_gram622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram622_run8.bind (run row17503Orientation.signs 5 0x312021a9a28772969276))).map Grid.toRows)
private def box17503_12_gram622_run16 : Option (Grid 11) := box17503_12_gram622_run16Rows.map Grid.ofRows
private theorem box17503_12_gram622_run16_eq : (box17503_12_gram622_run8.bind (run row17503Orientation.signs 5 0x312021a9a28772969276)) = box17503_12_gram622_run16 := by decide +kernel

private theorem box17503_12_gram622_run : box17503_12_gram621_left.bind (run row17503Orientation.signs 21 0x312021a9a2877296927692a1a2517251a941215097a851a850a8a0879184918387a175a184a1a081a941) = box17503_12_gram622_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312021a9a2877296927692a1a2517251a941215097a851a850a8a0879184918387a175a184a1a081a941 box17503_12_gram622_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a9a2877296927692a1a2517251a941215097a851a850a8 box17503_12_gram622_run8_eq (box17503_12_gram622_run16_eq))

def box17503_12_gram622 : Tree 11 := .close 21 0x312021a9a2877296927692a1a2517251a941215097a851a850a8a0879184918387a175a184a1a081a941
private theorem box17503_12_gram622_checked : box17503_12_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram621_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram622_run (by decide +kernel)

private def box17503_12_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram621_right.bind (run row17503Orientation.signs 8 0x8094905292a192769183954354a14381a2517251a941215097a893a853a851a850a8918484a140a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram623_run0 : Option (Grid 11) := box17503_12_gram623_run0Rows.map Grid.ofRows
private theorem box17503_12_gram623_run0_eq : (box17503_12_gram621_right.bind (run row17503Orientation.signs 8 0x8094905292a192769183954354a14381a2517251a941215097a893a853a851a850a8918484a140a1a381a081a941)) = box17503_12_gram623_run0 := by decide +kernel

private def box17503_12_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram623_run0.bind (run row17503Orientation.signs 8 0x8094905292a192769183954354a14381a2517251a941215097a893a853a8))).map Grid.toRows)
private def box17503_12_gram623_run8 : Option (Grid 11) := box17503_12_gram623_run8Rows.map Grid.ofRows
private theorem box17503_12_gram623_run8_eq : (box17503_12_gram623_run0.bind (run row17503Orientation.signs 8 0x8094905292a192769183954354a14381a2517251a941215097a893a853a8)) = box17503_12_gram623_run8 := by decide +kernel

private def box17503_12_gram623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram623_run8.bind (run row17503Orientation.signs 7 0x8094905292a192769183954354a1))).map Grid.toRows)
private def box17503_12_gram623_run16 : Option (Grid 11) := box17503_12_gram623_run16Rows.map Grid.ofRows
private theorem box17503_12_gram623_run16_eq : (box17503_12_gram623_run8.bind (run row17503Orientation.signs 7 0x8094905292a192769183954354a1)) = box17503_12_gram623_run16 := by decide +kernel

private theorem box17503_12_gram623_run : box17503_12_gram621_right.bind (run row17503Orientation.signs 23 0x8094905292a192769183954354a14381a2517251a941215097a893a853a851a850a8918484a140a1a381a081a941) = box17503_12_gram623_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905292a192769183954354a14381a2517251a941215097a893a853a851a850a8918484a140a1a381a081a941 box17503_12_gram623_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292a192769183954354a14381a2517251a941215097a893a853a8 box17503_12_gram623_run8_eq (box17503_12_gram623_run16_eq))

def box17503_12_gram623 : Tree 11 := .close 23 0x8094905292a192769183954354a14381a2517251a941215097a893a853a851a850a8918484a140a1a381a081a941
private theorem box17503_12_gram623_checked : box17503_12_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram621_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram623_run (by decide +kernel)

def box17503_12_gram621 : Tree 11 := .split 18 0x93a8918397a1a94193a891839381a94191839381903151a89184918384a1a38193818031 1 10 (94175265809088) box17503_12_gram622 box17503_12_gram623
private theorem box17503_12_gram621_checked : box17503_12_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram619_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram621_run box17503_12_gram621_left_eq box17503_12_gram621_right_eq box17503_12_gram622_checked box17503_12_gram623_checked

def box17503_12_gram619 : Tree 11 := .split 9 0xa0879183708387a187a575a151a8918484a1 1 8 (187740317091245) box17503_12_gram620 box17503_12_gram621
private theorem box17503_12_gram619_checked : box17503_12_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram618_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram619_run box17503_12_gram619_left_eq box17503_12_gram619_right_eq box17503_12_gram620_checked box17503_12_gram621_checked

private def box17503_12_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram618_right.bind (run row17503Orientation.signs 8 0xa0879183708387a19041918487a384a1a381))).map Grid.toRows)
private def box17503_12_gram624_run0 : Option (Grid 11) := box17503_12_gram624_run0Rows.map Grid.ofRows
private theorem box17503_12_gram624_run0_eq : (box17503_12_gram618_right.bind (run row17503Orientation.signs 8 0xa0879183708387a19041918487a384a1a381)) = box17503_12_gram624_run0 := by decide +kernel

private def box17503_12_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram624_run0.bind (run row17503Orientation.signs 1 0xa087))).map Grid.toRows)
private def box17503_12_gram624_run8 : Option (Grid 11) := box17503_12_gram624_run8Rows.map Grid.ofRows
private theorem box17503_12_gram624_run8_eq : (box17503_12_gram624_run0.bind (run row17503Orientation.signs 1 0xa087)) = box17503_12_gram624_run8 := by decide +kernel

private theorem box17503_12_gram624_run : box17503_12_gram618_right.bind (run row17503Orientation.signs 9 0xa0879183708387a19041918487a384a1a381) = box17503_12_gram624_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0879183708387a19041918487a384a1a381 box17503_12_gram624_run0_eq (box17503_12_gram624_run8_eq)

private def box17503_12_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram624_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram624_left : Option (Grid 11) := box17503_12_gram624_leftRows.map Grid.ofRows
private theorem box17503_12_gram624_left_eq : splitChild? row17503Orientation.signs box17503_12_gram624_run8 0 0 1 8 (187740317091245) false = box17503_12_gram624_left := by decide +kernel

private def box17503_12_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram624_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram624_right : Option (Grid 11) := box17503_12_gram624_rightRows.map Grid.ofRows
private theorem box17503_12_gram624_right_eq : splitChild? row17503Orientation.signs box17503_12_gram624_run8 0 0 1 8 (187740317091245) true = box17503_12_gram624_right := by decide +kernel

private def box17503_12_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram624_left.bind (run row17503Orientation.signs 8 0x312021a9a287729692767285918475a192a19781a251a94184a082a0a250215071a851a850a8a0879184918387a184a19381a08140818031))).map Grid.toRows)
private def box17503_12_gram625_run0 : Option (Grid 11) := box17503_12_gram625_run0Rows.map Grid.ofRows
private theorem box17503_12_gram625_run0_eq : (box17503_12_gram624_left.bind (run row17503Orientation.signs 8 0x312021a9a287729692767285918475a192a19781a251a94184a082a0a250215071a851a850a8a0879184918387a184a19381a08140818031)) = box17503_12_gram625_run0 := by decide +kernel

private def box17503_12_gram625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram625_run0.bind (run row17503Orientation.signs 8 0x312021a9a287729692767285918475a192a19781a251a94184a082a0a250215071a851a850a8a087))).map Grid.toRows)
private def box17503_12_gram625_run8 : Option (Grid 11) := box17503_12_gram625_run8Rows.map Grid.ofRows
private theorem box17503_12_gram625_run8_eq : (box17503_12_gram625_run0.bind (run row17503Orientation.signs 8 0x312021a9a287729692767285918475a192a19781a251a94184a082a0a250215071a851a850a8a087)) = box17503_12_gram625_run8 := by decide +kernel

private def box17503_12_gram625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram625_run8.bind (run row17503Orientation.signs 8 0x312021a9a287729692767285918475a192a19781a251a941))).map Grid.toRows)
private def box17503_12_gram625_run16 : Option (Grid 11) := box17503_12_gram625_run16Rows.map Grid.ofRows
private theorem box17503_12_gram625_run16_eq : (box17503_12_gram625_run8.bind (run row17503Orientation.signs 8 0x312021a9a287729692767285918475a192a19781a251a941)) = box17503_12_gram625_run16 := by decide +kernel

private def box17503_12_gram625_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram625_run16.bind (run row17503Orientation.signs 4 0x312021a9a2877296))).map Grid.toRows)
private def box17503_12_gram625_run24 : Option (Grid 11) := box17503_12_gram625_run24Rows.map Grid.ofRows
private theorem box17503_12_gram625_run24_eq : (box17503_12_gram625_run16.bind (run row17503Orientation.signs 4 0x312021a9a2877296)) = box17503_12_gram625_run24 := by decide +kernel

private theorem box17503_12_gram625_run : box17503_12_gram624_left.bind (run row17503Orientation.signs 28 0x312021a9a287729692767285918475a192a19781a251a94184a082a0a250215071a851a850a8a0879184918387a184a19381a08140818031) = box17503_12_gram625_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312021a9a287729692767285918475a192a19781a251a94184a082a0a250215071a851a850a8a0879184918387a184a19381a08140818031 box17503_12_gram625_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a9a287729692767285918475a192a19781a251a94184a082a0a250215071a851a850a8a087 box17503_12_gram625_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a9a287729692767285918475a192a19781a251a941 box17503_12_gram625_run16_eq (box17503_12_gram625_run24_eq)))

def box17503_12_gram625 : Tree 11 := .close 28 0x312021a9a287729692767285918475a192a19781a251a94184a082a0a250215071a851a850a8a0879184918387a184a19381a08140818031
private theorem box17503_12_gram625_checked : box17503_12_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram624_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram625_run (by decide +kernel)

private def box17503_12_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram624_right.bind (run row17503Orientation.signs 8 0x97a893a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a8a941918375a19381a380215051a870a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram626_run0 : Option (Grid 11) := box17503_12_gram626_run0Rows.map Grid.ofRows
private theorem box17503_12_gram626_run0_eq : (box17503_12_gram624_right.bind (run row17503Orientation.signs 8 0x97a893a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a8a941918375a19381a380215051a870a850a89184918384a1a3819381a0818031)) = box17503_12_gram626_run0 := by decide +kernel

private def box17503_12_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram626_run0.bind (run row17503Orientation.signs 8 0x97a893a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a8a941918375a19381a380215051a870a8))).map Grid.toRows)
private def box17503_12_gram626_run8 : Option (Grid 11) := box17503_12_gram626_run8Rows.map Grid.ofRows
private theorem box17503_12_gram626_run8_eq : (box17503_12_gram626_run0.bind (run row17503Orientation.signs 8 0x97a893a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a8a941918375a19381a380215051a870a8)) = box17503_12_gram626_run8 := by decide +kernel

private def box17503_12_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram626_run8.bind (run row17503Orientation.signs 8 0x97a893a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a8))).map Grid.toRows)
private def box17503_12_gram626_run16 : Option (Grid 11) := box17503_12_gram626_run16Rows.map Grid.ofRows
private theorem box17503_12_gram626_run16_eq : (box17503_12_gram626_run8.bind (run row17503Orientation.signs 8 0x97a893a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a8)) = box17503_12_gram626_run16 := by decide +kernel

private def box17503_12_gram626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram626_run16.bind (run row17503Orientation.signs 8 0x97a893a891a89183a94193a891a8a941))).map Grid.toRows)
private def box17503_12_gram626_run24 : Option (Grid 11) := box17503_12_gram626_run24Rows.map Grid.ofRows
private theorem box17503_12_gram626_run24_eq : (box17503_12_gram626_run16.bind (run row17503Orientation.signs 8 0x97a893a891a89183a94193a891a8a941)) = box17503_12_gram626_run24 := by decide +kernel

private theorem box17503_12_gram626_run : box17503_12_gram624_right.bind (run row17503Orientation.signs 32 0x97a893a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a8a941918375a19381a380215051a870a850a89184918384a1a3819381a0818031) = box17503_12_gram626_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x97a893a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a8a941918375a19381a380215051a870a850a89184918384a1a3819381a0818031 box17503_12_gram626_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x97a893a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a8a941918375a19381a380215051a870a8 box17503_12_gram626_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x97a893a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a8 box17503_12_gram626_run16_eq (box17503_12_gram626_run24_eq)))

private def box17503_12_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram626_run24 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram626_left : Option (Grid 11) := box17503_12_gram626_leftRows.map Grid.ofRows
private theorem box17503_12_gram626_left_eq : splitChild? row17503Orientation.signs box17503_12_gram626_run24 0 0 1 10 (94175265809088) false = box17503_12_gram626_left := by decide +kernel

private def box17503_12_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram626_run24 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram626_right : Option (Grid 11) := box17503_12_gram626_rightRows.map Grid.ofRows
private theorem box17503_12_gram626_right_eq : splitChild? row17503Orientation.signs box17503_12_gram626_run24 0 0 1 10 (94175265809088) true = box17503_12_gram626_right := by decide +kernel

private def box17503_12_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram626_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251a941215097a871a851a850a8a08772969184918387a175a184a192a1a981a081a251a941))).map Grid.toRows)
private def box17503_12_gram627_run0 : Option (Grid 11) := box17503_12_gram627_run0Rows.map Grid.ofRows
private theorem box17503_12_gram627_run0_eq : (box17503_12_gram626_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251a941215097a871a851a850a8a08772969184918387a175a184a192a1a981a081a251a941)) = box17503_12_gram627_run0 := by decide +kernel

private def box17503_12_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram627_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251a941215097a871a851a850a8a087729691849183))).map Grid.toRows)
private def box17503_12_gram627_run8 : Option (Grid 11) := box17503_12_gram627_run8Rows.map Grid.ofRows
private theorem box17503_12_gram627_run8_eq : (box17503_12_gram627_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251a941215097a871a851a850a8a087729691849183)) = box17503_12_gram627_run8 := by decide +kernel

private def box17503_12_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram627_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251a9412150))).map Grid.toRows)
private def box17503_12_gram627_run16 : Option (Grid 11) := box17503_12_gram627_run16Rows.map Grid.ofRows
private theorem box17503_12_gram627_run16_eq : (box17503_12_gram627_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251a9412150)) = box17503_12_gram627_run16 := by decide +kernel

private def box17503_12_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram627_run16.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_12_gram627_run24 : Option (Grid 11) := box17503_12_gram627_run24Rows.map Grid.ofRows
private theorem box17503_12_gram627_run24_eq : (box17503_12_gram627_run16.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_12_gram627_run24 := by decide +kernel

private theorem box17503_12_gram627_run : box17503_12_gram626_left.bind (run row17503Orientation.signs 26 0x21a7219772969276976292a1a2517251a941215097a871a851a850a8a08772969184918387a175a184a192a1a981a081a251a941) = box17503_12_gram627_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276976292a1a2517251a941215097a871a851a850a8a08772969184918387a175a184a192a1a981a081a251a941 box17503_12_gram627_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276976292a1a2517251a941215097a871a851a850a8a087729691849183 box17503_12_gram627_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276976292a1a2517251a9412150 box17503_12_gram627_run16_eq (box17503_12_gram627_run24_eq)))

def box17503_12_gram627 : Tree 11 := .close 26 0x21a7219772969276976292a1a2517251a941215097a871a851a850a8a08772969184918387a175a184a192a1a981a081a251a941
private theorem box17503_12_gram627_checked : box17503_12_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram626_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram627_run (by decide +kernel)

private def box17503_12_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram626_right.bind (run row17503Orientation.signs 8 0x4098905295a192a192767251a941215097a851a8918484a140a1a251a941))).map Grid.toRows)
private def box17503_12_gram628_run0 : Option (Grid 11) := box17503_12_gram628_run0Rows.map Grid.ofRows
private theorem box17503_12_gram628_run0_eq : (box17503_12_gram626_right.bind (run row17503Orientation.signs 8 0x4098905295a192a192767251a941215097a851a8918484a140a1a251a941)) = box17503_12_gram628_run0 := by decide +kernel

private def box17503_12_gram628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram628_run0.bind (run row17503Orientation.signs 7 0x4098905295a192a192767251a941))).map Grid.toRows)
private def box17503_12_gram628_run8 : Option (Grid 11) := box17503_12_gram628_run8Rows.map Grid.ofRows
private theorem box17503_12_gram628_run8_eq : (box17503_12_gram628_run0.bind (run row17503Orientation.signs 7 0x4098905295a192a192767251a941)) = box17503_12_gram628_run8 := by decide +kernel

private theorem box17503_12_gram628_run : box17503_12_gram626_right.bind (run row17503Orientation.signs 15 0x4098905295a192a192767251a941215097a851a8918484a140a1a251a941) = box17503_12_gram628_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x4098905295a192a192767251a941215097a851a8918484a140a1a251a941 box17503_12_gram628_run0_eq (box17503_12_gram628_run8_eq)

def box17503_12_gram628 : Tree 11 := .close 15 0x4098905295a192a192767251a941215097a851a8918484a140a1a251a941
private theorem box17503_12_gram628_checked : box17503_12_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram626_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram628_run (by decide +kernel)

def box17503_12_gram626 : Tree 11 := .split 32 0x97a893a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a8a941918375a19381a380215051a870a850a89184918384a1a3819381a0818031 1 10 (94175265809088) box17503_12_gram627 box17503_12_gram628
private theorem box17503_12_gram626_checked : box17503_12_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram624_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram626_run box17503_12_gram626_left_eq box17503_12_gram626_right_eq box17503_12_gram627_checked box17503_12_gram628_checked

def box17503_12_gram624 : Tree 11 := .split 9 0xa0879183708387a19041918487a384a1a381 1 8 (187740317091245) box17503_12_gram625 box17503_12_gram626
private theorem box17503_12_gram624_checked : box17503_12_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram618_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram624_run box17503_12_gram624_left_eq box17503_12_gram624_right_eq box17503_12_gram625_checked box17503_12_gram626_checked

def box17503_12_gram618 : Tree 11 := .split 1 0x51a4 8 10 (-38253123114219) box17503_12_gram619 box17503_12_gram624
private theorem box17503_12_gram618_checked : box17503_12_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram614_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram618_run box17503_12_gram618_left_eq box17503_12_gram618_right_eq box17503_12_gram619_checked box17503_12_gram624_checked

def box17503_12_gram614 : Tree 11 := .split 1 0x8431 1 10 (87961694398547) box17503_12_gram615 box17503_12_gram618
private theorem box17503_12_gram614_checked : box17503_12_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram612_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram614_run box17503_12_gram614_left_eq box17503_12_gram614_right_eq box17503_12_gram615_checked box17503_12_gram618_checked

def box17503_12_gram612 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram613 box17503_12_gram614
private theorem box17503_12_gram612_checked : box17503_12_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram608_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram612_run box17503_12_gram612_left_eq box17503_12_gram612_right_eq box17503_12_gram613_checked box17503_12_gram614_checked

def box17503_12_gram608 : Tree 11 := .split 0 0x0 1 10 (75534551577465) box17503_12_gram609 box17503_12_gram612
private theorem box17503_12_gram608_checked : box17503_12_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram607_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram608_run box17503_12_gram608_left_eq box17503_12_gram608_right_eq box17503_12_gram609_checked box17503_12_gram612_checked

private theorem box17503_12_gram629_run : box17503_12_gram607_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram607_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram607_right

private def box17503_12_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram607_right 0 0 1 10 (75534551577465) false).map Grid.toRows)
private def box17503_12_gram629_left : Option (Grid 11) := box17503_12_gram629_leftRows.map Grid.ofRows
private theorem box17503_12_gram629_left_eq : splitChild? row17503Orientation.signs box17503_12_gram607_right 0 0 1 10 (75534551577465) false = box17503_12_gram629_left := by decide +kernel

private def box17503_12_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram607_right 0 0 1 10 (75534551577465) true).map Grid.toRows)
private def box17503_12_gram629_right : Option (Grid 11) := box17503_12_gram629_rightRows.map Grid.ofRows
private theorem box17503_12_gram629_right_eq : splitChild? row17503Orientation.signs box17503_12_gram607_right 0 0 1 10 (75534551577465) true = box17503_12_gram629_right := by decide +kernel

private def box17503_12_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram629_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_12_gram630_run0 : Option (Grid 11) := box17503_12_gram630_run0Rows.map Grid.ofRows
private theorem box17503_12_gram630_run0_eq : (box17503_12_gram629_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_12_gram630_run0 := by decide +kernel

private theorem box17503_12_gram630_run : box17503_12_gram629_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_12_gram630_run0 :=
  box17503_12_gram630_run0_eq

def box17503_12_gram630 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_12_gram630_checked : box17503_12_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram629_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram630_run (by decide +kernel)

private theorem box17503_12_gram631_run : box17503_12_gram629_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram629_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram629_right

private def box17503_12_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram629_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram631_left : Option (Grid 11) := box17503_12_gram631_leftRows.map Grid.ofRows
private theorem box17503_12_gram631_left_eq : splitChild? row17503Orientation.signs box17503_12_gram629_right 0 0 1 8 (175674654394200) false = box17503_12_gram631_left := by decide +kernel

private def box17503_12_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram629_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram631_right : Option (Grid 11) := box17503_12_gram631_rightRows.map Grid.ofRows
private theorem box17503_12_gram631_right_eq : splitChild? row17503Orientation.signs box17503_12_gram629_right 0 0 1 8 (175674654394200) true = box17503_12_gram631_right := by decide +kernel

private def box17503_12_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram631_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_12_gram632_run0 : Option (Grid 11) := box17503_12_gram632_run0Rows.map Grid.ofRows
private theorem box17503_12_gram632_run0_eq : (box17503_12_gram631_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_12_gram632_run0 := by decide +kernel

private theorem box17503_12_gram632_run : box17503_12_gram631_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_12_gram632_run0 :=
  box17503_12_gram632_run0_eq

def box17503_12_gram632 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_12_gram632_checked : box17503_12_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram631_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram632_run (by decide +kernel)

private def box17503_12_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram631_right.bind (run row17503Orientation.signs 8 0x91839381918393819184918384a0723040a1a187a087748193819041703171a8918487a184a184a0a08787a575a170a887a391835183a081403175a853a851a8a083a381438184318031))).map Grid.toRows)
private def box17503_12_gram633_run0 : Option (Grid 11) := box17503_12_gram633_run0Rows.map Grid.ofRows
private theorem box17503_12_gram633_run0_eq : (box17503_12_gram631_right.bind (run row17503Orientation.signs 8 0x91839381918393819184918384a0723040a1a187a087748193819041703171a8918487a184a184a0a08787a575a170a887a391835183a081403175a853a851a8a083a381438184318031)) = box17503_12_gram633_run0 := by decide +kernel

private def box17503_12_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram633_run0.bind (run row17503Orientation.signs 8 0x91839381918393819184918384a0723040a1a187a087748193819041703171a8918487a184a184a0a08787a575a170a887a391835183a0814031))).map Grid.toRows)
private def box17503_12_gram633_run8 : Option (Grid 11) := box17503_12_gram633_run8Rows.map Grid.ofRows
private theorem box17503_12_gram633_run8_eq : (box17503_12_gram633_run0.bind (run row17503Orientation.signs 8 0x91839381918393819184918384a0723040a1a187a087748193819041703171a8918487a184a184a0a08787a575a170a887a391835183a0814031)) = box17503_12_gram633_run8 := by decide +kernel

private def box17503_12_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram633_run8.bind (run row17503Orientation.signs 8 0x91839381918393819184918384a0723040a1a187a087748193819041703171a8918487a184a184a0a087))).map Grid.toRows)
private def box17503_12_gram633_run16 : Option (Grid 11) := box17503_12_gram633_run16Rows.map Grid.ofRows
private theorem box17503_12_gram633_run16_eq : (box17503_12_gram633_run8.bind (run row17503Orientation.signs 8 0x91839381918393819184918384a0723040a1a187a087748193819041703171a8918487a184a184a0a087)) = box17503_12_gram633_run16 := by decide +kernel

private def box17503_12_gram633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram633_run16.bind (run row17503Orientation.signs 8 0x91839381918393819184918384a0723040a1a187a08774819381))).map Grid.toRows)
private def box17503_12_gram633_run24 : Option (Grid 11) := box17503_12_gram633_run24Rows.map Grid.ofRows
private theorem box17503_12_gram633_run24_eq : (box17503_12_gram633_run16.bind (run row17503Orientation.signs 8 0x91839381918393819184918384a0723040a1a187a08774819381)) = box17503_12_gram633_run24 := by decide +kernel

private def box17503_12_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram633_run24.bind (run row17503Orientation.signs 5 0x91839381918393819184))).map Grid.toRows)
private def box17503_12_gram633_run32 : Option (Grid 11) := box17503_12_gram633_run32Rows.map Grid.ofRows
private theorem box17503_12_gram633_run32_eq : (box17503_12_gram633_run24.bind (run row17503Orientation.signs 5 0x91839381918393819184)) = box17503_12_gram633_run32 := by decide +kernel

private theorem box17503_12_gram633_run : box17503_12_gram631_right.bind (run row17503Orientation.signs 37 0x91839381918393819184918384a0723040a1a187a087748193819041703171a8918487a184a184a0a08787a575a170a887a391835183a081403175a853a851a8a083a381438184318031) = box17503_12_gram633_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x91839381918393819184918384a0723040a1a187a087748193819041703171a8918487a184a184a0a08787a575a170a887a391835183a081403175a853a851a8a083a381438184318031 box17503_12_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x91839381918393819184918384a0723040a1a187a087748193819041703171a8918487a184a184a0a08787a575a170a887a391835183a0814031 box17503_12_gram633_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x91839381918393819184918384a0723040a1a187a087748193819041703171a8918487a184a184a0a087 box17503_12_gram633_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x91839381918393819184918384a0723040a1a187a08774819381 box17503_12_gram633_run24_eq (box17503_12_gram633_run32_eq))))

private def box17503_12_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram633_run32 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram633_left : Option (Grid 11) := box17503_12_gram633_leftRows.map Grid.ofRows
private theorem box17503_12_gram633_left_eq : splitChild? row17503Orientation.signs box17503_12_gram633_run32 0 0 1 8 (187740317091245) false = box17503_12_gram633_left := by decide +kernel

private def box17503_12_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram633_run32 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram633_right : Option (Grid 11) := box17503_12_gram633_rightRows.map Grid.ofRows
private theorem box17503_12_gram633_right_eq : splitChild? row17503Orientation.signs box17503_12_gram633_run32 0 0 1 8 (187740317091245) true = box17503_12_gram633_right := by decide +kernel

private def box17503_12_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram633_left.bind (run row17503Orientation.signs 8 0x9084905240a1a08195419231803184a054a032a021a03270a2502150723095a851a850a884a781a7a387a187a0879276a285918491837183708387a184a140a1a98197819381a081a8718031))).map Grid.toRows)
private def box17503_12_gram634_run0 : Option (Grid 11) := box17503_12_gram634_run0Rows.map Grid.ofRows
private theorem box17503_12_gram634_run0_eq : (box17503_12_gram633_left.bind (run row17503Orientation.signs 8 0x9084905240a1a08195419231803184a054a032a021a03270a2502150723095a851a850a884a781a7a387a187a0879276a285918491837183708387a184a140a1a98197819381a081a8718031)) = box17503_12_gram634_run0 := by decide +kernel

private def box17503_12_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram634_run0.bind (run row17503Orientation.signs 8 0x9084905240a1a08195419231803184a054a032a021a03270a2502150723095a851a850a884a781a7a387a187a0879276a285918491837183708387a1))).map Grid.toRows)
private def box17503_12_gram634_run8 : Option (Grid 11) := box17503_12_gram634_run8Rows.map Grid.ofRows
private theorem box17503_12_gram634_run8_eq : (box17503_12_gram634_run0.bind (run row17503Orientation.signs 8 0x9084905240a1a08195419231803184a054a032a021a03270a2502150723095a851a850a884a781a7a387a187a0879276a285918491837183708387a1)) = box17503_12_gram634_run8 := by decide +kernel

private def box17503_12_gram634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram634_run8.bind (run row17503Orientation.signs 8 0x9084905240a1a08195419231803184a054a032a021a03270a2502150723095a851a850a884a781a7a387a187))).map Grid.toRows)
private def box17503_12_gram634_run16 : Option (Grid 11) := box17503_12_gram634_run16Rows.map Grid.ofRows
private theorem box17503_12_gram634_run16_eq : (box17503_12_gram634_run8.bind (run row17503Orientation.signs 8 0x9084905240a1a08195419231803184a054a032a021a03270a2502150723095a851a850a884a781a7a387a187)) = box17503_12_gram634_run16 := by decide +kernel

private def box17503_12_gram634_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram634_run16.bind (run row17503Orientation.signs 8 0x9084905240a1a08195419231803184a054a032a021a03270a2502150))).map Grid.toRows)
private def box17503_12_gram634_run24 : Option (Grid 11) := box17503_12_gram634_run24Rows.map Grid.ofRows
private theorem box17503_12_gram634_run24_eq : (box17503_12_gram634_run16.bind (run row17503Orientation.signs 8 0x9084905240a1a08195419231803184a054a032a021a03270a2502150)) = box17503_12_gram634_run24 := by decide +kernel

private def box17503_12_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram634_run24.bind (run row17503Orientation.signs 6 0x9084905240a1a08195419231))).map Grid.toRows)
private def box17503_12_gram634_run32 : Option (Grid 11) := box17503_12_gram634_run32Rows.map Grid.ofRows
private theorem box17503_12_gram634_run32_eq : (box17503_12_gram634_run24.bind (run row17503Orientation.signs 6 0x9084905240a1a08195419231)) = box17503_12_gram634_run32 := by decide +kernel

private theorem box17503_12_gram634_run : box17503_12_gram633_left.bind (run row17503Orientation.signs 38 0x9084905240a1a08195419231803184a054a032a021a03270a2502150723095a851a850a884a781a7a387a187a0879276a285918491837183708387a184a140a1a98197819381a081a8718031) = box17503_12_gram634_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9084905240a1a08195419231803184a054a032a021a03270a2502150723095a851a850a884a781a7a387a187a0879276a285918491837183708387a184a140a1a98197819381a081a8718031 box17503_12_gram634_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9084905240a1a08195419231803184a054a032a021a03270a2502150723095a851a850a884a781a7a387a187a0879276a285918491837183708387a1 box17503_12_gram634_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9084905240a1a08195419231803184a054a032a021a03270a2502150723095a851a850a884a781a7a387a187 box17503_12_gram634_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9084905240a1a08195419231803184a054a032a021a03270a2502150 box17503_12_gram634_run24_eq (box17503_12_gram634_run32_eq))))

def box17503_12_gram634 : Tree 11 := .close 38 0x9084905240a1a08195419231803184a054a032a021a03270a2502150723095a851a850a884a781a7a387a187a0879276a285918491837183708387a184a140a1a98197819381a081a8718031
private theorem box17503_12_gram634_checked : box17503_12_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram633_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram634_run (by decide +kernel)

private def box17503_12_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram633_right.bind (run row17503Orientation.signs 8 0x9062603232919231213032109276219391839781327093a890a8a38792767285918397819381a9419184918384a19381))).map Grid.toRows)
private def box17503_12_gram635_run0 : Option (Grid 11) := box17503_12_gram635_run0Rows.map Grid.ofRows
private theorem box17503_12_gram635_run0_eq : (box17503_12_gram633_right.bind (run row17503Orientation.signs 8 0x9062603232919231213032109276219391839781327093a890a8a38792767285918397819381a9419184918384a19381)) = box17503_12_gram635_run0 := by decide +kernel

private def box17503_12_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram635_run0.bind (run row17503Orientation.signs 8 0x9062603232919231213032109276219391839781327093a890a8a38792767285))).map Grid.toRows)
private def box17503_12_gram635_run8 : Option (Grid 11) := box17503_12_gram635_run8Rows.map Grid.ofRows
private theorem box17503_12_gram635_run8_eq : (box17503_12_gram635_run0.bind (run row17503Orientation.signs 8 0x9062603232919231213032109276219391839781327093a890a8a38792767285)) = box17503_12_gram635_run8 := by decide +kernel

private def box17503_12_gram635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram635_run8.bind (run row17503Orientation.signs 8 0x90626032329192312130321092762193))).map Grid.toRows)
private def box17503_12_gram635_run16 : Option (Grid 11) := box17503_12_gram635_run16Rows.map Grid.ofRows
private theorem box17503_12_gram635_run16_eq : (box17503_12_gram635_run8.bind (run row17503Orientation.signs 8 0x90626032329192312130321092762193)) = box17503_12_gram635_run16 := by decide +kernel

private theorem box17503_12_gram635_run : box17503_12_gram633_right.bind (run row17503Orientation.signs 24 0x9062603232919231213032109276219391839781327093a890a8a38792767285918397819381a9419184918384a19381) = box17503_12_gram635_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9062603232919231213032109276219391839781327093a890a8a38792767285918397819381a9419184918384a19381 box17503_12_gram635_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9062603232919231213032109276219391839781327093a890a8a38792767285 box17503_12_gram635_run8_eq (box17503_12_gram635_run16_eq))

def box17503_12_gram635 : Tree 11 := .close 24 0x9062603232919231213032109276219391839781327093a890a8a38792767285918397819381a9419184918384a19381
private theorem box17503_12_gram635_checked : box17503_12_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram633_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram635_run (by decide +kernel)

def box17503_12_gram633 : Tree 11 := .split 37 0x91839381918393819184918384a0723040a1a187a087748193819041703171a8918487a184a184a0a08787a575a170a887a391835183a081403175a853a851a8a083a381438184318031 1 8 (187740317091245) box17503_12_gram634 box17503_12_gram635
private theorem box17503_12_gram633_checked : box17503_12_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram631_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram633_run box17503_12_gram633_left_eq box17503_12_gram633_right_eq box17503_12_gram634_checked box17503_12_gram635_checked

def box17503_12_gram631 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram632 box17503_12_gram633
private theorem box17503_12_gram631_checked : box17503_12_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram629_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram631_run box17503_12_gram631_left_eq box17503_12_gram631_right_eq box17503_12_gram632_checked box17503_12_gram633_checked

def box17503_12_gram629 : Tree 11 := .split 0 0x0 1 10 (75534551577465) box17503_12_gram630 box17503_12_gram631
private theorem box17503_12_gram629_checked : box17503_12_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram607_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram629_run box17503_12_gram629_left_eq box17503_12_gram629_right_eq box17503_12_gram630_checked box17503_12_gram631_checked

def box17503_12_gram607 : Tree 11 := .split 0 0x0 8 10 (-25825980293136) box17503_12_gram608 box17503_12_gram629
private theorem box17503_12_gram607_checked : box17503_12_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram599_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram607_run box17503_12_gram607_left_eq box17503_12_gram607_right_eq box17503_12_gram608_checked box17503_12_gram629_checked

def box17503_12_gram599 : Tree 11 := .split 0 0x0 1 8 (151543329000110) box17503_12_gram600 box17503_12_gram607
private theorem box17503_12_gram599_checked : box17503_12_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram597_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram599_run box17503_12_gram599_left_eq box17503_12_gram599_right_eq box17503_12_gram600_checked box17503_12_gram607_checked

def box17503_12_gram597 : Tree 11 := .split 0 0x0 1 10 (50680265935300) box17503_12_gram598 box17503_12_gram599
theorem box17503_12_gram597_checked : box17503_12_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram477_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram597_run box17503_12_gram597_left_eq box17503_12_gram597_right_eq box17503_12_gram598_checked box17503_12_gram599_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
