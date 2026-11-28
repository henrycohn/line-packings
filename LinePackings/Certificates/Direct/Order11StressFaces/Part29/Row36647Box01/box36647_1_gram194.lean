module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_1_gram194_run : box36647_1_gram148_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram148_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram148_right

private def box36647_1_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram148_right 0 0 5 6 (143241407212878) false).map Grid.toRows)
private def box36647_1_gram194_left : Option (Grid 11) := box36647_1_gram194_leftRows.map Grid.ofRows
private theorem box36647_1_gram194_left_eq : splitChild? row36647Orientation.signs box36647_1_gram148_right 0 0 5 6 (143241407212878) false = box36647_1_gram194_left := by decide +kernel

private def box36647_1_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram148_right 0 0 5 6 (143241407212878) true).map Grid.toRows)
private def box36647_1_gram194_right : Option (Grid 11) := box36647_1_gram194_rightRows.map Grid.ofRows
private theorem box36647_1_gram194_right_eq : splitChild? row36647Orientation.signs box36647_1_gram148_right 0 0 5 6 (143241407212878) true = box36647_1_gram194_right := by decide +kernel

private def box36647_1_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram194_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_1_gram195_run0 : Option (Grid 11) := box36647_1_gram195_run0Rows.map Grid.ofRows
private theorem box36647_1_gram195_run0_eq : (box36647_1_gram194_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_1_gram195_run0 := by decide +kernel

private theorem box36647_1_gram195_run : box36647_1_gram194_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_1_gram195_run0 :=
  box36647_1_gram195_run0_eq

private def box36647_1_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram195_run0 0 0 4 5 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram195_left : Option (Grid 11) := box36647_1_gram195_leftRows.map Grid.ofRows
private theorem box36647_1_gram195_left_eq : splitChild? row36647Orientation.signs box36647_1_gram195_run0 0 0 4 5 (65487321938682) false = box36647_1_gram195_left := by decide +kernel

private def box36647_1_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram195_run0 0 0 4 5 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram195_right : Option (Grid 11) := box36647_1_gram195_rightRows.map Grid.ofRows
private theorem box36647_1_gram195_right_eq : splitChild? row36647Orientation.signs box36647_1_gram195_run0 0 0 4 5 (65487321938682) true = box36647_1_gram195_right := by decide +kernel

private def box36647_1_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram195_left.bind (run row36647Orientation.signs 8 0x426554626542425121a661949154645242a6956464524251))).map Grid.toRows)
private def box36647_1_gram196_run0 : Option (Grid 11) := box36647_1_gram196_run0Rows.map Grid.ofRows
private theorem box36647_1_gram196_run0_eq : (box36647_1_gram195_left.bind (run row36647Orientation.signs 8 0x426554626542425121a661949154645242a6956464524251)) = box36647_1_gram196_run0 := by decide +kernel

private def box36647_1_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram196_run0.bind (run row36647Orientation.signs 4 0x4265546265424251))).map Grid.toRows)
private def box36647_1_gram196_run8 : Option (Grid 11) := box36647_1_gram196_run8Rows.map Grid.ofRows
private theorem box36647_1_gram196_run8_eq : (box36647_1_gram196_run0.bind (run row36647Orientation.signs 4 0x4265546265424251)) = box36647_1_gram196_run8 := by decide +kernel

private theorem box36647_1_gram196_run : box36647_1_gram195_left.bind (run row36647Orientation.signs 12 0x426554626542425121a661949154645242a6956464524251) = box36647_1_gram196_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x426554626542425121a661949154645242a6956464524251 box36647_1_gram196_run0_eq (box36647_1_gram196_run8_eq)

def box36647_1_gram196 : Tree 11 := .close 12 0x426554626542425121a661949154645242a6956464524251
private theorem box36647_1_gram196_checked : box36647_1_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram195_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram196_run (by decide +kernel)

private theorem box36647_1_gram197_run : box36647_1_gram195_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram195_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram195_right

private def box36647_1_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram195_right 0 0 4 6 (-117323378788146) false).map Grid.toRows)
private def box36647_1_gram197_left : Option (Grid 11) := box36647_1_gram197_leftRows.map Grid.ofRows
private theorem box36647_1_gram197_left_eq : splitChild? row36647Orientation.signs box36647_1_gram195_right 0 0 4 6 (-117323378788146) false = box36647_1_gram197_left := by decide +kernel

private def box36647_1_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram195_right 0 0 4 6 (-117323378788146) true).map Grid.toRows)
private def box36647_1_gram197_right : Option (Grid 11) := box36647_1_gram197_rightRows.map Grid.ofRows
private theorem box36647_1_gram197_right_eq : splitChild? row36647Orientation.signs box36647_1_gram195_right 0 0 4 6 (-117323378788146) true = box36647_1_gram197_right := by decide +kernel

private def box36647_1_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram197_left.bind (run row36647Orientation.signs 8 0x42656542425121a66194915442a69564))).map Grid.toRows)
private def box36647_1_gram198_run0 : Option (Grid 11) := box36647_1_gram198_run0Rows.map Grid.ofRows
private theorem box36647_1_gram198_run0_eq : (box36647_1_gram197_left.bind (run row36647Orientation.signs 8 0x42656542425121a66194915442a69564)) = box36647_1_gram198_run0 := by decide +kernel

private theorem box36647_1_gram198_run : box36647_1_gram197_left.bind (run row36647Orientation.signs 8 0x42656542425121a66194915442a69564) = box36647_1_gram198_run0 :=
  box36647_1_gram198_run0_eq

def box36647_1_gram198 : Tree 11 := .close 8 0x42656542425121a66194915442a69564
private theorem box36647_1_gram198_checked : box36647_1_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram197_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram198_run (by decide +kernel)

private def box36647_1_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram197_right.bind (run row36647Orientation.signs 4 0x6542425142a6a465))).map Grid.toRows)
private def box36647_1_gram199_run0 : Option (Grid 11) := box36647_1_gram199_run0Rows.map Grid.ofRows
private theorem box36647_1_gram199_run0_eq : (box36647_1_gram197_right.bind (run row36647Orientation.signs 4 0x6542425142a6a465)) = box36647_1_gram199_run0 := by decide +kernel

private theorem box36647_1_gram199_run : box36647_1_gram197_right.bind (run row36647Orientation.signs 4 0x6542425142a6a465) = box36647_1_gram199_run0 :=
  box36647_1_gram199_run0_eq

def box36647_1_gram199 : Tree 11 := .close 4 0x6542425142a6a465
private theorem box36647_1_gram199_checked : box36647_1_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram197_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram199_run (by decide +kernel)

def box36647_1_gram197 : Tree 11 := .split 0 0x0 4 6 (-117323378788146) box36647_1_gram198 box36647_1_gram199
private theorem box36647_1_gram197_checked : box36647_1_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram195_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram197_run box36647_1_gram197_left_eq box36647_1_gram197_right_eq box36647_1_gram198_checked box36647_1_gram199_checked

def box36647_1_gram195 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (65487321938682) box36647_1_gram196 box36647_1_gram197
private theorem box36647_1_gram195_checked : box36647_1_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram194_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram195_run box36647_1_gram195_left_eq box36647_1_gram195_right_eq box36647_1_gram196_checked box36647_1_gram197_checked

private def box36647_1_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram194_right.bind (run row36647Orientation.signs 7 0x615295a64296927621a5a2657652))).map Grid.toRows)
private def box36647_1_gram200_run0 : Option (Grid 11) := box36647_1_gram200_run0Rows.map Grid.ofRows
private theorem box36647_1_gram200_run0_eq : (box36647_1_gram194_right.bind (run row36647Orientation.signs 7 0x615295a64296927621a5a2657652)) = box36647_1_gram200_run0 := by decide +kernel

private theorem box36647_1_gram200_run : box36647_1_gram194_right.bind (run row36647Orientation.signs 7 0x615295a64296927621a5a2657652) = box36647_1_gram200_run0 :=
  box36647_1_gram200_run0_eq

private def box36647_1_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram200_run0 0 0 4 5 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram200_left : Option (Grid 11) := box36647_1_gram200_leftRows.map Grid.ofRows
private theorem box36647_1_gram200_left_eq : splitChild? row36647Orientation.signs box36647_1_gram200_run0 0 0 4 5 (65487321938682) false = box36647_1_gram200_left := by decide +kernel

private def box36647_1_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram200_run0 0 0 4 5 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram200_right : Option (Grid 11) := box36647_1_gram200_rightRows.map Grid.ofRows
private theorem box36647_1_gram200_right_eq : splitChild? row36647Orientation.signs box36647_1_gram200_run0 0 0 4 5 (65487321938682) true = box36647_1_gram200_right := by decide +kernel

private def box36647_1_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram200_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_1_gram201_run0 : Option (Grid 11) := box36647_1_gram201_run0Rows.map Grid.ofRows
private theorem box36647_1_gram201_run0_eq : (box36647_1_gram200_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_1_gram201_run0 := by decide +kernel

private theorem box36647_1_gram201_run : box36647_1_gram200_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_1_gram201_run0 :=
  box36647_1_gram201_run0_eq

private def box36647_1_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram201_run0 0 0 4 6 (-117323378788146) false).map Grid.toRows)
private def box36647_1_gram201_left : Option (Grid 11) := box36647_1_gram201_leftRows.map Grid.ofRows
private theorem box36647_1_gram201_left_eq : splitChild? row36647Orientation.signs box36647_1_gram201_run0 0 0 4 6 (-117323378788146) false = box36647_1_gram201_left := by decide +kernel

private def box36647_1_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram201_run0 0 0 4 6 (-117323378788146) true).map Grid.toRows)
private def box36647_1_gram201_right : Option (Grid 11) := box36647_1_gram201_rightRows.map Grid.ofRows
private theorem box36647_1_gram201_right_eq : splitChild? row36647Orientation.signs box36647_1_gram201_run0 0 0 4 6 (-117323378788146) true = box36647_1_gram201_right := by decide +kernel

private theorem box36647_1_gram202_run : box36647_1_gram201_left.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram201_left :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram201_left

private def box36647_1_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram201_left 0 0 5 6 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram202_left : Option (Grid 11) := box36647_1_gram202_leftRows.map Grid.ofRows
private theorem box36647_1_gram202_left_eq : splitChild? row36647Orientation.signs box36647_1_gram201_left 0 0 5 6 (169159435637610) false = box36647_1_gram202_left := by decide +kernel

private def box36647_1_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram201_left 0 0 5 6 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram202_right : Option (Grid 11) := box36647_1_gram202_rightRows.map Grid.ofRows
private theorem box36647_1_gram202_right_eq : splitChild? row36647Orientation.signs box36647_1_gram201_left 0 0 5 6 (169159435637610) true = box36647_1_gram202_right := by decide +kernel

private def box36647_1_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram202_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265))).map Grid.toRows)
private def box36647_1_gram203_run0 : Option (Grid 11) := box36647_1_gram203_run0Rows.map Grid.ofRows
private theorem box36647_1_gram203_run0_eq : (box36647_1_gram202_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265)) = box36647_1_gram203_run0 := by decide +kernel

private theorem box36647_1_gram203_run : box36647_1_gram202_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265) = box36647_1_gram203_run0 :=
  box36647_1_gram203_run0_eq

def box36647_1_gram203 : Tree 11 := .close 6 0x6542425142a621a5a465a265
private theorem box36647_1_gram203_checked : box36647_1_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram202_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram203_run (by decide +kernel)

private def box36647_1_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram202_right.bind (run row36647Orientation.signs 8 0x42969274726474627642425142977496927621a5a265769474627652))).map Grid.toRows)
private def box36647_1_gram204_run0 : Option (Grid 11) := box36647_1_gram204_run0Rows.map Grid.ofRows
private theorem box36647_1_gram204_run0_eq : (box36647_1_gram202_right.bind (run row36647Orientation.signs 8 0x42969274726474627642425142977496927621a5a265769474627652)) = box36647_1_gram204_run0 := by decide +kernel

private def box36647_1_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram204_run0.bind (run row36647Orientation.signs 6 0x429692747264746276424251))).map Grid.toRows)
private def box36647_1_gram204_run8 : Option (Grid 11) := box36647_1_gram204_run8Rows.map Grid.ofRows
private theorem box36647_1_gram204_run8_eq : (box36647_1_gram204_run0.bind (run row36647Orientation.signs 6 0x429692747264746276424251)) = box36647_1_gram204_run8 := by decide +kernel

private theorem box36647_1_gram204_run : box36647_1_gram202_right.bind (run row36647Orientation.signs 14 0x42969274726474627642425142977496927621a5a265769474627652) = box36647_1_gram204_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x42969274726474627642425142977496927621a5a265769474627652 box36647_1_gram204_run0_eq (box36647_1_gram204_run8_eq)

def box36647_1_gram204 : Tree 11 := .close 14 0x42969274726474627642425142977496927621a5a265769474627652
private theorem box36647_1_gram204_checked : box36647_1_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram202_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram204_run (by decide +kernel)

def box36647_1_gram202 : Tree 11 := .split 0 0x0 5 6 (169159435637610) box36647_1_gram203 box36647_1_gram204
private theorem box36647_1_gram202_checked : box36647_1_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram201_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram202_run box36647_1_gram202_left_eq box36647_1_gram202_right_eq box36647_1_gram203_checked box36647_1_gram204_checked

private def box36647_1_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram201_right.bind (run row36647Orientation.signs 6 0x426565424297927676947462))).map Grid.toRows)
private def box36647_1_gram205_run0 : Option (Grid 11) := box36647_1_gram205_run0Rows.map Grid.ofRows
private theorem box36647_1_gram205_run0_eq : (box36647_1_gram201_right.bind (run row36647Orientation.signs 6 0x426565424297927676947462)) = box36647_1_gram205_run0 := by decide +kernel

private theorem box36647_1_gram205_run : box36647_1_gram201_right.bind (run row36647Orientation.signs 6 0x426565424297927676947462) = box36647_1_gram205_run0 :=
  box36647_1_gram205_run0_eq

def box36647_1_gram205 : Tree 11 := .close 6 0x426565424297927676947462
private theorem box36647_1_gram205_checked : box36647_1_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram201_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram205_run (by decide +kernel)

def box36647_1_gram201 : Tree 11 := .split 1 0x4251 4 6 (-117323378788146) box36647_1_gram202 box36647_1_gram205
private theorem box36647_1_gram201_checked : box36647_1_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram200_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram201_run box36647_1_gram201_left_eq box36647_1_gram201_right_eq box36647_1_gram202_checked box36647_1_gram205_checked

private def box36647_1_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram200_right.bind (run row36647Orientation.signs 3 0x619491544251))).map Grid.toRows)
private def box36647_1_gram206_run0 : Option (Grid 11) := box36647_1_gram206_run0Rows.map Grid.ofRows
private theorem box36647_1_gram206_run0_eq : (box36647_1_gram200_right.bind (run row36647Orientation.signs 3 0x619491544251)) = box36647_1_gram206_run0 := by decide +kernel

private theorem box36647_1_gram206_run : box36647_1_gram200_right.bind (run row36647Orientation.signs 3 0x619491544251) = box36647_1_gram206_run0 :=
  box36647_1_gram206_run0_eq

private def box36647_1_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram206_run0 0 0 4 6 (-117323378788146) false).map Grid.toRows)
private def box36647_1_gram206_left : Option (Grid 11) := box36647_1_gram206_leftRows.map Grid.ofRows
private theorem box36647_1_gram206_left_eq : splitChild? row36647Orientation.signs box36647_1_gram206_run0 0 0 4 6 (-117323378788146) false = box36647_1_gram206_left := by decide +kernel

private def box36647_1_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram206_run0 0 0 4 6 (-117323378788146) true).map Grid.toRows)
private def box36647_1_gram206_right : Option (Grid 11) := box36647_1_gram206_rightRows.map Grid.ofRows
private theorem box36647_1_gram206_right_eq : splitChild? row36647Orientation.signs box36647_1_gram206_run0 0 0 4 6 (-117323378788146) true = box36647_1_gram206_right := by decide +kernel

private def box36647_1_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram206_left.bind (run row36647Orientation.signs 8 0x429692649254956242969254429692a19154a9649564))).map Grid.toRows)
private def box36647_1_gram207_run0 : Option (Grid 11) := box36647_1_gram207_run0Rows.map Grid.ofRows
private theorem box36647_1_gram207_run0_eq : (box36647_1_gram206_left.bind (run row36647Orientation.signs 8 0x429692649254956242969254429692a19154a9649564)) = box36647_1_gram207_run0 := by decide +kernel

private def box36647_1_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram207_run0.bind (run row36647Orientation.signs 3 0x429692649254))).map Grid.toRows)
private def box36647_1_gram207_run8 : Option (Grid 11) := box36647_1_gram207_run8Rows.map Grid.ofRows
private theorem box36647_1_gram207_run8_eq : (box36647_1_gram207_run0.bind (run row36647Orientation.signs 3 0x429692649254)) = box36647_1_gram207_run8 := by decide +kernel

private theorem box36647_1_gram207_run : box36647_1_gram206_left.bind (run row36647Orientation.signs 11 0x429692649254956242969254429692a19154a9649564) = box36647_1_gram207_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x429692649254956242969254429692a19154a9649564 box36647_1_gram207_run0_eq (box36647_1_gram207_run8_eq)

def box36647_1_gram207 : Tree 11 := .close 11 0x429692649254956242969254429692a19154a9649564
private theorem box36647_1_gram207_checked : box36647_1_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram206_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram207_run (by decide +kernel)

private def box36647_1_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram206_right.bind (run row36647Orientation.signs 8 0x72644251429721767694617471547462))).map Grid.toRows)
private def box36647_1_gram208_run0 : Option (Grid 11) := box36647_1_gram208_run0Rows.map Grid.ofRows
private theorem box36647_1_gram208_run0_eq : (box36647_1_gram206_right.bind (run row36647Orientation.signs 8 0x72644251429721767694617471547462)) = box36647_1_gram208_run0 := by decide +kernel

private theorem box36647_1_gram208_run : box36647_1_gram206_right.bind (run row36647Orientation.signs 8 0x72644251429721767694617471547462) = box36647_1_gram208_run0 :=
  box36647_1_gram208_run0_eq

def box36647_1_gram208 : Tree 11 := .close 8 0x72644251429721767694617471547462
private theorem box36647_1_gram208_checked : box36647_1_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram206_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram208_run (by decide +kernel)

def box36647_1_gram206 : Tree 11 := .split 3 0x619491544251 4 6 (-117323378788146) box36647_1_gram207 box36647_1_gram208
private theorem box36647_1_gram206_checked : box36647_1_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram200_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram206_run box36647_1_gram206_left_eq box36647_1_gram206_right_eq box36647_1_gram207_checked box36647_1_gram208_checked

def box36647_1_gram200 : Tree 11 := .split 7 0x615295a64296927621a5a2657652 4 5 (65487321938682) box36647_1_gram201 box36647_1_gram206
private theorem box36647_1_gram200_checked : box36647_1_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram194_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram200_run box36647_1_gram200_left_eq box36647_1_gram200_right_eq box36647_1_gram201_checked box36647_1_gram206_checked

def box36647_1_gram194 : Tree 11 := .split 0 0x0 5 6 (143241407212878) box36647_1_gram195 box36647_1_gram200
theorem box36647_1_gram194_checked : box36647_1_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram148_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram194_run box36647_1_gram194_left_eq box36647_1_gram194_right_eq box36647_1_gram195_checked box36647_1_gram200_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
