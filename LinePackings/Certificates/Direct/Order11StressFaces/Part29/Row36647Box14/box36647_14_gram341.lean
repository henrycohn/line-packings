module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram187_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_14_gram341_run0 : Option (Grid 11) := box36647_14_gram341_run0Rows.map Grid.ofRows
private theorem box36647_14_gram341_run0_eq : (box36647_14_gram187_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_14_gram341_run0 := by decide +kernel

private theorem box36647_14_gram341_run : box36647_14_gram187_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_14_gram341_run0 :=
  box36647_14_gram341_run0_eq

private def box36647_14_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram341_run0 0 0 5 6 (52726045636846) false).map Grid.toRows)
private def box36647_14_gram341_left : Option (Grid 11) := box36647_14_gram341_leftRows.map Grid.ofRows
private theorem box36647_14_gram341_left_eq : splitChild? row36647Orientation.signs box36647_14_gram341_run0 0 0 5 6 (52726045636846) false = box36647_14_gram341_left := by decide +kernel

private def box36647_14_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram341_run0 0 0 5 6 (52726045636846) true).map Grid.toRows)
private def box36647_14_gram341_right : Option (Grid 11) := box36647_14_gram341_rightRows.map Grid.ofRows
private theorem box36647_14_gram341_right_eq : splitChild? row36647Orientation.signs box36647_14_gram341_run0 0 0 5 6 (52726045636846) true = box36647_14_gram341_right := by decide +kernel

private def box36647_14_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram341_left.bind (run row36647Orientation.signs 8 0x65416154546164516194915454616194915465a261a5a2659564))).map Grid.toRows)
private def box36647_14_gram342_run0 : Option (Grid 11) := box36647_14_gram342_run0Rows.map Grid.ofRows
private theorem box36647_14_gram342_run0_eq : (box36647_14_gram341_left.bind (run row36647Orientation.signs 8 0x65416154546164516194915454616194915465a261a5a2659564)) = box36647_14_gram342_run0 := by decide +kernel

private def box36647_14_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram342_run0.bind (run row36647Orientation.signs 5 0x65416154546164516194))).map Grid.toRows)
private def box36647_14_gram342_run8 : Option (Grid 11) := box36647_14_gram342_run8Rows.map Grid.ofRows
private theorem box36647_14_gram342_run8_eq : (box36647_14_gram342_run0.bind (run row36647Orientation.signs 5 0x65416154546164516194)) = box36647_14_gram342_run8 := by decide +kernel

private theorem box36647_14_gram342_run : box36647_14_gram341_left.bind (run row36647Orientation.signs 13 0x65416154546164516194915454616194915465a261a5a2659564) = box36647_14_gram342_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x65416154546164516194915454616194915465a261a5a2659564 box36647_14_gram342_run0_eq (box36647_14_gram342_run8_eq)

def box36647_14_gram342 : Tree 11 := .close 13 0x65416154546164516194915454616194915465a261a5a2659564
private theorem box36647_14_gram342_checked : box36647_14_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram341_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram342_run (by decide +kernel)

private def box36647_14_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram341_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram343_run0 : Option (Grid 11) := box36647_14_gram343_run0Rows.map Grid.ofRows
private theorem box36647_14_gram343_run0_eq : (box36647_14_gram341_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram343_run0 := by decide +kernel

private theorem box36647_14_gram343_run : box36647_14_gram341_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram343_run0 :=
  box36647_14_gram343_run0_eq

private def box36647_14_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram343_run0 0 0 4 5 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram343_left : Option (Grid 11) := box36647_14_gram343_leftRows.map Grid.ofRows
private theorem box36647_14_gram343_left_eq : splitChild? row36647Orientation.signs box36647_14_gram343_run0 0 0 4 5 (77382656350752) false = box36647_14_gram343_left := by decide +kernel

private def box36647_14_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram343_run0 0 0 4 5 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram343_right : Option (Grid 11) := box36647_14_gram343_rightRows.map Grid.ofRows
private theorem box36647_14_gram343_right_eq : splitChild? row36647Orientation.signs box36647_14_gram343_run0 0 0 4 5 (77382656350752) true = box36647_14_gram343_right := by decide +kernel

private def box36647_14_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram343_left.bind (run row36647Orientation.signs 8 0x5462426564526542425121a6a26561526542425121a661949154615221a6619495649154))).map Grid.toRows)
private def box36647_14_gram344_run0 : Option (Grid 11) := box36647_14_gram344_run0Rows.map Grid.ofRows
private theorem box36647_14_gram344_run0_eq : (box36647_14_gram343_left.bind (run row36647Orientation.signs 8 0x5462426564526542425121a6a26561526542425121a661949154615221a6619495649154)) = box36647_14_gram344_run0 := by decide +kernel

private def box36647_14_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram344_run0.bind (run row36647Orientation.signs 8 0x5462426564526542425121a6a265615265424251))).map Grid.toRows)
private def box36647_14_gram344_run8 : Option (Grid 11) := box36647_14_gram344_run8Rows.map Grid.ofRows
private theorem box36647_14_gram344_run8_eq : (box36647_14_gram344_run0.bind (run row36647Orientation.signs 8 0x5462426564526542425121a6a265615265424251)) = box36647_14_gram344_run8 := by decide +kernel

private def box36647_14_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram344_run8.bind (run row36647Orientation.signs 2 0x54624265))).map Grid.toRows)
private def box36647_14_gram344_run16 : Option (Grid 11) := box36647_14_gram344_run16Rows.map Grid.ofRows
private theorem box36647_14_gram344_run16_eq : (box36647_14_gram344_run8.bind (run row36647Orientation.signs 2 0x54624265)) = box36647_14_gram344_run16 := by decide +kernel

private theorem box36647_14_gram344_run : box36647_14_gram343_left.bind (run row36647Orientation.signs 18 0x5462426564526542425121a6a26561526542425121a661949154615221a6619495649154) = box36647_14_gram344_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x5462426564526542425121a6a26561526542425121a661949154615221a6619495649154 box36647_14_gram344_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x5462426564526542425121a6a265615265424251 box36647_14_gram344_run8_eq (box36647_14_gram344_run16_eq))

def box36647_14_gram344 : Tree 11 := .close 18 0x5462426564526542425121a6a26561526542425121a661949154615221a6619495649154
private theorem box36647_14_gram344_checked : box36647_14_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram343_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram344_run (by decide +kernel)

private def box36647_14_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram343_right.bind (run row36647Orientation.signs 8 0x425121a6615221a66194915442a69564a451))).map Grid.toRows)
private def box36647_14_gram345_run0 : Option (Grid 11) := box36647_14_gram345_run0Rows.map Grid.ofRows
private theorem box36647_14_gram345_run0_eq : (box36647_14_gram343_right.bind (run row36647Orientation.signs 8 0x425121a6615221a66194915442a69564a451)) = box36647_14_gram345_run0 := by decide +kernel

private def box36647_14_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram345_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram345_run8 : Option (Grid 11) := box36647_14_gram345_run8Rows.map Grid.ofRows
private theorem box36647_14_gram345_run8_eq : (box36647_14_gram345_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram345_run8 := by decide +kernel

private theorem box36647_14_gram345_run : box36647_14_gram343_right.bind (run row36647Orientation.signs 9 0x425121a6615221a66194915442a69564a451) = box36647_14_gram345_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x425121a6615221a66194915442a69564a451 box36647_14_gram345_run0_eq (box36647_14_gram345_run8_eq)

private def box36647_14_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram345_run8 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram345_left : Option (Grid 11) := box36647_14_gram345_leftRows.map Grid.ofRows
private theorem box36647_14_gram345_left_eq : splitChild? row36647Orientation.signs box36647_14_gram345_run8 0 0 4 6 (-126695877778564) false = box36647_14_gram345_left := by decide +kernel

private def box36647_14_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram345_run8 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram345_right : Option (Grid 11) := box36647_14_gram345_rightRows.map Grid.ofRows
private theorem box36647_14_gram345_right_eq : splitChild? row36647Orientation.signs box36647_14_gram345_run8 0 0 4 6 (-126695877778564) true = box36647_14_gram345_right := by decide +kernel

private def box36647_14_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram345_left.bind (run row36647Orientation.signs 8 0x64526542425121a642656194915442a69564))).map Grid.toRows)
private def box36647_14_gram346_run0 : Option (Grid 11) := box36647_14_gram346_run0Rows.map Grid.ofRows
private theorem box36647_14_gram346_run0_eq : (box36647_14_gram345_left.bind (run row36647Orientation.signs 8 0x64526542425121a642656194915442a69564)) = box36647_14_gram346_run0 := by decide +kernel

private def box36647_14_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram346_run0.bind (run row36647Orientation.signs 1 0x6452))).map Grid.toRows)
private def box36647_14_gram346_run8 : Option (Grid 11) := box36647_14_gram346_run8Rows.map Grid.ofRows
private theorem box36647_14_gram346_run8_eq : (box36647_14_gram346_run0.bind (run row36647Orientation.signs 1 0x6452)) = box36647_14_gram346_run8 := by decide +kernel

private theorem box36647_14_gram346_run : box36647_14_gram345_left.bind (run row36647Orientation.signs 9 0x64526542425121a642656194915442a69564) = box36647_14_gram346_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x64526542425121a642656194915442a69564 box36647_14_gram346_run0_eq (box36647_14_gram346_run8_eq)

def box36647_14_gram346 : Tree 11 := .close 9 0x64526542425121a642656194915442a69564
private theorem box36647_14_gram346_checked : box36647_14_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram345_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram346_run (by decide +kernel)

private def box36647_14_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram345_right.bind (run row36647Orientation.signs 7 0x6542425142a621a6a46561946542))).map Grid.toRows)
private def box36647_14_gram347_run0 : Option (Grid 11) := box36647_14_gram347_run0Rows.map Grid.ofRows
private theorem box36647_14_gram347_run0_eq : (box36647_14_gram345_right.bind (run row36647Orientation.signs 7 0x6542425142a621a6a46561946542)) = box36647_14_gram347_run0 := by decide +kernel

private theorem box36647_14_gram347_run : box36647_14_gram345_right.bind (run row36647Orientation.signs 7 0x6542425142a621a6a46561946542) = box36647_14_gram347_run0 :=
  box36647_14_gram347_run0_eq

def box36647_14_gram347 : Tree 11 := .close 7 0x6542425142a621a6a46561946542
private theorem box36647_14_gram347_checked : box36647_14_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram345_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram347_run (by decide +kernel)

def box36647_14_gram345 : Tree 11 := .split 9 0x425121a6615221a66194915442a69564a451 4 6 (-126695877778564) box36647_14_gram346 box36647_14_gram347
private theorem box36647_14_gram345_checked : box36647_14_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram343_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram345_run box36647_14_gram345_left_eq box36647_14_gram345_right_eq box36647_14_gram346_checked box36647_14_gram347_checked

def box36647_14_gram343 : Tree 11 := .split 1 0xa265 4 5 (77382656350752) box36647_14_gram344 box36647_14_gram345
private theorem box36647_14_gram343_checked : box36647_14_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram341_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram343_run box36647_14_gram343_left_eq box36647_14_gram343_right_eq box36647_14_gram344_checked box36647_14_gram345_checked

def box36647_14_gram341 : Tree 11 := .split 2 0x42a69564 5 6 (52726045636846) box36647_14_gram342 box36647_14_gram343
theorem box36647_14_gram341_checked : box36647_14_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram187_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram341_run box36647_14_gram341_left_eq box36647_14_gram341_right_eq box36647_14_gram342_checked box36647_14_gram343_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
