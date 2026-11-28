module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.Bounds

/-! # Gram checks for row 5620 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_8_gram4_run : box5620_8_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_8_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_8_gram3_left

private def box5620_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram3_left 0 0 1 9 (64666156701617) false).map Grid.toRows)
private def box5620_8_gram4_left : Option (Grid 12) := box5620_8_gram4_leftRows.map Grid.ofRows
private theorem box5620_8_gram4_left_eq : splitChild? row5620Orientation.signs box5620_8_gram3_left 0 0 1 9 (64666156701617) false = box5620_8_gram4_left := by decide +kernel

private def box5620_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram3_left 0 0 1 9 (64666156701617) true).map Grid.toRows)
private def box5620_8_gram4_right : Option (Grid 12) := box5620_8_gram4_rightRows.map Grid.ofRows
private theorem box5620_8_gram4_right_eq : splitChild? row5620Orientation.signs box5620_8_gram3_left 0 0 1 9 (64666156701617) true = box5620_8_gram4_right := by decide +kernel

private theorem box5620_8_gram5_run : box5620_8_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_8_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_8_gram4_left

private def box5620_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram4_left 0 0 3 9 (-167719813483758) false).map Grid.toRows)
private def box5620_8_gram5_left : Option (Grid 12) := box5620_8_gram5_leftRows.map Grid.ofRows
private theorem box5620_8_gram5_left_eq : splitChild? row5620Orientation.signs box5620_8_gram4_left 0 0 3 9 (-167719813483758) false = box5620_8_gram5_left := by decide +kernel

private def box5620_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram4_left 0 0 3 9 (-167719813483758) true).map Grid.toRows)
private def box5620_8_gram5_right : Option (Grid 12) := box5620_8_gram5_rightRows.map Grid.ofRows
private theorem box5620_8_gram5_right_eq : splitChild? row5620Orientation.signs box5620_8_gram4_left 0 0 3 9 (-167719813483758) true = box5620_8_gram5_right := by decide +kernel

private def box5620_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram5_left.bind (run row5620Orientation.signs 1 0x7263))).map Grid.toRows)
private def box5620_8_gram6_run0 : Option (Grid 12) := box5620_8_gram6_run0Rows.map Grid.ofRows
private theorem box5620_8_gram6_run0_eq : (box5620_8_gram5_left.bind (run row5620Orientation.signs 1 0x7263)) = box5620_8_gram6_run0 := by decide +kernel

private theorem box5620_8_gram6_run : box5620_8_gram5_left.bind (run row5620Orientation.signs 1 0x7263) = box5620_8_gram6_run0 :=
  box5620_8_gram6_run0_eq

private def box5620_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram6_run0 0 0 7 9 (-184002584813056) false).map Grid.toRows)
private def box5620_8_gram6_left : Option (Grid 12) := box5620_8_gram6_leftRows.map Grid.ofRows
private theorem box5620_8_gram6_left_eq : splitChild? row5620Orientation.signs box5620_8_gram6_run0 0 0 7 9 (-184002584813056) false = box5620_8_gram6_left := by decide +kernel

private def box5620_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram6_run0 0 0 7 9 (-184002584813056) true).map Grid.toRows)
private def box5620_8_gram6_right : Option (Grid 12) := box5620_8_gram6_rightRows.map Grid.ofRows
private theorem box5620_8_gram6_right_eq : splitChild? row5620Orientation.signs box5620_8_gram6_run0 0 0 7 9 (-184002584813056) true = box5620_8_gram6_right := by decide +kernel

private def box5620_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram6_left.bind (run row5620Orientation.signs 1 0x76a9))).map Grid.toRows)
private def box5620_8_gram7_run0 : Option (Grid 12) := box5620_8_gram7_run0Rows.map Grid.ofRows
private theorem box5620_8_gram7_run0_eq : (box5620_8_gram6_left.bind (run row5620Orientation.signs 1 0x76a9)) = box5620_8_gram7_run0 := by decide +kernel

private theorem box5620_8_gram7_run : box5620_8_gram6_left.bind (run row5620Orientation.signs 1 0x76a9) = box5620_8_gram7_run0 :=
  box5620_8_gram7_run0_eq

private def box5620_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram7_run0 0 0 3 9 (-187416309892333) false).map Grid.toRows)
private def box5620_8_gram7_left : Option (Grid 12) := box5620_8_gram7_leftRows.map Grid.ofRows
private theorem box5620_8_gram7_left_eq : splitChild? row5620Orientation.signs box5620_8_gram7_run0 0 0 3 9 (-187416309892333) false = box5620_8_gram7_left := by decide +kernel

private def box5620_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram7_run0 0 0 3 9 (-187416309892333) true).map Grid.toRows)
private def box5620_8_gram7_right : Option (Grid 12) := box5620_8_gram7_rightRows.map Grid.ofRows
private theorem box5620_8_gram7_right_eq : splitChild? row5620Orientation.signs box5620_8_gram7_run0 0 0 3 9 (-187416309892333) true = box5620_8_gram7_right := by decide +kernel

private def box5620_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram7_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_8_gram8_run0 : Option (Grid 12) := box5620_8_gram8_run0Rows.map Grid.ofRows
private theorem box5620_8_gram8_run0_eq : (box5620_8_gram7_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_8_gram8_run0 := by decide +kernel

private theorem box5620_8_gram8_run : box5620_8_gram7_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_8_gram8_run0 :=
  box5620_8_gram8_run0_eq

def box5620_8_gram8 : Tree 12 := .close 1 0x9031
private theorem box5620_8_gram8_checked : box5620_8_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram8_run (by decide +kernel)

private def box5620_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram7_right.bind (run row5620Orientation.signs 8 0x617371439043403174a9a176a4934391a1937163a697a39776939063))).map Grid.toRows)
private def box5620_8_gram9_run0 : Option (Grid 12) := box5620_8_gram9_run0Rows.map Grid.ofRows
private theorem box5620_8_gram9_run0_eq : (box5620_8_gram7_right.bind (run row5620Orientation.signs 8 0x617371439043403174a9a176a4934391a1937163a697a39776939063)) = box5620_8_gram9_run0 := by decide +kernel

private def box5620_8_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram9_run0.bind (run row5620Orientation.signs 6 0x617371439043403174a9a176))).map Grid.toRows)
private def box5620_8_gram9_run8 : Option (Grid 12) := box5620_8_gram9_run8Rows.map Grid.ofRows
private theorem box5620_8_gram9_run8_eq : (box5620_8_gram9_run0.bind (run row5620Orientation.signs 6 0x617371439043403174a9a176)) = box5620_8_gram9_run8 := by decide +kernel

private theorem box5620_8_gram9_run : box5620_8_gram7_right.bind (run row5620Orientation.signs 14 0x617371439043403174a9a176a4934391a1937163a697a39776939063) = box5620_8_gram9_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x617371439043403174a9a176a4934391a1937163a697a39776939063 box5620_8_gram9_run0_eq (box5620_8_gram9_run8_eq)

private def box5620_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram9_run8 0 0 1 9 (40554839607626) false).map Grid.toRows)
private def box5620_8_gram9_left : Option (Grid 12) := box5620_8_gram9_leftRows.map Grid.ofRows
private theorem box5620_8_gram9_left_eq : splitChild? row5620Orientation.signs box5620_8_gram9_run8 0 0 1 9 (40554839607626) false = box5620_8_gram9_left := by decide +kernel

private def box5620_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram9_run8 0 0 1 9 (40554839607626) true).map Grid.toRows)
private def box5620_8_gram9_right : Option (Grid 12) := box5620_8_gram9_rightRows.map Grid.ofRows
private theorem box5620_8_gram9_right_eq : splitChild? row5620Orientation.signs box5620_8_gram9_run8 0 0 1 9 (40554839607626) true = box5620_8_gram9_right := by decide +kernel

private def box5620_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram9_left.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a2a291926172612190))).map Grid.toRows)
private def box5620_8_gram10_run0 : Option (Grid 12) := box5620_8_gram10_run0Rows.map Grid.ofRows
private theorem box5620_8_gram10_run0_eq : (box5620_8_gram9_left.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a2a291926172612190)) = box5620_8_gram10_run0 := by decide +kernel

private def box5620_8_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram10_run0.bind (run row5620Orientation.signs 1 0x9372))).map Grid.toRows)
private def box5620_8_gram10_run8 : Option (Grid 12) := box5620_8_gram10_run8Rows.map Grid.ofRows
private theorem box5620_8_gram10_run8_eq : (box5620_8_gram10_run0.bind (run row5620Orientation.signs 1 0x9372)) = box5620_8_gram10_run8 := by decide +kernel

private theorem box5620_8_gram10_run : box5620_8_gram9_left.bind (run row5620Orientation.signs 9 0x9372321072a9a29595a2a291926172612190) = box5620_8_gram10_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x9372321072a9a29595a2a291926172612190 box5620_8_gram10_run0_eq (box5620_8_gram10_run8_eq)

def box5620_8_gram10 : Tree 12 := .close 9 0x9372321072a9a29595a2a291926172612190
private theorem box5620_8_gram10_checked : box5620_8_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram10_run (by decide +kernel)

private def box5620_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram9_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_8_gram11_run0 : Option (Grid 12) := box5620_8_gram11_run0Rows.map Grid.ofRows
private theorem box5620_8_gram11_run0_eq : (box5620_8_gram9_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_8_gram11_run0 := by decide +kernel

private theorem box5620_8_gram11_run : box5620_8_gram9_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_8_gram11_run0 :=
  box5620_8_gram11_run0_eq

def box5620_8_gram11 : Tree 12 := .close 1 0x9031
private theorem box5620_8_gram11_checked : box5620_8_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram11_run (by decide +kernel)

def box5620_8_gram9 : Tree 12 := .split 14 0x617371439043403174a9a176a4934391a1937163a697a39776939063 1 9 (40554839607626) box5620_8_gram10 box5620_8_gram11
private theorem box5620_8_gram9_checked : box5620_8_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram9_run box5620_8_gram9_left_eq box5620_8_gram9_right_eq box5620_8_gram10_checked box5620_8_gram11_checked

def box5620_8_gram7 : Tree 12 := .split 1 0x76a9 3 9 (-187416309892333) box5620_8_gram8 box5620_8_gram9
private theorem box5620_8_gram7_checked : box5620_8_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram7_run box5620_8_gram7_left_eq box5620_8_gram7_right_eq box5620_8_gram8_checked box5620_8_gram9_checked

private theorem box5620_8_gram12_run : box5620_8_gram6_right.bind (run row5620Orientation.signs 0 0x0) = box5620_8_gram6_right :=
  run_from_zero row5620Orientation.signs 0 box5620_8_gram6_right

private def box5620_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram6_right 0 0 3 9 (-187416309892333) false).map Grid.toRows)
private def box5620_8_gram12_left : Option (Grid 12) := box5620_8_gram12_leftRows.map Grid.ofRows
private theorem box5620_8_gram12_left_eq : splitChild? row5620Orientation.signs box5620_8_gram6_right 0 0 3 9 (-187416309892333) false = box5620_8_gram12_left := by decide +kernel

private def box5620_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram6_right 0 0 3 9 (-187416309892333) true).map Grid.toRows)
private def box5620_8_gram12_right : Option (Grid 12) := box5620_8_gram12_rightRows.map Grid.ofRows
private theorem box5620_8_gram12_right_eq : splitChild? row5620Orientation.signs box5620_8_gram6_right 0 0 3 9 (-187416309892333) true = box5620_8_gram12_right := by decide +kernel

private def box5620_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram12_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_8_gram13_run0 : Option (Grid 12) := box5620_8_gram13_run0Rows.map Grid.ofRows
private theorem box5620_8_gram13_run0_eq : (box5620_8_gram12_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_8_gram13_run0 := by decide +kernel

private theorem box5620_8_gram13_run : box5620_8_gram12_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_8_gram13_run0 :=
  box5620_8_gram13_run0_eq

def box5620_8_gram13 : Tree 12 := .close 1 0x9031
private theorem box5620_8_gram13_checked : box5620_8_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram13_run (by decide +kernel)

private def box5620_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram12_right.bind (run row5620Orientation.signs 8 0x32102190904340314391a176a19391737163a697a39776939063))).map Grid.toRows)
private def box5620_8_gram14_run0 : Option (Grid 12) := box5620_8_gram14_run0Rows.map Grid.ofRows
private theorem box5620_8_gram14_run0_eq : (box5620_8_gram12_right.bind (run row5620Orientation.signs 8 0x32102190904340314391a176a19391737163a697a39776939063)) = box5620_8_gram14_run0 := by decide +kernel

private def box5620_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram14_run0.bind (run row5620Orientation.signs 5 0x32102190904340314391))).map Grid.toRows)
private def box5620_8_gram14_run8 : Option (Grid 12) := box5620_8_gram14_run8Rows.map Grid.ofRows
private theorem box5620_8_gram14_run8_eq : (box5620_8_gram14_run0.bind (run row5620Orientation.signs 5 0x32102190904340314391)) = box5620_8_gram14_run8 := by decide +kernel

private theorem box5620_8_gram14_run : box5620_8_gram12_right.bind (run row5620Orientation.signs 13 0x32102190904340314391a176a19391737163a697a39776939063) = box5620_8_gram14_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x32102190904340314391a176a19391737163a697a39776939063 box5620_8_gram14_run0_eq (box5620_8_gram14_run8_eq)

private def box5620_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram14_run8 0 0 1 9 (39582244489954) false).map Grid.toRows)
private def box5620_8_gram14_left : Option (Grid 12) := box5620_8_gram14_leftRows.map Grid.ofRows
private theorem box5620_8_gram14_left_eq : splitChild? row5620Orientation.signs box5620_8_gram14_run8 0 0 1 9 (39582244489954) false = box5620_8_gram14_left := by decide +kernel

private def box5620_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram14_run8 0 0 1 9 (39582244489954) true).map Grid.toRows)
private def box5620_8_gram14_right : Option (Grid 12) := box5620_8_gram14_rightRows.map Grid.ofRows
private theorem box5620_8_gram14_right_eq : splitChild? row5620Orientation.signs box5620_8_gram14_run8 0 0 1 9 (39582244489954) true = box5620_8_gram14_right := by decide +kernel

private def box5620_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram14_left.bind (run row5620Orientation.signs 8 0x90439372321072a932a9a295729395a2a291926132612190))).map Grid.toRows)
private def box5620_8_gram15_run0 : Option (Grid 12) := box5620_8_gram15_run0Rows.map Grid.ofRows
private theorem box5620_8_gram15_run0_eq : (box5620_8_gram14_left.bind (run row5620Orientation.signs 8 0x90439372321072a932a9a295729395a2a291926132612190)) = box5620_8_gram15_run0 := by decide +kernel

private def box5620_8_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram15_run0.bind (run row5620Orientation.signs 4 0x90439372321072a9))).map Grid.toRows)
private def box5620_8_gram15_run8 : Option (Grid 12) := box5620_8_gram15_run8Rows.map Grid.ofRows
private theorem box5620_8_gram15_run8_eq : (box5620_8_gram15_run0.bind (run row5620Orientation.signs 4 0x90439372321072a9)) = box5620_8_gram15_run8 := by decide +kernel

private theorem box5620_8_gram15_run : box5620_8_gram14_left.bind (run row5620Orientation.signs 12 0x90439372321072a932a9a295729395a2a291926132612190) = box5620_8_gram15_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x90439372321072a932a9a295729395a2a291926132612190 box5620_8_gram15_run0_eq (box5620_8_gram15_run8_eq)

def box5620_8_gram15 : Tree 12 := .close 12 0x90439372321072a932a9a295729395a2a291926132612190
private theorem box5620_8_gram15_checked : box5620_8_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram15_run (by decide +kernel)

private def box5620_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram14_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_8_gram16_run0 : Option (Grid 12) := box5620_8_gram16_run0Rows.map Grid.ofRows
private theorem box5620_8_gram16_run0_eq : (box5620_8_gram14_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_8_gram16_run0 := by decide +kernel

private theorem box5620_8_gram16_run : box5620_8_gram14_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_8_gram16_run0 :=
  box5620_8_gram16_run0_eq

def box5620_8_gram16 : Tree 12 := .close 1 0x9031
private theorem box5620_8_gram16_checked : box5620_8_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram16_run (by decide +kernel)

def box5620_8_gram14 : Tree 12 := .split 13 0x32102190904340314391a176a19391737163a697a39776939063 1 9 (39582244489954) box5620_8_gram15 box5620_8_gram16
private theorem box5620_8_gram14_checked : box5620_8_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram14_run box5620_8_gram14_left_eq box5620_8_gram14_right_eq box5620_8_gram15_checked box5620_8_gram16_checked

def box5620_8_gram12 : Tree 12 := .split 0 0x0 3 9 (-187416309892333) box5620_8_gram13 box5620_8_gram14
private theorem box5620_8_gram12_checked : box5620_8_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram12_run box5620_8_gram12_left_eq box5620_8_gram12_right_eq box5620_8_gram13_checked box5620_8_gram14_checked

def box5620_8_gram6 : Tree 12 := .split 1 0x7263 7 9 (-184002584813056) box5620_8_gram7 box5620_8_gram12
private theorem box5620_8_gram6_checked : box5620_8_gram6.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram6_run box5620_8_gram6_left_eq box5620_8_gram6_right_eq box5620_8_gram7_checked box5620_8_gram12_checked

private def box5620_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram5_right.bind (run row5620Orientation.signs 3 0x726376939063))).map Grid.toRows)
private def box5620_8_gram17_run0 : Option (Grid 12) := box5620_8_gram17_run0Rows.map Grid.ofRows
private theorem box5620_8_gram17_run0_eq : (box5620_8_gram5_right.bind (run row5620Orientation.signs 3 0x726376939063)) = box5620_8_gram17_run0 := by decide +kernel

private theorem box5620_8_gram17_run : box5620_8_gram5_right.bind (run row5620Orientation.signs 3 0x726376939063) = box5620_8_gram17_run0 :=
  box5620_8_gram17_run0_eq

private def box5620_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram17_run0 0 0 7 9 (-184002584813056) false).map Grid.toRows)
private def box5620_8_gram17_left : Option (Grid 12) := box5620_8_gram17_leftRows.map Grid.ofRows
private theorem box5620_8_gram17_left_eq : splitChild? row5620Orientation.signs box5620_8_gram17_run0 0 0 7 9 (-184002584813056) false = box5620_8_gram17_left := by decide +kernel

private def box5620_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram17_run0 0 0 7 9 (-184002584813056) true).map Grid.toRows)
private def box5620_8_gram17_right : Option (Grid 12) := box5620_8_gram17_rightRows.map Grid.ofRows
private theorem box5620_8_gram17_right_eq : splitChild? row5620Orientation.signs box5620_8_gram17_run0 0 0 7 9 (-184002584813056) true = box5620_8_gram17_right := by decide +kernel

private def box5620_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram17_left.bind (run row5620Orientation.signs 2 0xa873a397))).map Grid.toRows)
private def box5620_8_gram18_run0 : Option (Grid 12) := box5620_8_gram18_run0Rows.map Grid.ofRows
private theorem box5620_8_gram18_run0_eq : (box5620_8_gram17_left.bind (run row5620Orientation.signs 2 0xa873a397)) = box5620_8_gram18_run0 := by decide +kernel

private theorem box5620_8_gram18_run : box5620_8_gram17_left.bind (run row5620Orientation.signs 2 0xa873a397) = box5620_8_gram18_run0 :=
  box5620_8_gram18_run0_eq

private def box5620_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram18_run0 0 0 1 9 (43448595549854) false).map Grid.toRows)
private def box5620_8_gram18_left : Option (Grid 12) := box5620_8_gram18_leftRows.map Grid.ofRows
private theorem box5620_8_gram18_left_eq : splitChild? row5620Orientation.signs box5620_8_gram18_run0 0 0 1 9 (43448595549854) false = box5620_8_gram18_left := by decide +kernel

private def box5620_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram18_run0 0 0 1 9 (43448595549854) true).map Grid.toRows)
private def box5620_8_gram18_right : Option (Grid 12) := box5620_8_gram18_rightRows.map Grid.ofRows
private theorem box5620_8_gram18_right_eq : splitChild? row5620Orientation.signs box5620_8_gram18_run0 0 0 1 9 (43448595549854) true = box5620_8_gram18_right := by decide +kernel

private def box5620_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram18_left.bind (run row5620Orientation.signs 4 0x4031a19443919261))).map Grid.toRows)
private def box5620_8_gram19_run0 : Option (Grid 12) := box5620_8_gram19_run0Rows.map Grid.ofRows
private theorem box5620_8_gram19_run0_eq : (box5620_8_gram18_left.bind (run row5620Orientation.signs 4 0x4031a19443919261)) = box5620_8_gram19_run0 := by decide +kernel

private theorem box5620_8_gram19_run : box5620_8_gram18_left.bind (run row5620Orientation.signs 4 0x4031a19443919261) = box5620_8_gram19_run0 :=
  box5620_8_gram19_run0_eq

private def box5620_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram19_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5620_8_gram19_left : Option (Grid 12) := box5620_8_gram19_leftRows.map Grid.ofRows
private theorem box5620_8_gram19_left_eq : splitChild? row5620Orientation.signs box5620_8_gram19_run0 0 0 3 9 (-148023317075183) false = box5620_8_gram19_left := by decide +kernel

private def box5620_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram19_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5620_8_gram19_right : Option (Grid 12) := box5620_8_gram19_rightRows.map Grid.ofRows
private theorem box5620_8_gram19_right_eq : splitChild? row5620Orientation.signs box5620_8_gram19_run0 0 0 3 9 (-148023317075183) true = box5620_8_gram19_right := by decide +kernel

private def box5620_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram19_left.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a292613261952121905120321051a9a295a293906395a25062a132603292613261952121905120321051a95062a132603292612190a293a1939063))).map Grid.toRows)
private def box5620_8_gram20_run0 : Option (Grid 12) := box5620_8_gram20_run0Rows.map Grid.ofRows
private theorem box5620_8_gram20_run0_eq : (box5620_8_gram19_left.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a292613261952121905120321051a9a295a293906395a25062a132603292613261952121905120321051a95062a132603292612190a293a1939063)) = box5620_8_gram20_run0 := by decide +kernel

private def box5620_8_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram20_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a292613261952121905120321051a9a295a293906395a25062a132603292613261952121905120321051a9))).map Grid.toRows)
private def box5620_8_gram20_run8 : Option (Grid 12) := box5620_8_gram20_run8Rows.map Grid.ofRows
private theorem box5620_8_gram20_run8_eq : (box5620_8_gram20_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a292613261952121905120321051a9a295a293906395a25062a132603292613261952121905120321051a9)) = box5620_8_gram20_run8 := by decide +kernel

private def box5620_8_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram20_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a292613261952121905120321051a9a295a293906395a25062a132))).map Grid.toRows)
private def box5620_8_gram20_run16 : Option (Grid 12) := box5620_8_gram20_run16Rows.map Grid.ofRows
private theorem box5620_8_gram20_run16_eq : (box5620_8_gram20_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a292613261952121905120321051a9a295a293906395a25062a132)) = box5620_8_gram20_run16 := by decide +kernel

private def box5620_8_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram20_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a292613261952121905120))).map Grid.toRows)
private def box5620_8_gram20_run24 : Option (Grid 12) := box5620_8_gram20_run24Rows.map Grid.ofRows
private theorem box5620_8_gram20_run24_eq : (box5620_8_gram20_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a292613261952121905120)) = box5620_8_gram20_run24 := by decide +kernel

private def box5620_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram20_run24.bind (run row5620Orientation.signs 3 0x72a992a5a295))).map Grid.toRows)
private def box5620_8_gram20_run32 : Option (Grid 12) := box5620_8_gram20_run32Rows.map Grid.ofRows
private theorem box5620_8_gram20_run32_eq : (box5620_8_gram20_run24.bind (run row5620Orientation.signs 3 0x72a992a5a295)) = box5620_8_gram20_run32 := by decide +kernel

private theorem box5620_8_gram20_run : box5620_8_gram19_left.bind (run row5620Orientation.signs 35 0x72a992a5a295a293729395a292613261952121905120321051a9a295a293906395a25062a132603292613261952121905120321051a95062a132603292612190a293a1939063) = box5620_8_gram20_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x72a992a5a295a293729395a292613261952121905120321051a9a295a293906395a25062a132603292613261952121905120321051a95062a132603292612190a293a1939063 box5620_8_gram20_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x72a992a5a295a293729395a292613261952121905120321051a9a295a293906395a25062a132603292613261952121905120321051a9 box5620_8_gram20_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x72a992a5a295a293729395a292613261952121905120321051a9a295a293906395a25062a132 box5620_8_gram20_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x72a992a5a295a293729395a292613261952121905120 box5620_8_gram20_run24_eq (box5620_8_gram20_run32_eq))))

def box5620_8_gram20 : Tree 12 := .close 35 0x72a992a5a295a293729395a292613261952121905120321051a9a295a293906395a25062a132603292613261952121905120321051a95062a132603292612190a293a1939063
private theorem box5620_8_gram20_checked : box5620_8_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram20_run (by decide +kernel)

private def box5620_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram19_right.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062a8326032a891a49132919261904140319521652150214230213051204310321051a98396a295814395a26592816250629832a1326032329192614031429021304310a3973296a2938293a19340919031))).map Grid.toRows)
private def box5620_8_gram21_run0 : Option (Grid 12) := box5620_8_gram21_run0Rows.map Grid.ofRows
private theorem box5620_8_gram21_run0_eq : (box5620_8_gram19_right.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062a8326032a891a49132919261904140319521652150214230213051204310321051a98396a295814395a26592816250629832a1326032329192614031429021304310a3973296a2938293a19340919031)) = box5620_8_gram21_run0 := by decide +kernel

private def box5620_8_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram21_run0.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062a8326032a891a49132919261904140319521652150214230213051204310321051a98396a295814395a26592816250629832a132603232919261403142902130))).map Grid.toRows)
private def box5620_8_gram21_run8 : Option (Grid 12) := box5620_8_gram21_run8Rows.map Grid.ofRows
private theorem box5620_8_gram21_run8_eq : (box5620_8_gram21_run0.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062a8326032a891a49132919261904140319521652150214230213051204310321051a98396a295814395a26592816250629832a132603232919261403142902130)) = box5620_8_gram21_run8 := by decide +kernel

private def box5620_8_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram21_run8.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062a8326032a891a49132919261904140319521652150214230213051204310321051a98396a295814395a2659281625062))).map Grid.toRows)
private def box5620_8_gram21_run16 : Option (Grid 12) := box5620_8_gram21_run16Rows.map Grid.ofRows
private theorem box5620_8_gram21_run16_eq : (box5620_8_gram21_run8.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062a8326032a891a49132919261904140319521652150214230213051204310321051a98396a295814395a2659281625062)) = box5620_8_gram21_run16 := by decide +kernel

private def box5620_8_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram21_run16.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062a8326032a891a491329192619041403195216521502142302130512043103210))).map Grid.toRows)
private def box5620_8_gram21_run24 : Option (Grid 12) := box5620_8_gram21_run24Rows.map Grid.ofRows
private theorem box5620_8_gram21_run24_eq : (box5620_8_gram21_run16.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062a8326032a891a491329192619041403195216521502142302130512043103210)) = box5620_8_gram21_run24 := by decide +kernel

private def box5620_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram21_run24.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062a8326032a891a4913291926190414031))).map Grid.toRows)
private def box5620_8_gram21_run32 : Option (Grid 12) := box5620_8_gram21_run32Rows.map Grid.ofRows
private theorem box5620_8_gram21_run32_eq : (box5620_8_gram21_run24.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062a8326032a891a4913291926190414031)) = box5620_8_gram21_run32 := by decide +kernel

private def box5620_8_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram21_run32.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062))).map Grid.toRows)
private def box5620_8_gram21_run40 : Option (Grid 12) := box5620_8_gram21_run40Rows.map Grid.ofRows
private theorem box5620_8_gram21_run40_eq : (box5620_8_gram21_run32.bind (run row5620Orientation.signs 8 0x90a5a083a8438043a492a09280625062)) = box5620_8_gram21_run40 := by decide +kernel

private theorem box5620_8_gram21_run : box5620_8_gram19_right.bind (run row5620Orientation.signs 48 0x90a5a083a8438043a492a09280625062a8326032a891a49132919261904140319521652150214230213051204310321051a98396a295814395a26592816250629832a1326032329192614031429021304310a3973296a2938293a19340919031) = box5620_8_gram21_run40 :=
  run_from_eq row5620Orientation.signs 8 40 0x90a5a083a8438043a492a09280625062a8326032a891a49132919261904140319521652150214230213051204310321051a98396a295814395a26592816250629832a1326032329192614031429021304310a3973296a2938293a19340919031 box5620_8_gram21_run0_eq (run_from_eq row5620Orientation.signs 8 32 0x90a5a083a8438043a492a09280625062a8326032a891a49132919261904140319521652150214230213051204310321051a98396a295814395a26592816250629832a132603232919261403142902130 box5620_8_gram21_run8_eq (run_from_eq row5620Orientation.signs 8 24 0x90a5a083a8438043a492a09280625062a8326032a891a49132919261904140319521652150214230213051204310321051a98396a295814395a2659281625062 box5620_8_gram21_run16_eq (run_from_eq row5620Orientation.signs 8 16 0x90a5a083a8438043a492a09280625062a8326032a891a491329192619041403195216521502142302130512043103210 box5620_8_gram21_run24_eq (run_from_eq row5620Orientation.signs 8 8 0x90a5a083a8438043a492a09280625062a8326032a891a4913291926190414031 box5620_8_gram21_run32_eq (box5620_8_gram21_run40_eq)))))

def box5620_8_gram21 : Tree 12 := .close 48 0x90a5a083a8438043a492a09280625062a8326032a891a49132919261904140319521652150214230213051204310321051a98396a295814395a26592816250629832a1326032329192614031429021304310a3973296a2938293a19340919031
private theorem box5620_8_gram21_checked : box5620_8_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram21_run (by decide +kernel)

def box5620_8_gram19 : Tree 12 := .split 4 0x4031a19443919261 3 9 (-148023317075183) box5620_8_gram20 box5620_8_gram21
private theorem box5620_8_gram19_checked : box5620_8_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram19_run box5620_8_gram19_left_eq box5620_8_gram19_right_eq box5620_8_gram20_checked box5620_8_gram21_checked

private def box5620_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram18_right.bind (run row5620Orientation.signs 3 0x82918194a193))).map Grid.toRows)
private def box5620_8_gram22_run0 : Option (Grid 12) := box5620_8_gram22_run0Rows.map Grid.ofRows
private theorem box5620_8_gram22_run0_eq : (box5620_8_gram18_right.bind (run row5620Orientation.signs 3 0x82918194a193)) = box5620_8_gram22_run0 := by decide +kernel

private theorem box5620_8_gram22_run : box5620_8_gram18_right.bind (run row5620Orientation.signs 3 0x82918194a193) = box5620_8_gram22_run0 :=
  box5620_8_gram22_run0_eq

private def box5620_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram22_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5620_8_gram22_left : Option (Grid 12) := box5620_8_gram22_leftRows.map Grid.ofRows
private theorem box5620_8_gram22_left_eq : splitChild? row5620Orientation.signs box5620_8_gram22_run0 0 0 3 9 (-148023317075183) false = box5620_8_gram22_left := by decide +kernel

private def box5620_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram22_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5620_8_gram22_right : Option (Grid 12) := box5620_8_gram22_rightRows.map Grid.ofRows
private theorem box5620_8_gram22_right_eq : splitChild? row5620Orientation.signs box5620_8_gram22_run0 0 0 3 9 (-148023317075183) true = box5620_8_gram22_right := by decide +kernel

private def box5620_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram22_left.bind (run row5620Orientation.signs 8 0x321032a9a297928621947293428342918261984121904270813072a983969286a2958194806282919841803142908130804395a280628291219074a9839681948094a493a29390639843439140919031))).map Grid.toRows)
private def box5620_8_gram23_run0 : Option (Grid 12) := box5620_8_gram23_run0Rows.map Grid.ofRows
private theorem box5620_8_gram23_run0_eq : (box5620_8_gram22_left.bind (run row5620Orientation.signs 8 0x321032a9a297928621947293428342918261984121904270813072a983969286a2958194806282919841803142908130804395a280628291219074a9839681948094a493a29390639843439140919031)) = box5620_8_gram23_run0 := by decide +kernel

private def box5620_8_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram23_run0.bind (run row5620Orientation.signs 8 0x321032a9a297928621947293428342918261984121904270813072a983969286a2958194806282919841803142908130804395a280628291219074a983968194))).map Grid.toRows)
private def box5620_8_gram23_run8 : Option (Grid 12) := box5620_8_gram23_run8Rows.map Grid.ofRows
private theorem box5620_8_gram23_run8_eq : (box5620_8_gram23_run0.bind (run row5620Orientation.signs 8 0x321032a9a297928621947293428342918261984121904270813072a983969286a2958194806282919841803142908130804395a280628291219074a983968194)) = box5620_8_gram23_run8 := by decide +kernel

private def box5620_8_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram23_run8.bind (run row5620Orientation.signs 8 0x321032a9a297928621947293428342918261984121904270813072a983969286a2958194806282919841803142908130))).map Grid.toRows)
private def box5620_8_gram23_run16 : Option (Grid 12) := box5620_8_gram23_run16Rows.map Grid.ofRows
private theorem box5620_8_gram23_run16_eq : (box5620_8_gram23_run8.bind (run row5620Orientation.signs 8 0x321032a9a297928621947293428342918261984121904270813072a983969286a2958194806282919841803142908130)) = box5620_8_gram23_run16 := by decide +kernel

private def box5620_8_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram23_run16.bind (run row5620Orientation.signs 8 0x321032a9a297928621947293428342918261984121904270813072a983969286))).map Grid.toRows)
private def box5620_8_gram23_run24 : Option (Grid 12) := box5620_8_gram23_run24Rows.map Grid.ofRows
private theorem box5620_8_gram23_run24_eq : (box5620_8_gram23_run16.bind (run row5620Orientation.signs 8 0x321032a9a297928621947293428342918261984121904270813072a983969286)) = box5620_8_gram23_run24 := by decide +kernel

private def box5620_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram23_run24.bind (run row5620Orientation.signs 8 0x321032a9a29792862194729342834291))).map Grid.toRows)
private def box5620_8_gram23_run32 : Option (Grid 12) := box5620_8_gram23_run32Rows.map Grid.ofRows
private theorem box5620_8_gram23_run32_eq : (box5620_8_gram23_run24.bind (run row5620Orientation.signs 8 0x321032a9a29792862194729342834291)) = box5620_8_gram23_run32 := by decide +kernel

private theorem box5620_8_gram23_run : box5620_8_gram22_left.bind (run row5620Orientation.signs 40 0x321032a9a297928621947293428342918261984121904270813072a983969286a2958194806282919841803142908130804395a280628291219074a9839681948094a493a29390639843439140919031) = box5620_8_gram23_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x321032a9a297928621947293428342918261984121904270813072a983969286a2958194806282919841803142908130804395a280628291219074a9839681948094a493a29390639843439140919031 box5620_8_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x321032a9a297928621947293428342918261984121904270813072a983969286a2958194806282919841803142908130804395a280628291219074a983968194 box5620_8_gram23_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x321032a9a297928621947293428342918261984121904270813072a983969286a2958194806282919841803142908130 box5620_8_gram23_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x321032a9a297928621947293428342918261984121904270813072a983969286 box5620_8_gram23_run24_eq (box5620_8_gram23_run32_eq))))

def box5620_8_gram23 : Tree 12 := .close 40 0x321032a9a297928621947293428342918261984121904270813072a983969286a2958194806282919841803142908130804395a280628291219074a9839681948094a493a29390639843439140919031
private theorem box5620_8_gram23_checked : box5620_8_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram23_run (by decide +kernel)

private def box5620_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram22_right.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a13260328291984121303210329692868194a29381629832829198412130321081948162983282912130a397329681949832))).map Grid.toRows)
private def box5620_8_gram24_run0 : Option (Grid 12) := box5620_8_gram24_run0Rows.map Grid.ofRows
private theorem box5620_8_gram24_run0_eq : (box5620_8_gram22_right.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a13260328291984121303210329692868194a29381629832829198412130321081948162983282912130a397329681949832)) = box5620_8_gram24_run0 := by decide +kernel

private def box5620_8_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram24_run0.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a13260328291984121303210329692868194a2938162983282919841213032108194))).map Grid.toRows)
private def box5620_8_gram24_run8 : Option (Grid 12) := box5620_8_gram24_run8Rows.map Grid.ofRows
private theorem box5620_8_gram24_run8_eq : (box5620_8_gram24_run0.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a13260328291984121303210329692868194a2938162983282919841213032108194)) = box5620_8_gram24_run8 := by decide +kernel

private def box5620_8_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram24_run8.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a13260328291984121303210329692868194))).map Grid.toRows)
private def box5620_8_gram24_run16 : Option (Grid 12) := box5620_8_gram24_run16Rows.map Grid.ofRows
private theorem box5620_8_gram24_run16_eq : (box5620_8_gram24_run8.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a13260328291984121303210329692868194)) = box5620_8_gram24_run16 := by decide +kernel

private def box5620_8_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram24_run16.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a132))).map Grid.toRows)
private def box5620_8_gram24_run24 : Option (Grid 12) := box5620_8_gram24_run24Rows.map Grid.ofRows
private theorem box5620_8_gram24_run24_eq : (box5620_8_gram24_run16.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a132)) = box5620_8_gram24_run24 := by decide +kernel

private def box5620_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram24_run24.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a2939832a132829198419521213051203210))).map Grid.toRows)
private def box5620_8_gram24_run32 : Option (Grid 12) := box5620_8_gram24_run32Rows.map Grid.ofRows
private theorem box5620_8_gram24_run32_eq : (box5620_8_gram24_run24.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a2939832a132829198419521213051203210)) = box5620_8_gram24_run32 := by decide +kernel

private def box5620_8_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram24_run32.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a293))).map Grid.toRows)
private def box5620_8_gram24_run40 : Option (Grid 12) := box5620_8_gram24_run40Rows.map Grid.ofRows
private theorem box5620_8_gram24_run40_eq : (box5620_8_gram24_run32.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a932969286a293)) = box5620_8_gram24_run40 := by decide +kernel

private def box5620_8_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram24_run40.bind (run row5620Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box5620_8_gram24_run48 : Option (Grid 12) := box5620_8_gram24_run48Rows.map Grid.ofRows
private theorem box5620_8_gram24_run48_eq : (box5620_8_gram24_run40.bind (run row5620Orientation.signs 1 0x92a5)) = box5620_8_gram24_run48 := by decide +kernel

private theorem box5620_8_gram24_run : box5620_8_gram22_right.bind (run row5620Orientation.signs 49 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a13260328291984121303210329692868194a29381629832829198412130321081948162983282912130a397329681949832) = box5620_8_gram24_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a13260328291984121303210329692868194a29381629832829198412130321081948162983282912130a397329681949832 box5620_8_gram24_run0_eq (run_from_eq row5620Orientation.signs 8 33 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a13260328291984121303210329692868194a2938162983282919841213032108194 box5620_8_gram24_run8_eq (run_from_eq row5620Orientation.signs 8 25 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a13260328291984121303210329692868194 box5620_8_gram24_run16_eq (run_from_eq row5620Orientation.signs 8 17 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a132 box5620_8_gram24_run24_eq (run_from_eq row5620Orientation.signs 8 9 0x92a5952121305120321051a932969286a2939832a132829198419521213051203210 box5620_8_gram24_run32_eq (run_from_eq row5620Orientation.signs 8 1 0x92a5952121305120321051a932969286a293 box5620_8_gram24_run40_eq (box5620_8_gram24_run48_eq))))))

def box5620_8_gram24 : Tree 12 := .close 49 0x92a5952121305120321051a932969286a2939832a13282919841952121305120321051a9329692868194816250629832a13260328291984121303210329692868194a29381629832829198412130321081948162983282912130a397329681949832
private theorem box5620_8_gram24_checked : box5620_8_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram24_run (by decide +kernel)

def box5620_8_gram22 : Tree 12 := .split 3 0x82918194a193 3 9 (-148023317075183) box5620_8_gram23 box5620_8_gram24
private theorem box5620_8_gram22_checked : box5620_8_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram22_run box5620_8_gram22_left_eq box5620_8_gram22_right_eq box5620_8_gram23_checked box5620_8_gram24_checked

def box5620_8_gram18 : Tree 12 := .split 2 0xa873a397 1 9 (43448595549854) box5620_8_gram19 box5620_8_gram22
private theorem box5620_8_gram18_checked : box5620_8_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram18_run box5620_8_gram18_left_eq box5620_8_gram18_right_eq box5620_8_gram19_checked box5620_8_gram22_checked

private def box5620_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram17_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_8_gram25_run0 : Option (Grid 12) := box5620_8_gram25_run0Rows.map Grid.ofRows
private theorem box5620_8_gram25_run0_eq : (box5620_8_gram17_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_8_gram25_run0 := by decide +kernel

private theorem box5620_8_gram25_run : box5620_8_gram17_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_8_gram25_run0 :=
  box5620_8_gram25_run0_eq

private def box5620_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram25_run0 0 0 1 9 (43448595549854) false).map Grid.toRows)
private def box5620_8_gram25_left : Option (Grid 12) := box5620_8_gram25_leftRows.map Grid.ofRows
private theorem box5620_8_gram25_left_eq : splitChild? row5620Orientation.signs box5620_8_gram25_run0 0 0 1 9 (43448595549854) false = box5620_8_gram25_left := by decide +kernel

private def box5620_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram25_run0 0 0 1 9 (43448595549854) true).map Grid.toRows)
private def box5620_8_gram25_right : Option (Grid 12) := box5620_8_gram25_rightRows.map Grid.ofRows
private theorem box5620_8_gram25_right_eq : splitChild? row5620Orientation.signs box5620_8_gram25_run0 0 0 1 9 (43448595549854) true = box5620_8_gram25_right := by decide +kernel

private def box5620_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram25_left.bind (run row5620Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5620_8_gram26_run0 : Option (Grid 12) := box5620_8_gram26_run0Rows.map Grid.ofRows
private theorem box5620_8_gram26_run0_eq : (box5620_8_gram25_left.bind (run row5620Orientation.signs 1 0x9261)) = box5620_8_gram26_run0 := by decide +kernel

private theorem box5620_8_gram26_run : box5620_8_gram25_left.bind (run row5620Orientation.signs 1 0x9261) = box5620_8_gram26_run0 :=
  box5620_8_gram26_run0_eq

private def box5620_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram26_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5620_8_gram26_left : Option (Grid 12) := box5620_8_gram26_leftRows.map Grid.ofRows
private theorem box5620_8_gram26_left_eq : splitChild? row5620Orientation.signs box5620_8_gram26_run0 0 0 3 9 (-148023317075183) false = box5620_8_gram26_left := by decide +kernel

private def box5620_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram26_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5620_8_gram26_right : Option (Grid 12) := box5620_8_gram26_rightRows.map Grid.ofRows
private theorem box5620_8_gram26_right_eq : splitChild? row5620Orientation.signs box5620_8_gram26_run0 0 0 3 9 (-148023317075183) true = box5620_8_gram26_right := by decide +kernel

private def box5620_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram26_left.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a2926195212190512051a9a297a2957293906395a25062a13260329261952121905120321072a951a9a295a29395a265925062a1326032926132612190a1939063))).map Grid.toRows)
private def box5620_8_gram27_run0 : Option (Grid 12) := box5620_8_gram27_run0Rows.map Grid.ofRows
private theorem box5620_8_gram27_run0_eq : (box5620_8_gram26_left.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a2926195212190512051a9a297a2957293906395a25062a13260329261952121905120321072a951a9a295a29395a265925062a1326032926132612190a1939063)) = box5620_8_gram27_run0 := by decide +kernel

private def box5620_8_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram27_run0.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a2926195212190512051a9a297a2957293906395a25062a13260329261952121905120321072a951a9a295a29395a26592))).map Grid.toRows)
private def box5620_8_gram27_run8 : Option (Grid 12) := box5620_8_gram27_run8Rows.map Grid.ofRows
private theorem box5620_8_gram27_run8_eq : (box5620_8_gram27_run0.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a2926195212190512051a9a297a2957293906395a25062a13260329261952121905120321072a951a9a295a29395a26592)) = box5620_8_gram27_run8 := by decide +kernel

private def box5620_8_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram27_run8.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a2926195212190512051a9a297a2957293906395a25062a1326032926195212190))).map Grid.toRows)
private def box5620_8_gram27_run16 : Option (Grid 12) := box5620_8_gram27_run16Rows.map Grid.ofRows
private theorem box5620_8_gram27_run16_eq : (box5620_8_gram27_run8.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a2926195212190512051a9a297a2957293906395a25062a1326032926195212190)) = box5620_8_gram27_run16 := by decide +kernel

private def box5620_8_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram27_run16.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a2926195212190512051a9a297a2957293))).map Grid.toRows)
private def box5620_8_gram27_run24 : Option (Grid 12) := box5620_8_gram27_run24Rows.map Grid.ofRows
private theorem box5620_8_gram27_run24_eq : (box5620_8_gram27_run16.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a2926195212190512051a9a297a2957293)) = box5620_8_gram27_run24 := by decide +kernel

private def box5620_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram27_run24.bind (run row5620Orientation.signs 5 0x9372321072a9a29595a2))).map Grid.toRows)
private def box5620_8_gram27_run32 : Option (Grid 12) := box5620_8_gram27_run32Rows.map Grid.ofRows
private theorem box5620_8_gram27_run32_eq : (box5620_8_gram27_run24.bind (run row5620Orientation.signs 5 0x9372321072a9a29595a2)) = box5620_8_gram27_run32 := by decide +kernel

private theorem box5620_8_gram27_run : box5620_8_gram26_left.bind (run row5620Orientation.signs 37 0x9372321072a9a29595a2926195212190512051a9a297a2957293906395a25062a13260329261952121905120321072a951a9a295a29395a265925062a1326032926132612190a1939063) = box5620_8_gram27_run32 :=
  run_from_eq row5620Orientation.signs 8 29 0x9372321072a9a29595a2926195212190512051a9a297a2957293906395a25062a13260329261952121905120321072a951a9a295a29395a265925062a1326032926132612190a1939063 box5620_8_gram27_run0_eq (run_from_eq row5620Orientation.signs 8 21 0x9372321072a9a29595a2926195212190512051a9a297a2957293906395a25062a13260329261952121905120321072a951a9a295a29395a26592 box5620_8_gram27_run8_eq (run_from_eq row5620Orientation.signs 8 13 0x9372321072a9a29595a2926195212190512051a9a297a2957293906395a25062a1326032926195212190 box5620_8_gram27_run16_eq (run_from_eq row5620Orientation.signs 8 5 0x9372321072a9a29595a2926195212190512051a9a297a2957293 box5620_8_gram27_run24_eq (box5620_8_gram27_run32_eq))))

def box5620_8_gram27 : Tree 12 := .close 37 0x9372321072a9a29595a2926195212190512051a9a297a2957293906395a25062a13260329261952121905120321072a951a9a295a29395a265925062a1326032926132612190a1939063
private theorem box5620_8_gram27_checked : box5620_8_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram27_run (by decide +kernel)

private def box5620_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram26_right.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a2935062a1326032329121303296a193))).map Grid.toRows)
private def box5620_8_gram28_run0 : Option (Grid 12) := box5620_8_gram28_run0Rows.map Grid.ofRows
private theorem box5620_8_gram28_run0_eq : (box5620_8_gram26_right.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a2935062a1326032329121303296a193)) = box5620_8_gram28_run0 := by decide +kernel

private def box5620_8_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram28_run0.bind (run row5620Orientation.signs 5 0x92a595212130512051a9))).map Grid.toRows)
private def box5620_8_gram28_run8 : Option (Grid 12) := box5620_8_gram28_run8Rows.map Grid.ofRows
private theorem box5620_8_gram28_run8_eq : (box5620_8_gram28_run0.bind (run row5620Orientation.signs 5 0x92a595212130512051a9)) = box5620_8_gram28_run8 := by decide +kernel

private theorem box5620_8_gram28_run : box5620_8_gram26_right.bind (run row5620Orientation.signs 13 0x92a595212130512051a9a2935062a1326032329121303296a193) = box5620_8_gram28_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x92a595212130512051a9a2935062a1326032329121303296a193 box5620_8_gram28_run0_eq (box5620_8_gram28_run8_eq)

def box5620_8_gram28 : Tree 12 := .close 13 0x92a595212130512051a9a2935062a1326032329121303296a193
private theorem box5620_8_gram28_checked : box5620_8_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram28_run (by decide +kernel)

def box5620_8_gram26 : Tree 12 := .split 1 0x9261 3 9 (-148023317075183) box5620_8_gram27 box5620_8_gram28
private theorem box5620_8_gram26_checked : box5620_8_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram26_run box5620_8_gram26_left_eq box5620_8_gram26_right_eq box5620_8_gram27_checked box5620_8_gram28_checked

private def box5620_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram25_right.bind (run row5620Orientation.signs 3 0x82918194a193))).map Grid.toRows)
private def box5620_8_gram29_run0 : Option (Grid 12) := box5620_8_gram29_run0Rows.map Grid.ofRows
private theorem box5620_8_gram29_run0_eq : (box5620_8_gram25_right.bind (run row5620Orientation.signs 3 0x82918194a193)) = box5620_8_gram29_run0 := by decide +kernel

private theorem box5620_8_gram29_run : box5620_8_gram25_right.bind (run row5620Orientation.signs 3 0x82918194a193) = box5620_8_gram29_run0 :=
  box5620_8_gram29_run0_eq

private def box5620_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram29_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5620_8_gram29_left : Option (Grid 12) := box5620_8_gram29_leftRows.map Grid.ofRows
private theorem box5620_8_gram29_left_eq : splitChild? row5620Orientation.signs box5620_8_gram29_run0 0 0 3 9 (-148023317075183) false = box5620_8_gram29_left := by decide +kernel

private def box5620_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram29_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5620_8_gram29_right : Option (Grid 12) := box5620_8_gram29_rightRows.map Grid.ofRows
private theorem box5620_8_gram29_right_eq : splitChild? row5620Orientation.signs box5620_8_gram29_run0 0 0 3 9 (-148023317075183) true = box5620_8_gram29_right := by decide +kernel

private def box5620_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram29_left.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387a176a2957163804395a2806282914291409121908396819480948793a6937693a493a293a19390639843439140919031))).map Grid.toRows)
private def box5620_8_gram30_run0 : Option (Grid 12) := box5620_8_gram30_run0Rows.map Grid.ofRows
private theorem box5620_8_gram30_run0_eq : (box5620_8_gram29_left.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387a176a2957163804395a2806282914291409121908396819480948793a6937693a493a293a19390639843439140919031)) = box5620_8_gram30_run0 := by decide +kernel

private def box5620_8_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram30_run0.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387a176a2957163804395a2806282914291409121908396819480948793a6937693))).map Grid.toRows)
private def box5620_8_gram30_run8 : Option (Grid 12) := box5620_8_gram30_run8Rows.map Grid.ofRows
private theorem box5620_8_gram30_run8_eq : (box5620_8_gram30_run0.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387a176a2957163804395a2806282914291409121908396819480948793a6937693)) = box5620_8_gram30_run8 := by decide +kernel

private def box5620_8_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram30_run8.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387a176a2957163804395a2806282914291))).map Grid.toRows)
private def box5620_8_gram30_run16 : Option (Grid 12) := box5620_8_gram30_run16Rows.map Grid.ofRows
private theorem box5620_8_gram30_run16_eq : (box5620_8_gram30_run8.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387a176a2957163804395a2806282914291)) = box5620_8_gram30_run16 := by decide +kernel

private def box5620_8_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram30_run16.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387))).map Grid.toRows)
private def box5620_8_gram30_run24 : Option (Grid 12) := box5620_8_gram30_run24Rows.map Grid.ofRows
private theorem box5620_8_gram30_run24_eq : (box5620_8_gram30_run16.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387)) = box5620_8_gram30_run24 := by decide +kernel

private def box5620_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram30_run24.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062))).map Grid.toRows)
private def box5620_8_gram30_run32 : Option (Grid 12) := box5620_8_gram30_run32Rows.map Grid.ofRows
private theorem box5620_8_gram30_run32_eq : (box5620_8_gram30_run24.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062)) = box5620_8_gram30_run32 := by decide +kernel

private def box5620_8_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram30_run32.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286))).map Grid.toRows)
private def box5620_8_gram30_run40 : Option (Grid 12) := box5620_8_gram30_run40Rows.map Grid.ofRows
private theorem box5620_8_gram30_run40_eq : (box5620_8_gram30_run32.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286)) = box5620_8_gram30_run40 := by decide +kernel

private def box5620_8_gram30_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram30_run40.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832))).map Grid.toRows)
private def box5620_8_gram30_run48 : Option (Grid 12) := box5620_8_gram30_run48Rows.map Grid.ofRows
private theorem box5620_8_gram30_run48_eq : (box5620_8_gram30_run40.bind (run row5620Orientation.signs 8 0x321032b8b2a582942194ba83a2834283a843b243a492a832)) = box5620_8_gram30_run48 := by decide +kernel

private def box5620_8_gram30_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram30_run48.bind (run row5620Orientation.signs 4 0x321032b8b2a58294))).map Grid.toRows)
private def box5620_8_gram30_run56 : Option (Grid 12) := box5620_8_gram30_run56Rows.map Grid.ofRows
private theorem box5620_8_gram30_run56_eq : (box5620_8_gram30_run48.bind (run row5620Orientation.signs 4 0x321032b8b2a58294)) = box5620_8_gram30_run56 := by decide +kernel

private theorem box5620_8_gram30_run : box5620_8_gram29_left.bind (run row5620Orientation.signs 60 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387a176a2957163804395a2806282914291409121908396819480948793a6937693a493a293a19390639843439140919031) = box5620_8_gram30_run56 :=
  run_from_eq row5620Orientation.signs 8 52 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387a176a2957163804395a2806282914291409121908396819480948793a6937693a493a293a19390639843439140919031 box5620_8_gram30_run0_eq (run_from_eq row5620Orientation.signs 8 44 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387a176a2957163804395a2806282914291409121908396819480948793a6937693 box5620_8_gram30_run8_eq (run_from_eq row5620Orientation.signs 8 36 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387a176a2957163804395a2806282914291 box5620_8_gram30_run16_eq (run_from_eq row5620Orientation.signs 8 28 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387 box5620_8_gram30_run24_eq (run_from_eq row5620Orientation.signs 8 20 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062 box5620_8_gram30_run32_eq (run_from_eq row5620Orientation.signs 8 12 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286 box5620_8_gram30_run40_eq (run_from_eq row5620Orientation.signs 8 4 0x321032b8b2a582942194ba83a2834283a843b243a492a832 box5620_8_gram30_run48_eq (box5620_8_gram30_run56_eq)))))))

def box5620_8_gram30 : Tree 12 := .close 60 0x321032b8b2a582942194ba83a2834283a843b243a492a832a2918291429198418130839632969286a295a8948194a893b483428395a28062a291829198418031429081303210b387a176a2957163804395a2806282914291409121908396819480948793a6937693a493a293a19390639843439140919031
private theorem box5620_8_gram30_checked : box5620_8_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram30_run (by decide +kernel)

private def box5620_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram29_right.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a132603282919841803121303210839632969286a295819495a2816298328291984121303210a2958194a29395a28162983282912130a39732968194a2939832))).map Grid.toRows)
private def box5620_8_gram31_run0 : Option (Grid 12) := box5620_8_gram31_run0Rows.map Grid.ofRows
private theorem box5620_8_gram31_run0_eq : (box5620_8_gram29_right.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a132603282919841803121303210839632969286a295819495a2816298328291984121303210a2958194a29395a28162983282912130a39732968194a2939832)) = box5620_8_gram31_run0 := by decide +kernel

private def box5620_8_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram31_run0.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a132603282919841803121303210839632969286a295819495a2816298328291984121303210a2958194a29395a28162))).map Grid.toRows)
private def box5620_8_gram31_run8 : Option (Grid 12) := box5620_8_gram31_run8Rows.map Grid.ofRows
private theorem box5620_8_gram31_run8_eq : (box5620_8_gram31_run0.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a132603282919841803121303210839632969286a295819495a2816298328291984121303210a2958194a29395a28162)) = box5620_8_gram31_run8 := by decide +kernel

private def box5620_8_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram31_run8.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a132603282919841803121303210839632969286a295819495a2816298328291))).map Grid.toRows)
private def box5620_8_gram31_run16 : Option (Grid 12) := box5620_8_gram31_run16Rows.map Grid.ofRows
private theorem box5620_8_gram31_run16_eq : (box5620_8_gram31_run8.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a132603282919841803121303210839632969286a295819495a2816298328291)) = box5620_8_gram31_run16 := by decide +kernel

private def box5620_8_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram31_run16.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a1326032829198418031213032108396))).map Grid.toRows)
private def box5620_8_gram31_run24 : Option (Grid 12) := box5620_8_gram31_run24Rows.map Grid.ofRows
private theorem box5620_8_gram31_run24_eq : (box5620_8_gram31_run16.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a1326032829198418031213032108396)) = box5620_8_gram31_run24 := by decide +kernel

private def box5620_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram31_run24.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832))).map Grid.toRows)
private def box5620_8_gram31_run32 : Option (Grid 12) := box5620_8_gram31_run32Rows.map Grid.ofRows
private theorem box5620_8_gram31_run32_eq : (box5620_8_gram31_run24.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832)) = box5620_8_gram31_run32 := by decide +kernel

private def box5620_8_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram31_run32.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120))).map Grid.toRows)
private def box5620_8_gram31_run40 : Option (Grid 12) := box5620_8_gram31_run40Rows.map Grid.ofRows
private theorem box5620_8_gram31_run40_eq : (box5620_8_gram31_run32.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120)) = box5620_8_gram31_run40 := by decide +kernel

private def box5620_8_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram31_run40.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a9))).map Grid.toRows)
private def box5620_8_gram31_run48 : Option (Grid 12) := box5620_8_gram31_run48Rows.map Grid.ofRows
private theorem box5620_8_gram31_run48_eq : (box5620_8_gram31_run40.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a9)) = box5620_8_gram31_run48 := by decide +kernel

private def box5620_8_gram31_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram31_run48.bind (run row5620Orientation.signs 2 0x32a992a5))).map Grid.toRows)
private def box5620_8_gram31_run56 : Option (Grid 12) := box5620_8_gram31_run56Rows.map Grid.ofRows
private theorem box5620_8_gram31_run56_eq : (box5620_8_gram31_run48.bind (run row5620Orientation.signs 2 0x32a992a5)) = box5620_8_gram31_run56 := by decide +kernel

private theorem box5620_8_gram31_run : box5620_8_gram29_right.bind (run row5620Orientation.signs 58 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a132603282919841803121303210839632969286a295819495a2816298328291984121303210a2958194a29395a28162983282912130a39732968194a2939832) = box5620_8_gram31_run56 :=
  run_from_eq row5620Orientation.signs 8 50 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a132603282919841803121303210839632969286a295819495a2816298328291984121303210a2958194a29395a28162983282912130a39732968194a2939832 box5620_8_gram31_run0_eq (run_from_eq row5620Orientation.signs 8 42 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a132603282919841803121303210839632969286a295819495a2816298328291984121303210a2958194a29395a28162 box5620_8_gram31_run8_eq (run_from_eq row5620Orientation.signs 8 34 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a132603282919841803121303210839632969286a295819495a2816298328291 box5620_8_gram31_run16_eq (run_from_eq row5620Orientation.signs 8 26 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a1326032829198418031213032108396 box5620_8_gram31_run24_eq (run_from_eq row5620Orientation.signs 8 18 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832 box5620_8_gram31_run32_eq (run_from_eq row5620Orientation.signs 8 10 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120 box5620_8_gram31_run40_eq (run_from_eq row5620Orientation.signs 8 2 0x32a992a5a295a29395a2952121305120321051a9 box5620_8_gram31_run48_eq (box5620_8_gram31_run56_eq)))))))

def box5620_8_gram31 : Tree 12 := .close 58 0x32a992a5a295a29395a2952121305120321051a932969286a29398419521813021305120321051a9839632969286806250629832a132603282919841803121303210839632969286a295819495a2816298328291984121303210a2958194a29395a28162983282912130a39732968194a2939832
private theorem box5620_8_gram31_checked : box5620_8_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram31_run (by decide +kernel)

def box5620_8_gram29 : Tree 12 := .split 3 0x82918194a193 3 9 (-148023317075183) box5620_8_gram30 box5620_8_gram31
private theorem box5620_8_gram29_checked : box5620_8_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram29_run box5620_8_gram29_left_eq box5620_8_gram29_right_eq box5620_8_gram30_checked box5620_8_gram31_checked

def box5620_8_gram25 : Tree 12 := .split 1 0xa397 1 9 (43448595549854) box5620_8_gram26 box5620_8_gram29
private theorem box5620_8_gram25_checked : box5620_8_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram25_run box5620_8_gram25_left_eq box5620_8_gram25_right_eq box5620_8_gram26_checked box5620_8_gram29_checked

def box5620_8_gram17 : Tree 12 := .split 3 0x726376939063 7 9 (-184002584813056) box5620_8_gram18 box5620_8_gram25
private theorem box5620_8_gram17_checked : box5620_8_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram17_run box5620_8_gram17_left_eq box5620_8_gram17_right_eq box5620_8_gram18_checked box5620_8_gram25_checked

def box5620_8_gram5 : Tree 12 := .split 0 0x0 3 9 (-167719813483758) box5620_8_gram6 box5620_8_gram17
private theorem box5620_8_gram5_checked : box5620_8_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram5_run box5620_8_gram5_left_eq box5620_8_gram5_right_eq box5620_8_gram6_checked box5620_8_gram17_checked

private def box5620_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram4_right.bind (run row5620Orientation.signs 8 0x321021868194982121303210218681948291984198218130806282918031839681949321))).map Grid.toRows)
private def box5620_8_gram32_run0 : Option (Grid 12) := box5620_8_gram32_run0Rows.map Grid.ofRows
private theorem box5620_8_gram32_run0_eq : (box5620_8_gram4_right.bind (run row5620Orientation.signs 8 0x321021868194982121303210218681948291984198218130806282918031839681949321)) = box5620_8_gram32_run0 := by decide +kernel

private def box5620_8_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram32_run0.bind (run row5620Orientation.signs 8 0x3210218681949821213032102186819482919841))).map Grid.toRows)
private def box5620_8_gram32_run8 : Option (Grid 12) := box5620_8_gram32_run8Rows.map Grid.ofRows
private theorem box5620_8_gram32_run8_eq : (box5620_8_gram32_run0.bind (run row5620Orientation.signs 8 0x3210218681949821213032102186819482919841)) = box5620_8_gram32_run8 := by decide +kernel

private def box5620_8_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram32_run8.bind (run row5620Orientation.signs 2 0x32102186))).map Grid.toRows)
private def box5620_8_gram32_run16 : Option (Grid 12) := box5620_8_gram32_run16Rows.map Grid.ofRows
private theorem box5620_8_gram32_run16_eq : (box5620_8_gram32_run8.bind (run row5620Orientation.signs 2 0x32102186)) = box5620_8_gram32_run16 := by decide +kernel

private theorem box5620_8_gram32_run : box5620_8_gram4_right.bind (run row5620Orientation.signs 18 0x321021868194982121303210218681948291984198218130806282918031839681949321) = box5620_8_gram32_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x321021868194982121303210218681948291984198218130806282918031839681949321 box5620_8_gram32_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x3210218681949821213032102186819482919841 box5620_8_gram32_run8_eq (box5620_8_gram32_run16_eq))

def box5620_8_gram32 : Tree 12 := .close 18 0x321021868194982121303210218681948291984198218130806282918031839681949321
private theorem box5620_8_gram32_checked : box5620_8_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram32_run (by decide +kernel)

def box5620_8_gram4 : Tree 12 := .split 0 0x0 1 9 (64666156701617) box5620_8_gram5 box5620_8_gram32
theorem box5620_8_gram4_checked : box5620_8_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram4_run box5620_8_gram4_left_eq box5620_8_gram4_right_eq box5620_8_gram5_checked box5620_8_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
