module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (199376114722296, 199805979788291)))).map Grid.toRows)
private def box34449_12_start : Option (Grid 11) := box34449_12_startRows.map Grid.ofRows
private theorem box34449_12_start_eq : (some (angleStart row34449Pattern row34449Cuts (199376114722296, 199805979788291))) = box34449_12_start := by decide +kernel

private def box34449_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_start.bind (run row34449Orientation.signs 3 0x327070322160))).map Grid.toRows)
private def box34449_12_gram0_run0 : Option (Grid 11) := box34449_12_gram0_run0Rows.map Grid.ofRows
private theorem box34449_12_gram0_run0_eq : (box34449_12_start.bind (run row34449Orientation.signs 3 0x327070322160)) = box34449_12_gram0_run0 := by decide +kernel

private theorem box34449_12_gram0_run : box34449_12_start.bind (run row34449Orientation.signs 3 0x327070322160) = box34449_12_gram0_run0 :=
  box34449_12_gram0_run0_eq

private def box34449_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram0_run0 0 0 1 9 (100388837219630) false).map Grid.toRows)
private def box34449_12_gram0_left : Option (Grid 11) := box34449_12_gram0_leftRows.map Grid.ofRows
private theorem box34449_12_gram0_left_eq : splitChild? row34449Orientation.signs box34449_12_gram0_run0 0 0 1 9 (100388837219630) false = box34449_12_gram0_left := by decide +kernel

private def box34449_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram0_run0 0 0 1 9 (100388837219630) true).map Grid.toRows)
private def box34449_12_gram0_right : Option (Grid 11) := box34449_12_gram0_rightRows.map Grid.ofRows
private theorem box34449_12_gram0_right_eq : splitChild? row34449Orientation.signs box34449_12_gram0_run0 0 0 1 9 (100388837219630) true = box34449_12_gram0_right := by decide +kernel

private theorem box34449_12_gram1_run : box34449_12_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_12_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_12_gram0_left

private def box34449_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram0_left 0 0 3 9 (-100388837219631) false).map Grid.toRows)
private def box34449_12_gram1_left : Option (Grid 11) := box34449_12_gram1_leftRows.map Grid.ofRows
private theorem box34449_12_gram1_left_eq : splitChild? row34449Orientation.signs box34449_12_gram0_left 0 0 3 9 (-100388837219631) false = box34449_12_gram1_left := by decide +kernel

private def box34449_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram0_left 0 0 3 9 (-100388837219631) true).map Grid.toRows)
private def box34449_12_gram1_right : Option (Grid 11) := box34449_12_gram1_rightRows.map Grid.ofRows
private theorem box34449_12_gram1_right_eq : splitChild? row34449Orientation.signs box34449_12_gram0_left 0 0 3 9 (-100388837219631) true = box34449_12_gram1_right := by decide +kernel

private def box34449_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram1_left.bind (run row34449Orientation.signs 3 0x7593a9539043))).map Grid.toRows)
private def box34449_12_gram2_run0 : Option (Grid 11) := box34449_12_gram2_run0Rows.map Grid.ofRows
private theorem box34449_12_gram2_run0_eq : (box34449_12_gram1_left.bind (run row34449Orientation.signs 3 0x7593a9539043)) = box34449_12_gram2_run0 := by decide +kernel

private theorem box34449_12_gram2_run : box34449_12_gram1_left.bind (run row34449Orientation.signs 3 0x7593a9539043) = box34449_12_gram2_run0 :=
  box34449_12_gram2_run0_eq

private def box34449_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram2_run0 0 0 1 9 (50680265935300) false).map Grid.toRows)
private def box34449_12_gram2_left : Option (Grid 11) := box34449_12_gram2_leftRows.map Grid.ofRows
private theorem box34449_12_gram2_left_eq : splitChild? row34449Orientation.signs box34449_12_gram2_run0 0 0 1 9 (50680265935300) false = box34449_12_gram2_left := by decide +kernel

private def box34449_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram2_run0 0 0 1 9 (50680265935300) true).map Grid.toRows)
private def box34449_12_gram2_right : Option (Grid 11) := box34449_12_gram2_rightRows.map Grid.ofRows
private theorem box34449_12_gram2_right_eq : splitChild? row34449Orientation.signs box34449_12_gram2_run0 0 0 1 9 (50680265935300) true = box34449_12_gram2_right := by decide +kernel

private theorem box34449_12_gram3_run : box34449_12_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_12_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_12_gram2_left

private def box34449_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram2_left 0 0 3 9 (-148185624483553) false).map Grid.toRows)
private def box34449_12_gram3_left : Option (Grid 11) := box34449_12_gram3_leftRows.map Grid.ofRows
private theorem box34449_12_gram3_left_eq : splitChild? row34449Orientation.signs box34449_12_gram2_left 0 0 3 9 (-148185624483553) false = box34449_12_gram3_left := by decide +kernel

private def box34449_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram2_left 0 0 3 9 (-148185624483553) true).map Grid.toRows)
private def box34449_12_gram3_right : Option (Grid 11) := box34449_12_gram3_rightRows.map Grid.ofRows
private theorem box34449_12_gram3_right_eq : splitChild? row34449Orientation.signs box34449_12_gram2_left 0 0 3 9 (-148185624483553) true = box34449_12_gram3_right := by decide +kernel

private def box34449_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram3_left.bind (run row34449Orientation.signs 1 0x7398))).map Grid.toRows)
private def box34449_12_gram4_run0 : Option (Grid 11) := box34449_12_gram4_run0Rows.map Grid.ofRows
private theorem box34449_12_gram4_run0_eq : (box34449_12_gram3_left.bind (run row34449Orientation.signs 1 0x7398)) = box34449_12_gram4_run0 := by decide +kernel

private theorem box34449_12_gram4_run : box34449_12_gram3_left.bind (run row34449Orientation.signs 1 0x7398) = box34449_12_gram4_run0 :=
  box34449_12_gram4_run0_eq

def box34449_12_gram4 : Tree 11 := .close 1 0x7398
private theorem box34449_12_gram4_checked : box34449_12_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram4_run (by decide +kernel)

private def box34449_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram3_right.bind (run row34449Orientation.signs 1 0x8793))).map Grid.toRows)
private def box34449_12_gram5_run0 : Option (Grid 11) := box34449_12_gram5_run0Rows.map Grid.ofRows
private theorem box34449_12_gram5_run0_eq : (box34449_12_gram3_right.bind (run row34449Orientation.signs 1 0x8793)) = box34449_12_gram5_run0 := by decide +kernel

private theorem box34449_12_gram5_run : box34449_12_gram3_right.bind (run row34449Orientation.signs 1 0x8793) = box34449_12_gram5_run0 :=
  box34449_12_gram5_run0_eq

private def box34449_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram5_run0 0 0 1 9 (25825980293135) false).map Grid.toRows)
private def box34449_12_gram5_left : Option (Grid 11) := box34449_12_gram5_leftRows.map Grid.ofRows
private theorem box34449_12_gram5_left_eq : splitChild? row34449Orientation.signs box34449_12_gram5_run0 0 0 1 9 (25825980293135) false = box34449_12_gram5_left := by decide +kernel

private def box34449_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram5_run0 0 0 1 9 (25825980293135) true).map Grid.toRows)
private def box34449_12_gram5_right : Option (Grid 11) := box34449_12_gram5_rightRows.map Grid.ofRows
private theorem box34449_12_gram5_right_eq : splitChild? row34449Orientation.signs box34449_12_gram5_run0 0 0 1 9 (25825980293135) true = box34449_12_gram5_right := by decide +kernel

private def box34449_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram5_left.bind (run row34449Orientation.signs 8 0x9761967076407140614071307364706460727032327076406310706460727064607276919674705376919681504171948691549150919651964194319031))).map Grid.toRows)
private def box34449_12_gram6_run0 : Option (Grid 11) := box34449_12_gram6_run0Rows.map Grid.ofRows
private theorem box34449_12_gram6_run0_eq : (box34449_12_gram5_left.bind (run row34449Orientation.signs 8 0x9761967076407140614071307364706460727032327076406310706460727064607276919674705376919681504171948691549150919651964194319031)) = box34449_12_gram6_run0 := by decide +kernel

private def box34449_12_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram6_run0.bind (run row34449Orientation.signs 8 0x97619670764071406140713073647064607270323270764063107064607270646072769196747053769196815041))).map Grid.toRows)
private def box34449_12_gram6_run8 : Option (Grid 11) := box34449_12_gram6_run8Rows.map Grid.ofRows
private theorem box34449_12_gram6_run8_eq : (box34449_12_gram6_run0.bind (run row34449Orientation.signs 8 0x97619670764071406140713073647064607270323270764063107064607270646072769196747053769196815041)) = box34449_12_gram6_run8 := by decide +kernel

private def box34449_12_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram6_run8.bind (run row34449Orientation.signs 8 0x976196707640714061407130736470646072703232707640631070646072))).map Grid.toRows)
private def box34449_12_gram6_run16 : Option (Grid 11) := box34449_12_gram6_run16Rows.map Grid.ofRows
private theorem box34449_12_gram6_run16_eq : (box34449_12_gram6_run8.bind (run row34449Orientation.signs 8 0x976196707640714061407130736470646072703232707640631070646072)) = box34449_12_gram6_run16 := by decide +kernel

private def box34449_12_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram6_run16.bind (run row34449Orientation.signs 7 0x9761967076407140614071307364))).map Grid.toRows)
private def box34449_12_gram6_run24 : Option (Grid 11) := box34449_12_gram6_run24Rows.map Grid.ofRows
private theorem box34449_12_gram6_run24_eq : (box34449_12_gram6_run16.bind (run row34449Orientation.signs 7 0x9761967076407140614071307364)) = box34449_12_gram6_run24 := by decide +kernel

private theorem box34449_12_gram6_run : box34449_12_gram5_left.bind (run row34449Orientation.signs 31 0x9761967076407140614071307364706460727032327076406310706460727064607276919674705376919681504171948691549150919651964194319031) = box34449_12_gram6_run24 :=
  run_from_eq row34449Orientation.signs 8 23 0x9761967076407140614071307364706460727032327076406310706460727064607276919674705376919681504171948691549150919651964194319031 box34449_12_gram6_run0_eq (run_from_eq row34449Orientation.signs 8 15 0x97619670764071406140713073647064607270323270764063107064607270646072769196747053769196815041 box34449_12_gram6_run8_eq (run_from_eq row34449Orientation.signs 8 7 0x976196707640714061407130736470646072703232707640631070646072 box34449_12_gram6_run16_eq (box34449_12_gram6_run24_eq)))

def box34449_12_gram6 : Tree 11 := .close 31 0x9761967076407140614071307364706460727032327076406310706460727064607276919674705376919681504171948691549150919651964194319031
private theorem box34449_12_gram6_checked : box34449_12_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram6_run (by decide +kernel)

private def box34449_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram5_right.bind (run row34449Orientation.signs 4 0x7681879171949431))).map Grid.toRows)
private def box34449_12_gram7_run0 : Option (Grid 11) := box34449_12_gram7_run0Rows.map Grid.ofRows
private theorem box34449_12_gram7_run0_eq : (box34449_12_gram5_right.bind (run row34449Orientation.signs 4 0x7681879171949431)) = box34449_12_gram7_run0 := by decide +kernel

private theorem box34449_12_gram7_run : box34449_12_gram5_right.bind (run row34449Orientation.signs 4 0x7681879171949431) = box34449_12_gram7_run0 :=
  box34449_12_gram7_run0_eq

private def box34449_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram7_run0 0 0 3 9 (-124287230851592) false).map Grid.toRows)
private def box34449_12_gram7_left : Option (Grid 11) := box34449_12_gram7_leftRows.map Grid.ofRows
private theorem box34449_12_gram7_left_eq : splitChild? row34449Orientation.signs box34449_12_gram7_run0 0 0 3 9 (-124287230851592) false = box34449_12_gram7_left := by decide +kernel

private def box34449_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram7_run0 0 0 3 9 (-124287230851592) true).map Grid.toRows)
private def box34449_12_gram7_right : Option (Grid 11) := box34449_12_gram7_rightRows.map Grid.ofRows
private theorem box34449_12_gram7_right_eq : splitChild? row34449Orientation.signs box34449_12_gram7_run0 0 0 3 9 (-124287230851592) true = box34449_12_gram7_right := by decide +kernel

private def box34449_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram7_left.bind (run row34449Orientation.signs 8 0x967296a892733270861085738073607276818793714370437398))).map Grid.toRows)
private def box34449_12_gram8_run0 : Option (Grid 11) := box34449_12_gram8_run0Rows.map Grid.ofRows
private theorem box34449_12_gram8_run0_eq : (box34449_12_gram7_left.bind (run row34449Orientation.signs 8 0x967296a892733270861085738073607276818793714370437398)) = box34449_12_gram8_run0 := by decide +kernel

private def box34449_12_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram8_run0.bind (run row34449Orientation.signs 5 0x967296a8927332708610))).map Grid.toRows)
private def box34449_12_gram8_run8 : Option (Grid 11) := box34449_12_gram8_run8Rows.map Grid.ofRows
private theorem box34449_12_gram8_run8_eq : (box34449_12_gram8_run0.bind (run row34449Orientation.signs 5 0x967296a8927332708610)) = box34449_12_gram8_run8 := by decide +kernel

private theorem box34449_12_gram8_run : box34449_12_gram7_left.bind (run row34449Orientation.signs 13 0x967296a892733270861085738073607276818793714370437398) = box34449_12_gram8_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x967296a892733270861085738073607276818793714370437398 box34449_12_gram8_run0_eq (box34449_12_gram8_run8_eq)

private def box34449_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram8_run8 0 0 1 9 (38253123114217) false).map Grid.toRows)
private def box34449_12_gram8_left : Option (Grid 11) := box34449_12_gram8_leftRows.map Grid.ofRows
private theorem box34449_12_gram8_left_eq : splitChild? row34449Orientation.signs box34449_12_gram8_run8 0 0 1 9 (38253123114217) false = box34449_12_gram8_left := by decide +kernel

private def box34449_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram8_run8 0 0 1 9 (38253123114217) true).map Grid.toRows)
private def box34449_12_gram8_right : Option (Grid 11) := box34449_12_gram8_rightRows.map Grid.ofRows
private theorem box34449_12_gram8_right_eq : splitChild? row34449Orientation.signs box34449_12_gram8_run8 0 0 1 9 (38253123114217) true = box34449_12_gram8_right := by decide +kernel

private def box34449_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram8_left.bind (run row34449Orientation.signs 8 0x607460727062769196816081719496748193709394319031))).map Grid.toRows)
private def box34449_12_gram9_run0 : Option (Grid 11) := box34449_12_gram9_run0Rows.map Grid.ofRows
private theorem box34449_12_gram9_run0_eq : (box34449_12_gram8_left.bind (run row34449Orientation.signs 8 0x607460727062769196816081719496748193709394319031)) = box34449_12_gram9_run0 := by decide +kernel

private def box34449_12_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram9_run0.bind (run row34449Orientation.signs 4 0x6074607270627691))).map Grid.toRows)
private def box34449_12_gram9_run8 : Option (Grid 11) := box34449_12_gram9_run8Rows.map Grid.ofRows
private theorem box34449_12_gram9_run8_eq : (box34449_12_gram9_run0.bind (run row34449Orientation.signs 4 0x6074607270627691)) = box34449_12_gram9_run8 := by decide +kernel

private theorem box34449_12_gram9_run : box34449_12_gram8_left.bind (run row34449Orientation.signs 12 0x607460727062769196816081719496748193709394319031) = box34449_12_gram9_run8 :=
  run_from_eq row34449Orientation.signs 8 4 0x607460727062769196816081719496748193709394319031 box34449_12_gram9_run0_eq (box34449_12_gram9_run8_eq)

def box34449_12_gram9 : Tree 11 := .close 12 0x607460727062769196816081719496748193709394319031
private theorem box34449_12_gram9_checked : box34449_12_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram9_run (by decide +kernel)

private def box34449_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram8_right.bind (run row34449Orientation.signs 8 0x85a686a58691964065405043607276918591659154915091968190419431))).map Grid.toRows)
private def box34449_12_gram10_run0 : Option (Grid 11) := box34449_12_gram10_run0Rows.map Grid.ofRows
private theorem box34449_12_gram10_run0_eq : (box34449_12_gram8_right.bind (run row34449Orientation.signs 8 0x85a686a58691964065405043607276918591659154915091968190419431)) = box34449_12_gram10_run0 := by decide +kernel

private def box34449_12_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram10_run0.bind (run row34449Orientation.signs 7 0x85a686a586919640654050436072))).map Grid.toRows)
private def box34449_12_gram10_run8 : Option (Grid 11) := box34449_12_gram10_run8Rows.map Grid.ofRows
private theorem box34449_12_gram10_run8_eq : (box34449_12_gram10_run0.bind (run row34449Orientation.signs 7 0x85a686a586919640654050436072)) = box34449_12_gram10_run8 := by decide +kernel

private theorem box34449_12_gram10_run : box34449_12_gram8_right.bind (run row34449Orientation.signs 15 0x85a686a58691964065405043607276918591659154915091968190419431) = box34449_12_gram10_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x85a686a58691964065405043607276918591659154915091968190419431 box34449_12_gram10_run0_eq (box34449_12_gram10_run8_eq)

def box34449_12_gram10 : Tree 11 := .close 15 0x85a686a58691964065405043607276918591659154915091968190419431
private theorem box34449_12_gram10_checked : box34449_12_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram10_run (by decide +kernel)

def box34449_12_gram8 : Tree 11 := .split 13 0x967296a892733270861085738073607276818793714370437398 1 9 (38253123114217) box34449_12_gram9 box34449_12_gram10
private theorem box34449_12_gram8_checked : box34449_12_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram8_run box34449_12_gram8_left_eq box34449_12_gram8_right_eq box34449_12_gram9_checked box34449_12_gram10_checked

private def box34449_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram7_right.bind (run row34449Orientation.signs 8 0x762060747064607276919681967186717641964071949674709394319031))).map Grid.toRows)
private def box34449_12_gram11_run0 : Option (Grid 11) := box34449_12_gram11_run0Rows.map Grid.ofRows
private theorem box34449_12_gram11_run0_eq : (box34449_12_gram7_right.bind (run row34449Orientation.signs 8 0x762060747064607276919681967186717641964071949674709394319031)) = box34449_12_gram11_run0 := by decide +kernel

private def box34449_12_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram11_run0.bind (run row34449Orientation.signs 7 0x7620607470646072769196819671))).map Grid.toRows)
private def box34449_12_gram11_run8 : Option (Grid 11) := box34449_12_gram11_run8Rows.map Grid.ofRows
private theorem box34449_12_gram11_run8_eq : (box34449_12_gram11_run0.bind (run row34449Orientation.signs 7 0x7620607470646072769196819671)) = box34449_12_gram11_run8 := by decide +kernel

private theorem box34449_12_gram11_run : box34449_12_gram7_right.bind (run row34449Orientation.signs 15 0x762060747064607276919681967186717641964071949674709394319031) = box34449_12_gram11_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x762060747064607276919681967186717641964071949674709394319031 box34449_12_gram11_run0_eq (box34449_12_gram11_run8_eq)

def box34449_12_gram11 : Tree 11 := .close 15 0x762060747064607276919681967186717641964071949674709394319031
private theorem box34449_12_gram11_checked : box34449_12_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram11_run (by decide +kernel)

def box34449_12_gram7 : Tree 11 := .split 4 0x7681879171949431 3 9 (-124287230851592) box34449_12_gram8 box34449_12_gram11
private theorem box34449_12_gram7_checked : box34449_12_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram7_run box34449_12_gram7_left_eq box34449_12_gram7_right_eq box34449_12_gram8_checked box34449_12_gram11_checked

def box34449_12_gram5 : Tree 11 := .split 1 0x8793 1 9 (25825980293135) box34449_12_gram6 box34449_12_gram7
private theorem box34449_12_gram5_checked : box34449_12_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram5_run box34449_12_gram5_left_eq box34449_12_gram5_right_eq box34449_12_gram6_checked box34449_12_gram7_checked

def box34449_12_gram3 : Tree 11 := .split 0 0x0 3 9 (-148185624483553) box34449_12_gram4 box34449_12_gram5
private theorem box34449_12_gram3_checked : box34449_12_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram3_run box34449_12_gram3_left_eq box34449_12_gram3_right_eq box34449_12_gram4_checked box34449_12_gram5_checked

private def box34449_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram2_right.bind (run row34449Orientation.signs 2 0xa3989341))).map Grid.toRows)
private def box34449_12_gram12_run0 : Option (Grid 11) := box34449_12_gram12_run0Rows.map Grid.ofRows
private theorem box34449_12_gram12_run0_eq : (box34449_12_gram2_right.bind (run row34449Orientation.signs 2 0xa3989341)) = box34449_12_gram12_run0 := by decide +kernel

private theorem box34449_12_gram12_run : box34449_12_gram2_right.bind (run row34449Orientation.signs 2 0xa3989341) = box34449_12_gram12_run0 :=
  box34449_12_gram12_run0_eq

private def box34449_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram12_run0 0 0 3 9 (-136495670747691) false).map Grid.toRows)
private def box34449_12_gram12_left : Option (Grid 11) := box34449_12_gram12_leftRows.map Grid.ofRows
private theorem box34449_12_gram12_left_eq : splitChild? row34449Orientation.signs box34449_12_gram12_run0 0 0 3 9 (-136495670747691) false = box34449_12_gram12_left := by decide +kernel

private def box34449_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram12_run0 0 0 3 9 (-136495670747691) true).map Grid.toRows)
private def box34449_12_gram12_right : Option (Grid 11) := box34449_12_gram12_rightRows.map Grid.ofRows
private theorem box34449_12_gram12_right_eq : splitChild? row34449Orientation.signs box34449_12_gram12_run0 0 0 3 9 (-136495670747691) true = box34449_12_gram12_right := by decide +kernel

private def box34449_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram12_left.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819041327087939473847391737143704373987193))).map Grid.toRows)
private def box34449_12_gram13_run0 : Option (Grid 11) := box34449_12_gram13_run0Rows.map Grid.ofRows
private theorem box34449_12_gram13_run0_eq : (box34449_12_gram12_left.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819041327087939473847391737143704373987193)) = box34449_12_gram13_run0 := by decide +kernel

private def box34449_12_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram13_run0.bind (run row34449Orientation.signs 8 0x8064809390738643637260728491768190413270))).map Grid.toRows)
private def box34449_12_gram13_run8 : Option (Grid 11) := box34449_12_gram13_run8Rows.map Grid.ofRows
private theorem box34449_12_gram13_run8_eq : (box34449_12_gram13_run0.bind (run row34449Orientation.signs 8 0x8064809390738643637260728491768190413270)) = box34449_12_gram13_run8 := by decide +kernel

private def box34449_12_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram13_run8.bind (run row34449Orientation.signs 2 0x80648093))).map Grid.toRows)
private def box34449_12_gram13_run16 : Option (Grid 11) := box34449_12_gram13_run16Rows.map Grid.ofRows
private theorem box34449_12_gram13_run16_eq : (box34449_12_gram13_run8.bind (run row34449Orientation.signs 2 0x80648093)) = box34449_12_gram13_run16 := by decide +kernel

private theorem box34449_12_gram13_run : box34449_12_gram12_left.bind (run row34449Orientation.signs 18 0x806480939073864363726072849176819041327087939473847391737143704373987193) = box34449_12_gram13_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x806480939073864363726072849176819041327087939473847391737143704373987193 box34449_12_gram13_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x8064809390738643637260728491768190413270 box34449_12_gram13_run8_eq (box34449_12_gram13_run16_eq))

def box34449_12_gram13 : Tree 11 := .close 18 0x806480939073864363726072849176819041327087939473847391737143704373987193
private theorem box34449_12_gram13_checked : box34449_12_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram13_run (by decide +kernel)

private def box34449_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram12_right.bind (run row34449Orientation.signs 2 0x85738793))).map Grid.toRows)
private def box34449_12_gram14_run0 : Option (Grid 11) := box34449_12_gram14_run0Rows.map Grid.ofRows
private theorem box34449_12_gram14_run0_eq : (box34449_12_gram12_right.bind (run row34449Orientation.signs 2 0x85738793)) = box34449_12_gram14_run0 := by decide +kernel

private theorem box34449_12_gram14_run : box34449_12_gram12_right.bind (run row34449Orientation.signs 2 0x85738793) = box34449_12_gram14_run0 :=
  box34449_12_gram14_run0_eq

private def box34449_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram14_run0 0 0 1 9 (75534551577465) false).map Grid.toRows)
private def box34449_12_gram14_left : Option (Grid 11) := box34449_12_gram14_leftRows.map Grid.ofRows
private theorem box34449_12_gram14_left_eq : splitChild? row34449Orientation.signs box34449_12_gram14_run0 0 0 1 9 (75534551577465) false = box34449_12_gram14_left := by decide +kernel

private def box34449_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram14_run0 0 0 1 9 (75534551577465) true).map Grid.toRows)
private def box34449_12_gram14_right : Option (Grid 11) := box34449_12_gram14_rightRows.map Grid.ofRows
private theorem box34449_12_gram14_right_eq : splitChild? row34449Orientation.signs box34449_12_gram14_run0 0 0 1 9 (75534551577465) true = box34449_12_gram14_right := by decide +kernel

private theorem box34449_12_gram15_run : box34449_12_gram14_left.bind (run row34449Orientation.signs 0 0x0) = box34449_12_gram14_left :=
  run_from_zero row34449Orientation.signs 0 box34449_12_gram14_left

private def box34449_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram14_left 0 0 3 9 (-118442253983661) false).map Grid.toRows)
private def box34449_12_gram15_left : Option (Grid 11) := box34449_12_gram15_leftRows.map Grid.ofRows
private theorem box34449_12_gram15_left_eq : splitChild? row34449Orientation.signs box34449_12_gram14_left 0 0 3 9 (-118442253983661) false = box34449_12_gram15_left := by decide +kernel

private def box34449_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram14_left 0 0 3 9 (-118442253983661) true).map Grid.toRows)
private def box34449_12_gram15_right : Option (Grid 11) := box34449_12_gram15_rightRows.map Grid.ofRows
private theorem box34449_12_gram15_right_eq : splitChild? row34449Orientation.signs box34449_12_gram14_left 0 0 3 9 (-118442253983661) true = box34449_12_gram15_right := by decide +kernel

private def box34449_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram15_left.bind (run row34449Orientation.signs 8 0x867060727681879371437043a798a3987398809390419431))).map Grid.toRows)
private def box34449_12_gram16_run0 : Option (Grid 11) := box34449_12_gram16_run0Rows.map Grid.ofRows
private theorem box34449_12_gram16_run0_eq : (box34449_12_gram15_left.bind (run row34449Orientation.signs 8 0x867060727681879371437043a798a3987398809390419431)) = box34449_12_gram16_run0 := by decide +kernel

private def box34449_12_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram16_run0.bind (run row34449Orientation.signs 4 0x8670607276818793))).map Grid.toRows)
private def box34449_12_gram16_run8 : Option (Grid 11) := box34449_12_gram16_run8Rows.map Grid.ofRows
private theorem box34449_12_gram16_run8_eq : (box34449_12_gram16_run0.bind (run row34449Orientation.signs 4 0x8670607276818793)) = box34449_12_gram16_run8 := by decide +kernel

private theorem box34449_12_gram16_run : box34449_12_gram15_left.bind (run row34449Orientation.signs 12 0x867060727681879371437043a798a3987398809390419431) = box34449_12_gram16_run8 :=
  run_from_eq row34449Orientation.signs 8 4 0x867060727681879371437043a798a3987398809390419431 box34449_12_gram16_run0_eq (box34449_12_gram16_run8_eq)

private def box34449_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram16_run8 0 0 1 9 (63107408756382) false).map Grid.toRows)
private def box34449_12_gram16_left : Option (Grid 11) := box34449_12_gram16_leftRows.map Grid.ofRows
private theorem box34449_12_gram16_left_eq : splitChild? row34449Orientation.signs box34449_12_gram16_run8 0 0 1 9 (63107408756382) false = box34449_12_gram16_left := by decide +kernel

private def box34449_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram16_run8 0 0 1 9 (63107408756382) true).map Grid.toRows)
private def box34449_12_gram16_right : Option (Grid 11) := box34449_12_gram16_rightRows.map Grid.ofRows
private theorem box34449_12_gram16_right_eq : splitChild? row34449Orientation.signs box34449_12_gram16_run8 0 0 1 9 (63107408756382) true = box34449_12_gram16_right := by decide +kernel

private def box34449_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram16_left.bind (run row34449Orientation.signs 8 0x76206074706460727062769196816081867196a871949674819380937093a953539194319031))).map Grid.toRows)
private def box34449_12_gram17_run0 : Option (Grid 11) := box34449_12_gram17_run0Rows.map Grid.ofRows
private theorem box34449_12_gram17_run0_eq : (box34449_12_gram16_left.bind (run row34449Orientation.signs 8 0x76206074706460727062769196816081867196a871949674819380937093a953539194319031)) = box34449_12_gram17_run0 := by decide +kernel

private def box34449_12_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram17_run0.bind (run row34449Orientation.signs 8 0x76206074706460727062769196816081867196a87194))).map Grid.toRows)
private def box34449_12_gram17_run8 : Option (Grid 11) := box34449_12_gram17_run8Rows.map Grid.ofRows
private theorem box34449_12_gram17_run8_eq : (box34449_12_gram17_run0.bind (run row34449Orientation.signs 8 0x76206074706460727062769196816081867196a87194)) = box34449_12_gram17_run8 := by decide +kernel

private def box34449_12_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram17_run8.bind (run row34449Orientation.signs 3 0x762060747064))).map Grid.toRows)
private def box34449_12_gram17_run16 : Option (Grid 11) := box34449_12_gram17_run16Rows.map Grid.ofRows
private theorem box34449_12_gram17_run16_eq : (box34449_12_gram17_run8.bind (run row34449Orientation.signs 3 0x762060747064)) = box34449_12_gram17_run16 := by decide +kernel

private theorem box34449_12_gram17_run : box34449_12_gram16_left.bind (run row34449Orientation.signs 19 0x76206074706460727062769196816081867196a871949674819380937093a953539194319031) = box34449_12_gram17_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x76206074706460727062769196816081867196a871949674819380937093a953539194319031 box34449_12_gram17_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x76206074706460727062769196816081867196a87194 box34449_12_gram17_run8_eq (box34449_12_gram17_run16_eq))

def box34449_12_gram17 : Tree 11 := .close 19 0x76206074706460727062769196816081867196a871949674819380937093a953539194319031
private theorem box34449_12_gram17_checked : box34449_12_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram17_run (by decide +kernel)

private def box34449_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram16_right.bind (run row34449Orientation.signs 1 0x3270))).map Grid.toRows)
private def box34449_12_gram18_run0 : Option (Grid 11) := box34449_12_gram18_run0Rows.map Grid.ofRows
private theorem box34449_12_gram18_run0_eq : (box34449_12_gram16_right.bind (run row34449Orientation.signs 1 0x3270)) = box34449_12_gram18_run0 := by decide +kernel

private theorem box34449_12_gram18_run : box34449_12_gram16_right.bind (run row34449Orientation.signs 1 0x3270) = box34449_12_gram18_run0 :=
  box34449_12_gram18_run0_eq

private def box34449_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram18_run0 0 0 3 9 (-127468962365676) false).map Grid.toRows)
private def box34449_12_gram18_left : Option (Grid 11) := box34449_12_gram18_leftRows.map Grid.ofRows
private theorem box34449_12_gram18_left_eq : splitChild? row34449Orientation.signs box34449_12_gram18_run0 0 0 3 9 (-127468962365676) false = box34449_12_gram18_left := by decide +kernel

private def box34449_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram18_run0 0 0 3 9 (-127468962365676) true).map Grid.toRows)
private def box34449_12_gram18_right : Option (Grid 11) := box34449_12_gram18_rightRows.map Grid.ofRows
private theorem box34449_12_gram18_right_eq : splitChild? row34449Orientation.signs box34449_12_gram18_run0 0 0 3 9 (-127468962365676) true = box34449_12_gram18_right := by decide +kernel

private def box34449_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram18_left.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a45370626081a3987398a76475938093a953a453549190419431))).map Grid.toRows)
private def box34449_12_gram19_run0 : Option (Grid 11) := box34449_12_gram19_run0Rows.map Grid.ofRows
private theorem box34449_12_gram19_run0_eq : (box34449_12_gram18_left.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a45370626081a3987398a76475938093a953a453549190419431)) = box34449_12_gram19_run0 := by decide +kernel

private def box34449_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram19_run0.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a45370626081a3987398))).map Grid.toRows)
private def box34449_12_gram19_run8 : Option (Grid 11) := box34449_12_gram19_run8Rows.map Grid.ofRows
private theorem box34449_12_gram19_run8_eq : (box34449_12_gram19_run0.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a45370626081a3987398)) = box34449_12_gram19_run8 := by decide +kernel

private def box34449_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram19_run8.bind (run row34449Orientation.signs 3 0x942042a6a273))).map Grid.toRows)
private def box34449_12_gram19_run16 : Option (Grid 11) := box34449_12_gram19_run16Rows.map Grid.ofRows
private theorem box34449_12_gram19_run16_eq : (box34449_12_gram19_run8.bind (run row34449Orientation.signs 3 0x942042a6a273)) = box34449_12_gram19_run16 := by decide +kernel

private theorem box34449_12_gram19_run : box34449_12_gram18_left.bind (run row34449Orientation.signs 19 0x942042a6a27392739073a753a45370626081a3987398a76475938093a953a453549190419431) = box34449_12_gram19_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x942042a6a27392739073a753a45370626081a3987398a76475938093a953a453549190419431 box34449_12_gram19_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x942042a6a27392739073a753a45370626081a3987398 box34449_12_gram19_run8_eq (box34449_12_gram19_run16_eq))

def box34449_12_gram19 : Tree 11 := .close 19 0x942042a6a27392739073a753a45370626081a3987398a76475938093a953a453549190419431
private theorem box34449_12_gram19_checked : box34449_12_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram19_run (by decide +kernel)

private def box34449_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram18_right.bind (run row34449Orientation.signs 8 0x70627681608186a5719465748793859375938193809370935491539194319031))).map Grid.toRows)
private def box34449_12_gram20_run0 : Option (Grid 11) := box34449_12_gram20_run0Rows.map Grid.ofRows
private theorem box34449_12_gram20_run0_eq : (box34449_12_gram18_right.bind (run row34449Orientation.signs 8 0x70627681608186a5719465748793859375938193809370935491539194319031)) = box34449_12_gram20_run0 := by decide +kernel

private def box34449_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram20_run0.bind (run row34449Orientation.signs 8 0x70627681608186a57194657487938593))).map Grid.toRows)
private def box34449_12_gram20_run8 : Option (Grid 11) := box34449_12_gram20_run8Rows.map Grid.ofRows
private theorem box34449_12_gram20_run8_eq : (box34449_12_gram20_run0.bind (run row34449Orientation.signs 8 0x70627681608186a57194657487938593)) = box34449_12_gram20_run8 := by decide +kernel

private theorem box34449_12_gram20_run : box34449_12_gram18_right.bind (run row34449Orientation.signs 16 0x70627681608186a5719465748793859375938193809370935491539194319031) = box34449_12_gram20_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x70627681608186a5719465748793859375938193809370935491539194319031 box34449_12_gram20_run0_eq (box34449_12_gram20_run8_eq)

def box34449_12_gram20 : Tree 11 := .close 16 0x70627681608186a5719465748793859375938193809370935491539194319031
private theorem box34449_12_gram20_checked : box34449_12_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram20_run (by decide +kernel)

def box34449_12_gram18 : Tree 11 := .split 1 0x3270 3 9 (-127468962365676) box34449_12_gram19 box34449_12_gram20
private theorem box34449_12_gram18_checked : box34449_12_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram18_run box34449_12_gram18_left_eq box34449_12_gram18_right_eq box34449_12_gram19_checked box34449_12_gram20_checked

def box34449_12_gram16 : Tree 11 := .split 12 0x867060727681879371437043a798a3987398809390419431 1 9 (63107408756382) box34449_12_gram17 box34449_12_gram18
private theorem box34449_12_gram16_checked : box34449_12_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram16_run box34449_12_gram16_left_eq box34449_12_gram16_right_eq box34449_12_gram17_checked box34449_12_gram18_checked

private def box34449_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram15_right.bind (run row34449Orientation.signs 8 0x86a58691659196717640714065a870646072703286917691968196a89674706460727681867171948793859381937093a953539194319031))).map Grid.toRows)
private def box34449_12_gram21_run0 : Option (Grid 11) := box34449_12_gram21_run0Rows.map Grid.ofRows
private theorem box34449_12_gram21_run0_eq : (box34449_12_gram15_right.bind (run row34449Orientation.signs 8 0x86a58691659196717640714065a870646072703286917691968196a89674706460727681867171948793859381937093a953539194319031)) = box34449_12_gram21_run0 := by decide +kernel

private def box34449_12_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram21_run0.bind (run row34449Orientation.signs 8 0x86a58691659196717640714065a870646072703286917691968196a8967470646072768186717194))).map Grid.toRows)
private def box34449_12_gram21_run8 : Option (Grid 11) := box34449_12_gram21_run8Rows.map Grid.ofRows
private theorem box34449_12_gram21_run8_eq : (box34449_12_gram21_run0.bind (run row34449Orientation.signs 8 0x86a58691659196717640714065a870646072703286917691968196a8967470646072768186717194)) = box34449_12_gram21_run8 := by decide +kernel

private def box34449_12_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram21_run8.bind (run row34449Orientation.signs 8 0x86a58691659196717640714065a870646072703286917691))).map Grid.toRows)
private def box34449_12_gram21_run16 : Option (Grid 11) := box34449_12_gram21_run16Rows.map Grid.ofRows
private theorem box34449_12_gram21_run16_eq : (box34449_12_gram21_run8.bind (run row34449Orientation.signs 8 0x86a58691659196717640714065a870646072703286917691)) = box34449_12_gram21_run16 := by decide +kernel

private def box34449_12_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram21_run16.bind (run row34449Orientation.signs 4 0x86a5869165919671))).map Grid.toRows)
private def box34449_12_gram21_run24 : Option (Grid 11) := box34449_12_gram21_run24Rows.map Grid.ofRows
private theorem box34449_12_gram21_run24_eq : (box34449_12_gram21_run16.bind (run row34449Orientation.signs 4 0x86a5869165919671)) = box34449_12_gram21_run24 := by decide +kernel

private theorem box34449_12_gram21_run : box34449_12_gram15_right.bind (run row34449Orientation.signs 28 0x86a58691659196717640714065a870646072703286917691968196a89674706460727681867171948793859381937093a953539194319031) = box34449_12_gram21_run24 :=
  run_from_eq row34449Orientation.signs 8 20 0x86a58691659196717640714065a870646072703286917691968196a89674706460727681867171948793859381937093a953539194319031 box34449_12_gram21_run0_eq (run_from_eq row34449Orientation.signs 8 12 0x86a58691659196717640714065a870646072703286917691968196a8967470646072768186717194 box34449_12_gram21_run8_eq (run_from_eq row34449Orientation.signs 8 4 0x86a58691659196717640714065a870646072703286917691 box34449_12_gram21_run16_eq (box34449_12_gram21_run24_eq)))

def box34449_12_gram21 : Tree 11 := .close 28 0x86a58691659196717640714065a870646072703286917691968196a89674706460727681867171948793859381937093a953539194319031
private theorem box34449_12_gram21_checked : box34449_12_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram21_run (by decide +kernel)

def box34449_12_gram15 : Tree 11 := .split 0 0x0 3 9 (-118442253983661) box34449_12_gram16 box34449_12_gram21
private theorem box34449_12_gram15_checked : box34449_12_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram15_run box34449_12_gram15_left_eq box34449_12_gram15_right_eq box34449_12_gram16_checked box34449_12_gram21_checked

private def box34449_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram14_right.bind (run row34449Orientation.signs 5 0xa083a985809385919041))).map Grid.toRows)
private def box34449_12_gram22_run0 : Option (Grid 11) := box34449_12_gram22_run0Rows.map Grid.ofRows
private theorem box34449_12_gram22_run0_eq : (box34449_12_gram14_right.bind (run row34449Orientation.signs 5 0xa083a985809385919041)) = box34449_12_gram22_run0 := by decide +kernel

private theorem box34449_12_gram22_run : box34449_12_gram14_right.bind (run row34449Orientation.signs 5 0xa083a985809385919041) = box34449_12_gram22_run0 :=
  box34449_12_gram22_run0_eq

private def box34449_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram22_run0 0 0 3 9 (-118442253983661) false).map Grid.toRows)
private def box34449_12_gram22_left : Option (Grid 11) := box34449_12_gram22_leftRows.map Grid.ofRows
private theorem box34449_12_gram22_left_eq : splitChild? row34449Orientation.signs box34449_12_gram22_run0 0 0 3 9 (-118442253983661) false = box34449_12_gram22_left := by decide +kernel

private def box34449_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram22_run0 0 0 3 9 (-118442253983661) true).map Grid.toRows)
private def box34449_12_gram22_right : Option (Grid 11) := box34449_12_gram22_rightRows.map Grid.ofRows
private theorem box34449_12_gram22_right_eq : splitChild? row34449Orientation.signs box34449_12_gram22_run0 0 0 3 9 (-118442253983661) true = box34449_12_gram22_right := by decide +kernel

private def box34449_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram22_left.bind (run row34449Orientation.signs 8 0x96a88670327071409273827360727062768132708793a953714370436081a798a3987398a19571938093a953904390419431))).map Grid.toRows)
private def box34449_12_gram23_run0 : Option (Grid 11) := box34449_12_gram23_run0Rows.map Grid.ofRows
private theorem box34449_12_gram23_run0_eq : (box34449_12_gram22_left.bind (run row34449Orientation.signs 8 0x96a88670327071409273827360727062768132708793a953714370436081a798a3987398a19571938093a953904390419431)) = box34449_12_gram23_run0 := by decide +kernel

private def box34449_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram23_run0.bind (run row34449Orientation.signs 8 0x96a88670327071409273827360727062768132708793a953714370436081a798a398))).map Grid.toRows)
private def box34449_12_gram23_run8 : Option (Grid 11) := box34449_12_gram23_run8Rows.map Grid.ofRows
private theorem box34449_12_gram23_run8_eq : (box34449_12_gram23_run0.bind (run row34449Orientation.signs 8 0x96a88670327071409273827360727062768132708793a953714370436081a798a398)) = box34449_12_gram23_run8 := by decide +kernel

private def box34449_12_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram23_run8.bind (run row34449Orientation.signs 8 0x96a886703270714092738273607270627681))).map Grid.toRows)
private def box34449_12_gram23_run16 : Option (Grid 11) := box34449_12_gram23_run16Rows.map Grid.ofRows
private theorem box34449_12_gram23_run16_eq : (box34449_12_gram23_run8.bind (run row34449Orientation.signs 8 0x96a886703270714092738273607270627681)) = box34449_12_gram23_run16 := by decide +kernel

private def box34449_12_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram23_run16.bind (run row34449Orientation.signs 1 0x96a8))).map Grid.toRows)
private def box34449_12_gram23_run24 : Option (Grid 11) := box34449_12_gram23_run24Rows.map Grid.ofRows
private theorem box34449_12_gram23_run24_eq : (box34449_12_gram23_run16.bind (run row34449Orientation.signs 1 0x96a8)) = box34449_12_gram23_run24 := by decide +kernel

private theorem box34449_12_gram23_run : box34449_12_gram22_left.bind (run row34449Orientation.signs 25 0x96a88670327071409273827360727062768132708793a953714370436081a798a3987398a19571938093a953904390419431) = box34449_12_gram23_run24 :=
  run_from_eq row34449Orientation.signs 8 17 0x96a88670327071409273827360727062768132708793a953714370436081a798a3987398a19571938093a953904390419431 box34449_12_gram23_run0_eq (run_from_eq row34449Orientation.signs 8 9 0x96a88670327071409273827360727062768132708793a953714370436081a798a398 box34449_12_gram23_run8_eq (run_from_eq row34449Orientation.signs 8 1 0x96a886703270714092738273607270627681 box34449_12_gram23_run16_eq (box34449_12_gram23_run24_eq)))

private def box34449_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram23_run24 0 0 1 9 (87961694398547) false).map Grid.toRows)
private def box34449_12_gram23_left : Option (Grid 11) := box34449_12_gram23_leftRows.map Grid.ofRows
private theorem box34449_12_gram23_left_eq : splitChild? row34449Orientation.signs box34449_12_gram23_run24 0 0 1 9 (87961694398547) false = box34449_12_gram23_left := by decide +kernel

private def box34449_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram23_run24 0 0 1 9 (87961694398547) true).map Grid.toRows)
private def box34449_12_gram23_right : Option (Grid 11) := box34449_12_gram23_rightRows.map Grid.ofRows
private theorem box34449_12_gram23_right_eq : splitChild? row34449Orientation.signs box34449_12_gram23_run24 0 0 1 9 (87961694398547) true = box34449_12_gram23_right := by decide +kernel

private def box34449_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram23_left.bind (run row34449Orientation.signs 8 0x91a6a196a1956174a9739672a7627691a2619621218076409240714082a642a6a2736072706296a17691a2612160a19560949674a7648093a753a45396a175915491a981968190419431))).map Grid.toRows)
private def box34449_12_gram24_run0 : Option (Grid 11) := box34449_12_gram24_run0Rows.map Grid.ofRows
private theorem box34449_12_gram24_run0_eq : (box34449_12_gram23_left.bind (run row34449Orientation.signs 8 0x91a6a196a1956174a9739672a7627691a2619621218076409240714082a642a6a2736072706296a17691a2612160a19560949674a7648093a753a45396a175915491a981968190419431)) = box34449_12_gram24_run0 := by decide +kernel

private def box34449_12_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram24_run0.bind (run row34449Orientation.signs 8 0x91a6a196a1956174a9739672a7627691a2619621218076409240714082a642a6a2736072706296a17691a2612160a19560949674a7648093a753))).map Grid.toRows)
private def box34449_12_gram24_run8 : Option (Grid 11) := box34449_12_gram24_run8Rows.map Grid.ofRows
private theorem box34449_12_gram24_run8_eq : (box34449_12_gram24_run0.bind (run row34449Orientation.signs 8 0x91a6a196a1956174a9739672a7627691a2619621218076409240714082a642a6a2736072706296a17691a2612160a19560949674a7648093a753)) = box34449_12_gram24_run8 := by decide +kernel

private def box34449_12_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram24_run8.bind (run row34449Orientation.signs 8 0x91a6a196a1956174a9739672a7627691a2619621218076409240714082a642a6a2736072706296a17691))).map Grid.toRows)
private def box34449_12_gram24_run16 : Option (Grid 11) := box34449_12_gram24_run16Rows.map Grid.ofRows
private theorem box34449_12_gram24_run16_eq : (box34449_12_gram24_run8.bind (run row34449Orientation.signs 8 0x91a6a196a1956174a9739672a7627691a2619621218076409240714082a642a6a2736072706296a17691)) = box34449_12_gram24_run16 := by decide +kernel

private def box34449_12_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram24_run16.bind (run row34449Orientation.signs 8 0x91a6a196a1956174a9739672a7627691a2619621218076409240))).map Grid.toRows)
private def box34449_12_gram24_run24 : Option (Grid 11) := box34449_12_gram24_run24Rows.map Grid.ofRows
private theorem box34449_12_gram24_run24_eq : (box34449_12_gram24_run16.bind (run row34449Orientation.signs 8 0x91a6a196a1956174a9739672a7627691a2619621218076409240)) = box34449_12_gram24_run24 := by decide +kernel

private def box34449_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram24_run24.bind (run row34449Orientation.signs 5 0x91a6a196a1956174a973))).map Grid.toRows)
private def box34449_12_gram24_run32 : Option (Grid 11) := box34449_12_gram24_run32Rows.map Grid.ofRows
private theorem box34449_12_gram24_run32_eq : (box34449_12_gram24_run24.bind (run row34449Orientation.signs 5 0x91a6a196a1956174a973)) = box34449_12_gram24_run32 := by decide +kernel

private theorem box34449_12_gram24_run : box34449_12_gram23_left.bind (run row34449Orientation.signs 37 0x91a6a196a1956174a9739672a7627691a2619621218076409240714082a642a6a2736072706296a17691a2612160a19560949674a7648093a753a45396a175915491a981968190419431) = box34449_12_gram24_run32 :=
  run_from_eq row34449Orientation.signs 8 29 0x91a6a196a1956174a9739672a7627691a2619621218076409240714082a642a6a2736072706296a17691a2612160a19560949674a7648093a753a45396a175915491a981968190419431 box34449_12_gram24_run0_eq (run_from_eq row34449Orientation.signs 8 21 0x91a6a196a1956174a9739672a7627691a2619621218076409240714082a642a6a2736072706296a17691a2612160a19560949674a7648093a753 box34449_12_gram24_run8_eq (run_from_eq row34449Orientation.signs 8 13 0x91a6a196a1956174a9739672a7627691a2619621218076409240714082a642a6a2736072706296a17691 box34449_12_gram24_run16_eq (run_from_eq row34449Orientation.signs 8 5 0x91a6a196a1956174a9739672a7627691a2619621218076409240 box34449_12_gram24_run24_eq (box34449_12_gram24_run32_eq))))

def box34449_12_gram24 : Tree 11 := .close 37 0x91a6a196a1956174a9739672a7627691a2619621218076409240714082a642a6a2736072706296a17691a2612160a19560949674a7648093a753a45396a175915491a981968190419431
private theorem box34449_12_gram24_checked : box34449_12_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram24_run (by decide +kernel)

private def box34449_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram23_right.bind (run row34449Orientation.signs 8 0x3120328782a621a661747683a273a75386a1759163919681a26121808610a195a76471938093a453549190419431))).map Grid.toRows)
private def box34449_12_gram25_run0 : Option (Grid 11) := box34449_12_gram25_run0Rows.map Grid.ofRows
private theorem box34449_12_gram25_run0_eq : (box34449_12_gram23_right.bind (run row34449Orientation.signs 8 0x3120328782a621a661747683a273a75386a1759163919681a26121808610a195a76471938093a453549190419431)) = box34449_12_gram25_run0 := by decide +kernel

private def box34449_12_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram25_run0.bind (run row34449Orientation.signs 8 0x3120328782a621a661747683a273a75386a1759163919681a26121808610))).map Grid.toRows)
private def box34449_12_gram25_run8 : Option (Grid 11) := box34449_12_gram25_run8Rows.map Grid.ofRows
private theorem box34449_12_gram25_run8_eq : (box34449_12_gram25_run0.bind (run row34449Orientation.signs 8 0x3120328782a621a661747683a273a75386a1759163919681a26121808610)) = box34449_12_gram25_run8 := by decide +kernel

private def box34449_12_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram25_run8.bind (run row34449Orientation.signs 7 0x3120328782a621a661747683a273))).map Grid.toRows)
private def box34449_12_gram25_run16 : Option (Grid 11) := box34449_12_gram25_run16Rows.map Grid.ofRows
private theorem box34449_12_gram25_run16_eq : (box34449_12_gram25_run8.bind (run row34449Orientation.signs 7 0x3120328782a621a661747683a273)) = box34449_12_gram25_run16 := by decide +kernel

private theorem box34449_12_gram25_run : box34449_12_gram23_right.bind (run row34449Orientation.signs 23 0x3120328782a621a661747683a273a75386a1759163919681a26121808610a195a76471938093a453549190419431) = box34449_12_gram25_run16 :=
  run_from_eq row34449Orientation.signs 8 15 0x3120328782a621a661747683a273a75386a1759163919681a26121808610a195a76471938093a453549190419431 box34449_12_gram25_run0_eq (run_from_eq row34449Orientation.signs 8 7 0x3120328782a621a661747683a273a75386a1759163919681a26121808610 box34449_12_gram25_run8_eq (box34449_12_gram25_run16_eq))

def box34449_12_gram25 : Tree 11 := .close 23 0x3120328782a621a661747683a273a75386a1759163919681a26121808610a195a76471938093a453549190419431
private theorem box34449_12_gram25_checked : box34449_12_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram25_run (by decide +kernel)

def box34449_12_gram23 : Tree 11 := .split 25 0x96a88670327071409273827360727062768132708793a953714370436081a798a3987398a19571938093a953904390419431 1 9 (87961694398547) box34449_12_gram24 box34449_12_gram25
private theorem box34449_12_gram23_checked : box34449_12_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram23_run box34449_12_gram23_left_eq box34449_12_gram23_right_eq box34449_12_gram24_checked box34449_12_gram25_checked

private def box34449_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram22_right.bind (run row34449Orientation.signs 2 0xa7988793))).map Grid.toRows)
private def box34449_12_gram26_run0 : Option (Grid 11) := box34449_12_gram26_run0Rows.map Grid.ofRows
private theorem box34449_12_gram26_run0_eq : (box34449_12_gram22_right.bind (run row34449Orientation.signs 2 0xa7988793)) = box34449_12_gram26_run0 := by decide +kernel

private theorem box34449_12_gram26_run : box34449_12_gram22_right.bind (run row34449Orientation.signs 2 0xa7988793) = box34449_12_gram26_run0 :=
  box34449_12_gram26_run0_eq

private def box34449_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram26_run0 0 0 1 9 (87961694398547) false).map Grid.toRows)
private def box34449_12_gram26_left : Option (Grid 11) := box34449_12_gram26_leftRows.map Grid.ofRows
private theorem box34449_12_gram26_left_eq : splitChild? row34449Orientation.signs box34449_12_gram26_run0 0 0 1 9 (87961694398547) false = box34449_12_gram26_left := by decide +kernel

private def box34449_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram26_run0 0 0 1 9 (87961694398547) true).map Grid.toRows)
private def box34449_12_gram26_right : Option (Grid 11) := box34449_12_gram26_rightRows.map Grid.ofRows
private theorem box34449_12_gram26_right_eq : splitChild? row34449Orientation.signs box34449_12_gram26_run0 0 0 1 9 (87961694398547) true = box34449_12_gram26_right := by decide +kernel

private def box34449_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram26_left.bind (run row34449Orientation.signs 8 0x6072769196516051503165a8539885a686a586916591968165a8869196a5a9859674657485917681719475938193709350435491539194319031))).map Grid.toRows)
private def box34449_12_gram27_run0 : Option (Grid 11) := box34449_12_gram27_run0Rows.map Grid.ofRows
private theorem box34449_12_gram27_run0_eq : (box34449_12_gram26_left.bind (run row34449Orientation.signs 8 0x6072769196516051503165a8539885a686a586916591968165a8869196a5a9859674657485917681719475938193709350435491539194319031)) = box34449_12_gram27_run0 := by decide +kernel

private def box34449_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram27_run0.bind (run row34449Orientation.signs 8 0x6072769196516051503165a8539885a686a586916591968165a8869196a5a98596746574859176817194))).map Grid.toRows)
private def box34449_12_gram27_run8 : Option (Grid 11) := box34449_12_gram27_run8Rows.map Grid.ofRows
private theorem box34449_12_gram27_run8_eq : (box34449_12_gram27_run0.bind (run row34449Orientation.signs 8 0x6072769196516051503165a8539885a686a586916591968165a8869196a5a98596746574859176817194)) = box34449_12_gram27_run8 := by decide +kernel

private def box34449_12_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram27_run8.bind (run row34449Orientation.signs 8 0x6072769196516051503165a8539885a686a586916591968165a8))).map Grid.toRows)
private def box34449_12_gram27_run16 : Option (Grid 11) := box34449_12_gram27_run16Rows.map Grid.ofRows
private theorem box34449_12_gram27_run16_eq : (box34449_12_gram27_run8.bind (run row34449Orientation.signs 8 0x6072769196516051503165a8539885a686a586916591968165a8)) = box34449_12_gram27_run16 := by decide +kernel

private def box34449_12_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram27_run16.bind (run row34449Orientation.signs 5 0x60727691965160515031))).map Grid.toRows)
private def box34449_12_gram27_run24 : Option (Grid 11) := box34449_12_gram27_run24Rows.map Grid.ofRows
private theorem box34449_12_gram27_run24_eq : (box34449_12_gram27_run16.bind (run row34449Orientation.signs 5 0x60727691965160515031)) = box34449_12_gram27_run24 := by decide +kernel

private theorem box34449_12_gram27_run : box34449_12_gram26_left.bind (run row34449Orientation.signs 29 0x6072769196516051503165a8539885a686a586916591968165a8869196a5a9859674657485917681719475938193709350435491539194319031) = box34449_12_gram27_run24 :=
  run_from_eq row34449Orientation.signs 8 21 0x6072769196516051503165a8539885a686a586916591968165a8869196a5a9859674657485917681719475938193709350435491539194319031 box34449_12_gram27_run0_eq (run_from_eq row34449Orientation.signs 8 13 0x6072769196516051503165a8539885a686a586916591968165a8869196a5a98596746574859176817194 box34449_12_gram27_run8_eq (run_from_eq row34449Orientation.signs 8 5 0x6072769196516051503165a8539885a686a586916591968165a8 box34449_12_gram27_run16_eq (box34449_12_gram27_run24_eq)))

def box34449_12_gram27 : Tree 11 := .close 29 0x6072769196516051503165a8539885a686a586916591968165a8869196a5a9859674657485917681719475938193709350435491539194319031
private theorem box34449_12_gram27_checked : box34449_12_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram27_run (by decide +kernel)

private theorem box34449_12_gram28_run : box34449_12_gram26_right.bind (run row34449Orientation.signs 0 0x0) = box34449_12_gram26_right :=
  run_from_zero row34449Orientation.signs 0 box34449_12_gram26_right

private def box34449_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram26_right 0 0 3 9 (-109415545601646) false).map Grid.toRows)
private def box34449_12_gram28_left : Option (Grid 11) := box34449_12_gram28_leftRows.map Grid.ofRows
private theorem box34449_12_gram28_left_eq : splitChild? row34449Orientation.signs box34449_12_gram26_right 0 0 3 9 (-109415545601646) false = box34449_12_gram28_left := by decide +kernel

private def box34449_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram26_right 0 0 3 9 (-109415545601646) true).map Grid.toRows)
private def box34449_12_gram28_right : Option (Grid 11) := box34449_12_gram28_rightRows.map Grid.ofRows
private theorem box34449_12_gram28_right_eq : splitChild? row34449Orientation.signs box34449_12_gram26_right 0 0 3 9 (-109415545601646) true = box34449_12_gram28_right := by decide +kernel

private def box34449_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram28_left.bind (run row34449Orientation.signs 8 0x8273706276816081321021808793759382735041a39873988093a9538491549190419431))).map Grid.toRows)
private def box34449_12_gram29_run0 : Option (Grid 11) := box34449_12_gram29_run0Rows.map Grid.ofRows
private theorem box34449_12_gram29_run0_eq : (box34449_12_gram28_left.bind (run row34449Orientation.signs 8 0x8273706276816081321021808793759382735041a39873988093a9538491549190419431)) = box34449_12_gram29_run0 := by decide +kernel

private def box34449_12_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram29_run0.bind (run row34449Orientation.signs 8 0x8273706276816081321021808793759382735041))).map Grid.toRows)
private def box34449_12_gram29_run8 : Option (Grid 11) := box34449_12_gram29_run8Rows.map Grid.ofRows
private theorem box34449_12_gram29_run8_eq : (box34449_12_gram29_run0.bind (run row34449Orientation.signs 8 0x8273706276816081321021808793759382735041)) = box34449_12_gram29_run8 := by decide +kernel

private def box34449_12_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram29_run8.bind (run row34449Orientation.signs 2 0x82737062))).map Grid.toRows)
private def box34449_12_gram29_run16 : Option (Grid 11) := box34449_12_gram29_run16Rows.map Grid.ofRows
private theorem box34449_12_gram29_run16_eq : (box34449_12_gram29_run8.bind (run row34449Orientation.signs 2 0x82737062)) = box34449_12_gram29_run16 := by decide +kernel

private theorem box34449_12_gram29_run : box34449_12_gram28_left.bind (run row34449Orientation.signs 18 0x8273706276816081321021808793759382735041a39873988093a9538491549190419431) = box34449_12_gram29_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x8273706276816081321021808793759382735041a39873988093a9538491549190419431 box34449_12_gram29_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x8273706276816081321021808793759382735041 box34449_12_gram29_run8_eq (box34449_12_gram29_run16_eq))

private def box34449_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram29_run16 0 0 1 9 (94175265809088) false).map Grid.toRows)
private def box34449_12_gram29_left : Option (Grid 11) := box34449_12_gram29_leftRows.map Grid.ofRows
private theorem box34449_12_gram29_left_eq : splitChild? row34449Orientation.signs box34449_12_gram29_run16 0 0 1 9 (94175265809088) false = box34449_12_gram29_left := by decide +kernel

private def box34449_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram29_run16 0 0 1 9 (94175265809088) true).map Grid.toRows)
private def box34449_12_gram29_right : Option (Grid 11) := box34449_12_gram29_rightRows.map Grid.ofRows
private theorem box34449_12_gram29_right_eq : splitChild? row34449Orientation.signs box34449_12_gram29_run16 0 0 1 9 (94175265809088) true = box34449_12_gram29_right := by decide +kernel

private def box34449_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram29_left.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a18691321086a565a185916591a2612180a39896a5a19596746574a764759381938093a953a45354915391904194319031))).map Grid.toRows)
private def box34449_12_gram30_run0 : Option (Grid 11) := box34449_12_gram30_run0Rows.map Grid.ofRows
private theorem box34449_12_gram30_run0_eq : (box34449_12_gram29_left.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a18691321086a565a185916591a2612180a39896a5a19596746574a764759381938093a953a45354915391904194319031)) = box34449_12_gram30_run0 := by decide +kernel

private def box34449_12_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram30_run0.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a18691321086a565a185916591a2612180a39896a5a19596746574a76475938193))).map Grid.toRows)
private def box34449_12_gram30_run8 : Option (Grid 11) := box34449_12_gram30_run8Rows.map Grid.ofRows
private theorem box34449_12_gram30_run8_eq : (box34449_12_gram30_run0.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a18691321086a565a185916591a2612180a39896a5a19596746574a76475938193)) = box34449_12_gram30_run8 := by decide +kernel

private def box34449_12_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram30_run8.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a18691321086a565a185916591a2612180))).map Grid.toRows)
private def box34449_12_gram30_run16 : Option (Grid 11) := box34449_12_gram30_run16Rows.map Grid.ofRows
private theorem box34449_12_gram30_run16_eq : (box34449_12_gram30_run8.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a18691321086a565a185916591a2612180)) = box34449_12_gram30_run16 := by decide +kernel

private def box34449_12_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram30_run16.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a1))).map Grid.toRows)
private def box34449_12_gram30_run24 : Option (Grid 11) := box34449_12_gram30_run24Rows.map Grid.ofRows
private theorem box34449_12_gram30_run24_eq : (box34449_12_gram30_run16.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a1)) = box34449_12_gram30_run24 := by decide +kernel

private def box34449_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram30_run24.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a6))).map Grid.toRows)
private def box34449_12_gram30_run32 : Option (Grid 11) := box34449_12_gram30_run32Rows.map Grid.ofRows
private theorem box34449_12_gram30_run32_eq : (box34449_12_gram30_run24.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a6)) = box34449_12_gram30_run32 := by decide +kernel

private def box34449_12_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram30_run32.bind (run row34449Orientation.signs 3 0xa162a1525291))).map Grid.toRows)
private def box34449_12_gram30_run40 : Option (Grid 11) := box34449_12_gram30_run40Rows.map Grid.ofRows
private theorem box34449_12_gram30_run40_eq : (box34449_12_gram30_run32.bind (run row34449Orientation.signs 3 0xa162a1525291)) = box34449_12_gram30_run40 := by decide +kernel

private theorem box34449_12_gram30_run : box34449_12_gram29_left.bind (run row34449Orientation.signs 43 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a18691321086a565a185916591a2612180a39896a5a19596746574a764759381938093a953a45354915391904194319031) = box34449_12_gram30_run40 :=
  run_from_eq row34449Orientation.signs 8 35 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a18691321086a565a185916591a2612180a39896a5a19596746574a764759381938093a953a45354915391904194319031 box34449_12_gram30_run0_eq (run_from_eq row34449Orientation.signs 8 27 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a18691321086a565a185916591a2612180a39896a5a19596746574a76475938193 box34449_12_gram30_run8_eq (run_from_eq row34449Orientation.signs 8 19 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a18691321086a565a185916591a2612180 box34449_12_gram30_run16_eq (run_from_eq row34449Orientation.signs 8 11 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a1 box34449_12_gram30_run24_eq (run_from_eq row34449Orientation.signs 8 3 0xa162a1525291a2819281a261826152612180824082a6 box34449_12_gram30_run32_eq (box34449_12_gram30_run40_eq)))))

def box34449_12_gram30 : Tree 11 := .close 43 0xa162a1525291a2819281a261826152612180824082a642a6a195a27392738273a953a75386a18691321086a565a185916591a2612180a39896a5a19596746574a764759381938093a953a45354915391904194319031
private theorem box34449_12_gram30_checked : box34449_12_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram30_run (by decide +kernel)

private def box34449_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram29_right.bind (run row34449Orientation.signs 8 0x108381a28072a15252919281a2618261218082a6a273864386a1a2612180a2105210a087a195a76484938193a0938093a953a753a4535491539190419431))).map Grid.toRows)
private def box34449_12_gram31_run0 : Option (Grid 11) := box34449_12_gram31_run0Rows.map Grid.ofRows
private theorem box34449_12_gram31_run0_eq : (box34449_12_gram29_right.bind (run row34449Orientation.signs 8 0x108381a28072a15252919281a2618261218082a6a273864386a1a2612180a2105210a087a195a76484938193a0938093a953a753a4535491539190419431)) = box34449_12_gram31_run0 := by decide +kernel

private def box34449_12_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram31_run0.bind (run row34449Orientation.signs 8 0x108381a28072a15252919281a2618261218082a6a273864386a1a2612180a2105210a087a195a76484938193a093))).map Grid.toRows)
private def box34449_12_gram31_run8 : Option (Grid 11) := box34449_12_gram31_run8Rows.map Grid.ofRows
private theorem box34449_12_gram31_run8_eq : (box34449_12_gram31_run0.bind (run row34449Orientation.signs 8 0x108381a28072a15252919281a2618261218082a6a273864386a1a2612180a2105210a087a195a76484938193a093)) = box34449_12_gram31_run8 := by decide +kernel

private def box34449_12_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram31_run8.bind (run row34449Orientation.signs 8 0x108381a28072a15252919281a2618261218082a6a273864386a1a2612180))).map Grid.toRows)
private def box34449_12_gram31_run16 : Option (Grid 11) := box34449_12_gram31_run16Rows.map Grid.ofRows
private theorem box34449_12_gram31_run16_eq : (box34449_12_gram31_run8.bind (run row34449Orientation.signs 8 0x108381a28072a15252919281a2618261218082a6a273864386a1a2612180)) = box34449_12_gram31_run16 := by decide +kernel

private def box34449_12_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram31_run16.bind (run row34449Orientation.signs 7 0x108381a28072a15252919281a261))).map Grid.toRows)
private def box34449_12_gram31_run24 : Option (Grid 11) := box34449_12_gram31_run24Rows.map Grid.ofRows
private theorem box34449_12_gram31_run24_eq : (box34449_12_gram31_run16.bind (run row34449Orientation.signs 7 0x108381a28072a15252919281a261)) = box34449_12_gram31_run24 := by decide +kernel

private theorem box34449_12_gram31_run : box34449_12_gram29_right.bind (run row34449Orientation.signs 31 0x108381a28072a15252919281a2618261218082a6a273864386a1a2612180a2105210a087a195a76484938193a0938093a953a753a4535491539190419431) = box34449_12_gram31_run24 :=
  run_from_eq row34449Orientation.signs 8 23 0x108381a28072a15252919281a2618261218082a6a273864386a1a2612180a2105210a087a195a76484938193a0938093a953a753a4535491539190419431 box34449_12_gram31_run0_eq (run_from_eq row34449Orientation.signs 8 15 0x108381a28072a15252919281a2618261218082a6a273864386a1a2612180a2105210a087a195a76484938193a093 box34449_12_gram31_run8_eq (run_from_eq row34449Orientation.signs 8 7 0x108381a28072a15252919281a2618261218082a6a273864386a1a2612180 box34449_12_gram31_run16_eq (box34449_12_gram31_run24_eq)))

def box34449_12_gram31 : Tree 11 := .close 31 0x108381a28072a15252919281a2618261218082a6a273864386a1a2612180a2105210a087a195a76484938193a0938093a953a753a4535491539190419431
private theorem box34449_12_gram31_checked : box34449_12_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram31_run (by decide +kernel)

def box34449_12_gram29 : Tree 11 := .split 18 0x8273706276816081321021808793759382735041a39873988093a9538491549190419431 1 9 (94175265809088) box34449_12_gram30 box34449_12_gram31
private theorem box34449_12_gram29_checked : box34449_12_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram29_run box34449_12_gram29_left_eq box34449_12_gram29_right_eq box34449_12_gram30_checked box34449_12_gram31_checked

private def box34449_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram28_right.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a59674657465a17681a195a98571948793859375938193809370935491539194319031))).map Grid.toRows)
private def box34449_12_gram32_run0 : Option (Grid 11) := box34449_12_gram32_run0Rows.map Grid.ofRows
private theorem box34449_12_gram32_run0_eq : (box34449_12_gram28_right.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a59674657465a17681a195a98571948793859375938193809370935491539194319031)) = box34449_12_gram32_run0 := by decide +kernel

private def box34449_12_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram32_run0.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a59674657465a17681a195a985719487938593))).map Grid.toRows)
private def box34449_12_gram32_run8 : Option (Grid 11) := box34449_12_gram32_run8Rows.map Grid.ofRows
private theorem box34449_12_gram32_run8_eq : (box34449_12_gram32_run0.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a59674657465a17681a195a985719487938593)) = box34449_12_gram32_run8 := by decide +kernel

private def box34449_12_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram32_run8.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a59674))).map Grid.toRows)
private def box34449_12_gram32_run16 : Option (Grid 11) := box34449_12_gram32_run16Rows.map Grid.ofRows
private theorem box34449_12_gram32_run16_eq : (box34449_12_gram32_run8.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a59674)) = box34449_12_gram32_run16 := by decide +kernel

private def box34449_12_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram32_run16.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_12_gram32_run24 : Option (Grid 11) := box34449_12_gram32_run24Rows.map Grid.ofRows
private theorem box34449_12_gram32_run24_eq : (box34449_12_gram32_run16.bind (run row34449Orientation.signs 1 0x7064)) = box34449_12_gram32_run24 := by decide +kernel

private theorem box34449_12_gram32_run : box34449_12_gram28_right.bind (run row34449Orientation.signs 25 0x70646072706276919681608196a586a59674657465a17681a195a98571948793859375938193809370935491539194319031) = box34449_12_gram32_run24 :=
  run_from_eq row34449Orientation.signs 8 17 0x70646072706276919681608196a586a59674657465a17681a195a98571948793859375938193809370935491539194319031 box34449_12_gram32_run0_eq (run_from_eq row34449Orientation.signs 8 9 0x70646072706276919681608196a586a59674657465a17681a195a985719487938593 box34449_12_gram32_run8_eq (run_from_eq row34449Orientation.signs 8 1 0x70646072706276919681608196a586a59674 box34449_12_gram32_run16_eq (box34449_12_gram32_run24_eq)))

def box34449_12_gram32 : Tree 11 := .close 25 0x70646072706276919681608196a586a59674657465a17681a195a98571948793859375938193809370935491539194319031
private theorem box34449_12_gram32_checked : box34449_12_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram32_run (by decide +kernel)

def box34449_12_gram28 : Tree 11 := .split 0 0x0 3 9 (-109415545601646) box34449_12_gram29 box34449_12_gram32
private theorem box34449_12_gram28_checked : box34449_12_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram28_run box34449_12_gram28_left_eq box34449_12_gram28_right_eq box34449_12_gram29_checked box34449_12_gram32_checked

def box34449_12_gram26 : Tree 11 := .split 2 0xa7988793 1 9 (87961694398547) box34449_12_gram27 box34449_12_gram28
private theorem box34449_12_gram26_checked : box34449_12_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram26_run box34449_12_gram26_left_eq box34449_12_gram26_right_eq box34449_12_gram27_checked box34449_12_gram28_checked

def box34449_12_gram22 : Tree 11 := .split 5 0xa083a985809385919041 3 9 (-118442253983661) box34449_12_gram23 box34449_12_gram26
private theorem box34449_12_gram22_checked : box34449_12_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram22_run box34449_12_gram22_left_eq box34449_12_gram22_right_eq box34449_12_gram23_checked box34449_12_gram26_checked

def box34449_12_gram14 : Tree 11 := .split 2 0x85738793 1 9 (75534551577465) box34449_12_gram15 box34449_12_gram22
private theorem box34449_12_gram14_checked : box34449_12_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram14_run box34449_12_gram14_left_eq box34449_12_gram14_right_eq box34449_12_gram15_checked box34449_12_gram22_checked

def box34449_12_gram12 : Tree 11 := .split 2 0xa3989341 3 9 (-136495670747691) box34449_12_gram13 box34449_12_gram14
private theorem box34449_12_gram12_checked : box34449_12_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram12_run box34449_12_gram12_left_eq box34449_12_gram12_right_eq box34449_12_gram13_checked box34449_12_gram14_checked

def box34449_12_gram2 : Tree 11 := .split 3 0x7593a9539043 1 9 (50680265935300) box34449_12_gram3 box34449_12_gram12
private theorem box34449_12_gram2_checked : box34449_12_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram2_run box34449_12_gram2_left_eq box34449_12_gram2_right_eq box34449_12_gram3_checked box34449_12_gram12_checked

private def box34449_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram1_right.bind (run row34449Orientation.signs 2 0x71957593))).map Grid.toRows)
private def box34449_12_gram33_run0 : Option (Grid 11) := box34449_12_gram33_run0Rows.map Grid.ofRows
private theorem box34449_12_gram33_run0_eq : (box34449_12_gram1_right.bind (run row34449Orientation.signs 2 0x71957593)) = box34449_12_gram33_run0 := by decide +kernel

private theorem box34449_12_gram33_run : box34449_12_gram1_right.bind (run row34449Orientation.signs 2 0x71957593) = box34449_12_gram33_run0 :=
  box34449_12_gram33_run0_eq

private def box34449_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram33_run0 0 0 3 9 (-50680265935301) false).map Grid.toRows)
private def box34449_12_gram33_left : Option (Grid 11) := box34449_12_gram33_leftRows.map Grid.ofRows
private theorem box34449_12_gram33_left_eq : splitChild? row34449Orientation.signs box34449_12_gram33_run0 0 0 3 9 (-50680265935301) false = box34449_12_gram33_left := by decide +kernel

private def box34449_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram33_run0 0 0 3 9 (-50680265935301) true).map Grid.toRows)
private def box34449_12_gram33_right : Option (Grid 11) := box34449_12_gram33_rightRows.map Grid.ofRows
private theorem box34449_12_gram33_right_eq : splitChild? row34449Orientation.signs box34449_12_gram33_run0 0 0 3 9 (-50680265935301) true = box34449_12_gram33_right := by decide +kernel

private def box34449_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram33_left.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_12_gram34_run0 : Option (Grid 11) := box34449_12_gram34_run0Rows.map Grid.ofRows
private theorem box34449_12_gram34_run0_eq : (box34449_12_gram33_left.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_12_gram34_run0 := by decide +kernel

private theorem box34449_12_gram34_run : box34449_12_gram33_left.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_12_gram34_run0 :=
  box34449_12_gram34_run0_eq

private def box34449_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram34_run0 0 0 1 9 (50680265935300) false).map Grid.toRows)
private def box34449_12_gram34_left : Option (Grid 11) := box34449_12_gram34_leftRows.map Grid.ofRows
private theorem box34449_12_gram34_left_eq : splitChild? row34449Orientation.signs box34449_12_gram34_run0 0 0 1 9 (50680265935300) false = box34449_12_gram34_left := by decide +kernel

private def box34449_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram34_run0 0 0 1 9 (50680265935300) true).map Grid.toRows)
private def box34449_12_gram34_right : Option (Grid 11) := box34449_12_gram34_rightRows.map Grid.ofRows
private theorem box34449_12_gram34_right_eq : splitChild? row34449Orientation.signs box34449_12_gram34_run0 0 0 1 9 (50680265935300) true = box34449_12_gram34_right := by decide +kernel

private def box34449_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram34_left.bind (run row34449Orientation.signs 8 0x31203297736421939273639196713290764092309073705360727691968186715041903170317195967490435043549196419431))).map Grid.toRows)
private def box34449_12_gram35_run0 : Option (Grid 11) := box34449_12_gram35_run0Rows.map Grid.ofRows
private theorem box34449_12_gram35_run0_eq : (box34449_12_gram34_left.bind (run row34449Orientation.signs 8 0x31203297736421939273639196713290764092309073705360727691968186715041903170317195967490435043549196419431)) = box34449_12_gram35_run0 := by decide +kernel

private def box34449_12_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram35_run0.bind (run row34449Orientation.signs 8 0x312032977364219392736391967132907640923090737053607276919681867150419031))).map Grid.toRows)
private def box34449_12_gram35_run8 : Option (Grid 11) := box34449_12_gram35_run8Rows.map Grid.ofRows
private theorem box34449_12_gram35_run8_eq : (box34449_12_gram35_run0.bind (run row34449Orientation.signs 8 0x312032977364219392736391967132907640923090737053607276919681867150419031)) = box34449_12_gram35_run8 := by decide +kernel

private def box34449_12_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram35_run8.bind (run row34449Orientation.signs 8 0x3120329773642193927363919671329076409230))).map Grid.toRows)
private def box34449_12_gram35_run16 : Option (Grid 11) := box34449_12_gram35_run16Rows.map Grid.ofRows
private theorem box34449_12_gram35_run16_eq : (box34449_12_gram35_run8.bind (run row34449Orientation.signs 8 0x3120329773642193927363919671329076409230)) = box34449_12_gram35_run16 := by decide +kernel

private def box34449_12_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram35_run16.bind (run row34449Orientation.signs 2 0x31203297))).map Grid.toRows)
private def box34449_12_gram35_run24 : Option (Grid 11) := box34449_12_gram35_run24Rows.map Grid.ofRows
private theorem box34449_12_gram35_run24_eq : (box34449_12_gram35_run16.bind (run row34449Orientation.signs 2 0x31203297)) = box34449_12_gram35_run24 := by decide +kernel

private theorem box34449_12_gram35_run : box34449_12_gram34_left.bind (run row34449Orientation.signs 26 0x31203297736421939273639196713290764092309073705360727691968186715041903170317195967490435043549196419431) = box34449_12_gram35_run24 :=
  run_from_eq row34449Orientation.signs 8 18 0x31203297736421939273639196713290764092309073705360727691968186715041903170317195967490435043549196419431 box34449_12_gram35_run0_eq (run_from_eq row34449Orientation.signs 8 10 0x312032977364219392736391967132907640923090737053607276919681867150419031 box34449_12_gram35_run8_eq (run_from_eq row34449Orientation.signs 8 2 0x3120329773642193927363919671329076409230 box34449_12_gram35_run16_eq (box34449_12_gram35_run24_eq)))

def box34449_12_gram35 : Tree 11 := .close 26 0x31203297736421939273639196713290764092309073705360727691968186715041903170317195967490435043549196419431
private theorem box34449_12_gram35_checked : box34449_12_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram35_run (by decide +kernel)

private def box34449_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram34_right.bind (run row34449Orientation.signs 2 0x90439431))).map Grid.toRows)
private def box34449_12_gram36_run0 : Option (Grid 11) := box34449_12_gram36_run0Rows.map Grid.ofRows
private theorem box34449_12_gram36_run0_eq : (box34449_12_gram34_right.bind (run row34449Orientation.signs 2 0x90439431)) = box34449_12_gram36_run0 := by decide +kernel

private theorem box34449_12_gram36_run : box34449_12_gram34_right.bind (run row34449Orientation.signs 2 0x90439431) = box34449_12_gram36_run0 :=
  box34449_12_gram36_run0_eq

private def box34449_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram36_run0 0 0 1 9 (75534551577465) false).map Grid.toRows)
private def box34449_12_gram36_left : Option (Grid 11) := box34449_12_gram36_leftRows.map Grid.ofRows
private theorem box34449_12_gram36_left_eq : splitChild? row34449Orientation.signs box34449_12_gram36_run0 0 0 1 9 (75534551577465) false = box34449_12_gram36_left := by decide +kernel

private def box34449_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram36_run0 0 0 1 9 (75534551577465) true).map Grid.toRows)
private def box34449_12_gram36_right : Option (Grid 11) := box34449_12_gram36_rightRows.map Grid.ofRows
private theorem box34449_12_gram36_right_eq : splitChild? row34449Orientation.signs box34449_12_gram36_run0 0 0 1 9 (75534551577465) true = box34449_12_gram36_right := by decide +kernel

private def box34449_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram36_left.bind (run row34449Orientation.signs 8 0x10868176807686a58073607286917691659196717640734065a87064607270328691769196818671967470538791768150417194859154915091964194319031))).map Grid.toRows)
private def box34449_12_gram37_run0 : Option (Grid 11) := box34449_12_gram37_run0Rows.map Grid.ofRows
private theorem box34449_12_gram37_run0_eq : (box34449_12_gram36_left.bind (run row34449Orientation.signs 8 0x10868176807686a58073607286917691659196717640734065a87064607270328691769196818671967470538791768150417194859154915091964194319031)) = box34449_12_gram37_run0 := by decide +kernel

private def box34449_12_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram37_run0.bind (run row34449Orientation.signs 8 0x10868176807686a58073607286917691659196717640734065a870646072703286917691968186719674705387917681))).map Grid.toRows)
private def box34449_12_gram37_run8 : Option (Grid 11) := box34449_12_gram37_run8Rows.map Grid.ofRows
private theorem box34449_12_gram37_run8_eq : (box34449_12_gram37_run0.bind (run row34449Orientation.signs 8 0x10868176807686a58073607286917691659196717640734065a870646072703286917691968186719674705387917681)) = box34449_12_gram37_run8 := by decide +kernel

private def box34449_12_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram37_run8.bind (run row34449Orientation.signs 8 0x10868176807686a58073607286917691659196717640734065a8706460727032))).map Grid.toRows)
private def box34449_12_gram37_run16 : Option (Grid 11) := box34449_12_gram37_run16Rows.map Grid.ofRows
private theorem box34449_12_gram37_run16_eq : (box34449_12_gram37_run8.bind (run row34449Orientation.signs 8 0x10868176807686a58073607286917691659196717640734065a8706460727032)) = box34449_12_gram37_run16 := by decide +kernel

private def box34449_12_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram37_run16.bind (run row34449Orientation.signs 8 0x10868176807686a58073607286917691))).map Grid.toRows)
private def box34449_12_gram37_run24 : Option (Grid 11) := box34449_12_gram37_run24Rows.map Grid.ofRows
private theorem box34449_12_gram37_run24_eq : (box34449_12_gram37_run16.bind (run row34449Orientation.signs 8 0x10868176807686a58073607286917691)) = box34449_12_gram37_run24 := by decide +kernel

private theorem box34449_12_gram37_run : box34449_12_gram36_left.bind (run row34449Orientation.signs 32 0x10868176807686a58073607286917691659196717640734065a87064607270328691769196818671967470538791768150417194859154915091964194319031) = box34449_12_gram37_run24 :=
  run_from_eq row34449Orientation.signs 8 24 0x10868176807686a58073607286917691659196717640734065a87064607270328691769196818671967470538791768150417194859154915091964194319031 box34449_12_gram37_run0_eq (run_from_eq row34449Orientation.signs 8 16 0x10868176807686a58073607286917691659196717640734065a870646072703286917691968186719674705387917681 box34449_12_gram37_run8_eq (run_from_eq row34449Orientation.signs 8 8 0x10868176807686a58073607286917691659196717640734065a8706460727032 box34449_12_gram37_run16_eq (box34449_12_gram37_run24_eq)))

def box34449_12_gram37 : Tree 11 := .close 32 0x10868176807686a58073607286917691659196717640734065a87064607270328691769196818671967470538791768150417194859154915091964194319031
private theorem box34449_12_gram37_checked : box34449_12_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram37_run (by decide +kernel)

private def box34449_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram36_right.bind (run row34449Orientation.signs 2 0x90419431))).map Grid.toRows)
private def box34449_12_gram38_run0 : Option (Grid 11) := box34449_12_gram38_run0Rows.map Grid.ofRows
private theorem box34449_12_gram38_run0_eq : (box34449_12_gram36_right.bind (run row34449Orientation.signs 2 0x90419431)) = box34449_12_gram38_run0 := by decide +kernel

private theorem box34449_12_gram38_run : box34449_12_gram36_right.bind (run row34449Orientation.signs 2 0x90419431) = box34449_12_gram38_run0 :=
  box34449_12_gram38_run0_eq

private def box34449_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram38_run0 0 0 3 9 (-75534551577466) false).map Grid.toRows)
private def box34449_12_gram38_left : Option (Grid 11) := box34449_12_gram38_leftRows.map Grid.ofRows
private theorem box34449_12_gram38_left_eq : splitChild? row34449Orientation.signs box34449_12_gram38_run0 0 0 3 9 (-75534551577466) false = box34449_12_gram38_left := by decide +kernel

private def box34449_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram38_run0 0 0 3 9 (-75534551577466) true).map Grid.toRows)
private def box34449_12_gram38_right : Option (Grid 11) := box34449_12_gram38_rightRows.map Grid.ofRows
private theorem box34449_12_gram38_right_eq : splitChild? row34449Orientation.signs box34449_12_gram38_run0 0 0 3 9 (-75534551577466) true = box34449_12_gram38_right := by decide +kernel

private def box34449_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram38_left.bind (run row34449Orientation.signs 2 0x76818793))).map Grid.toRows)
private def box34449_12_gram39_run0 : Option (Grid 11) := box34449_12_gram39_run0Rows.map Grid.ofRows
private theorem box34449_12_gram39_run0_eq : (box34449_12_gram38_left.bind (run row34449Orientation.signs 2 0x76818793)) = box34449_12_gram39_run0 := by decide +kernel

private theorem box34449_12_gram39_run : box34449_12_gram38_left.bind (run row34449Orientation.signs 2 0x76818793) = box34449_12_gram39_run0 :=
  box34449_12_gram39_run0_eq

private def box34449_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram39_run0 0 0 1 9 (87961694398547) false).map Grid.toRows)
private def box34449_12_gram39_left : Option (Grid 11) := box34449_12_gram39_leftRows.map Grid.ofRows
private theorem box34449_12_gram39_left_eq : splitChild? row34449Orientation.signs box34449_12_gram39_run0 0 0 1 9 (87961694398547) false = box34449_12_gram39_left := by decide +kernel

private def box34449_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram39_run0 0 0 1 9 (87961694398547) true).map Grid.toRows)
private def box34449_12_gram39_right : Option (Grid 11) := box34449_12_gram39_rightRows.map Grid.ofRows
private theorem box34449_12_gram39_right_eq : splitChild? row34449Orientation.signs box34449_12_gram39_run0 0 0 1 9 (87961694398547) true = box34449_12_gram39_right := by decide +kernel

private def box34449_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram39_left.bind (run row34449Orientation.signs 8 0x539885a686a58691859165919681867196a5a98571949674819365438591549153919431))).map Grid.toRows)
private def box34449_12_gram40_run0 : Option (Grid 11) := box34449_12_gram40_run0Rows.map Grid.ofRows
private theorem box34449_12_gram40_run0_eq : (box34449_12_gram39_left.bind (run row34449Orientation.signs 8 0x539885a686a58691859165919681867196a5a98571949674819365438591549153919431)) = box34449_12_gram40_run0 := by decide +kernel

private def box34449_12_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram40_run0.bind (run row34449Orientation.signs 8 0x539885a686a58691859165919681867196a5a985))).map Grid.toRows)
private def box34449_12_gram40_run8 : Option (Grid 11) := box34449_12_gram40_run8Rows.map Grid.ofRows
private theorem box34449_12_gram40_run8_eq : (box34449_12_gram40_run0.bind (run row34449Orientation.signs 8 0x539885a686a58691859165919681867196a5a985)) = box34449_12_gram40_run8 := by decide +kernel

private def box34449_12_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram40_run8.bind (run row34449Orientation.signs 2 0x539885a6))).map Grid.toRows)
private def box34449_12_gram40_run16 : Option (Grid 11) := box34449_12_gram40_run16Rows.map Grid.ofRows
private theorem box34449_12_gram40_run16_eq : (box34449_12_gram40_run8.bind (run row34449Orientation.signs 2 0x539885a6)) = box34449_12_gram40_run16 := by decide +kernel

private theorem box34449_12_gram40_run : box34449_12_gram39_left.bind (run row34449Orientation.signs 18 0x539885a686a58691859165919681867196a5a98571949674819365438591549153919431) = box34449_12_gram40_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x539885a686a58691859165919681867196a5a98571949674819365438591549153919431 box34449_12_gram40_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x539885a686a58691859165919681867196a5a985 box34449_12_gram40_run8_eq (box34449_12_gram40_run16_eq))

def box34449_12_gram40 : Tree 11 := .close 18 0x539885a686a58691859165919681867196a5a98571949674819365438591549153919431
private theorem box34449_12_gram40_checked : box34449_12_gram40.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram40_run (by decide +kernel)

private def box34449_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram39_right.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a5a98596746574607276818671719485937593819371938093709354915391a98194319031))).map Grid.toRows)
private def box34449_12_gram41_run0 : Option (Grid 11) := box34449_12_gram41_run0Rows.map Grid.ofRows
private theorem box34449_12_gram41_run0_eq : (box34449_12_gram39_right.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a5a98596746574607276818671719485937593819371938093709354915391a98194319031)) = box34449_12_gram41_run0 := by decide +kernel

private def box34449_12_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram41_run0.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a5a985967465746072768186717194859375938193))).map Grid.toRows)
private def box34449_12_gram41_run8 : Option (Grid 11) := box34449_12_gram41_run8Rows.map Grid.ofRows
private theorem box34449_12_gram41_run8_eq : (box34449_12_gram41_run0.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a5a985967465746072768186717194859375938193)) = box34449_12_gram41_run8 := by decide +kernel

private def box34449_12_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram41_run8.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a5a9859674))).map Grid.toRows)
private def box34449_12_gram41_run16 : Option (Grid 11) := box34449_12_gram41_run16Rows.map Grid.ofRows
private theorem box34449_12_gram41_run16_eq : (box34449_12_gram41_run8.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a5a9859674)) = box34449_12_gram41_run16 := by decide +kernel

private def box34449_12_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram41_run16.bind (run row34449Orientation.signs 2 0x70646072))).map Grid.toRows)
private def box34449_12_gram41_run24 : Option (Grid 11) := box34449_12_gram41_run24Rows.map Grid.ofRows
private theorem box34449_12_gram41_run24_eq : (box34449_12_gram41_run16.bind (run row34449Orientation.signs 2 0x70646072)) = box34449_12_gram41_run24 := by decide +kernel

private theorem box34449_12_gram41_run : box34449_12_gram39_right.bind (run row34449Orientation.signs 26 0x70646072706276919681608196a586a5a98596746574607276818671719485937593819371938093709354915391a98194319031) = box34449_12_gram41_run24 :=
  run_from_eq row34449Orientation.signs 8 18 0x70646072706276919681608196a586a5a98596746574607276818671719485937593819371938093709354915391a98194319031 box34449_12_gram41_run0_eq (run_from_eq row34449Orientation.signs 8 10 0x70646072706276919681608196a586a5a985967465746072768186717194859375938193 box34449_12_gram41_run8_eq (run_from_eq row34449Orientation.signs 8 2 0x70646072706276919681608196a586a5a9859674 box34449_12_gram41_run16_eq (box34449_12_gram41_run24_eq)))

def box34449_12_gram41 : Tree 11 := .close 26 0x70646072706276919681608196a586a5a98596746574607276818671719485937593819371938093709354915391a98194319031
private theorem box34449_12_gram41_checked : box34449_12_gram41.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram41_run (by decide +kernel)

def box34449_12_gram39 : Tree 11 := .split 2 0x76818793 1 9 (87961694398547) box34449_12_gram40 box34449_12_gram41
private theorem box34449_12_gram39_checked : box34449_12_gram39.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram39_run box34449_12_gram39_left_eq box34449_12_gram39_right_eq box34449_12_gram40_checked box34449_12_gram41_checked

private def box34449_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram38_right.bind (run row34449Orientation.signs 8 0x2140213042103210429721939273329092309273907394319031))).map Grid.toRows)
private def box34449_12_gram42_run0 : Option (Grid 11) := box34449_12_gram42_run0Rows.map Grid.ofRows
private theorem box34449_12_gram42_run0_eq : (box34449_12_gram38_right.bind (run row34449Orientation.signs 8 0x2140213042103210429721939273329092309273907394319031)) = box34449_12_gram42_run0 := by decide +kernel

private def box34449_12_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram42_run0.bind (run row34449Orientation.signs 5 0x21402130421032104297))).map Grid.toRows)
private def box34449_12_gram42_run8 : Option (Grid 11) := box34449_12_gram42_run8Rows.map Grid.ofRows
private theorem box34449_12_gram42_run8_eq : (box34449_12_gram42_run0.bind (run row34449Orientation.signs 5 0x21402130421032104297)) = box34449_12_gram42_run8 := by decide +kernel

private theorem box34449_12_gram42_run : box34449_12_gram38_right.bind (run row34449Orientation.signs 13 0x2140213042103210429721939273329092309273907394319031) = box34449_12_gram42_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x2140213042103210429721939273329092309273907394319031 box34449_12_gram42_run0_eq (box34449_12_gram42_run8_eq)

def box34449_12_gram42 : Tree 11 := .close 13 0x2140213042103210429721939273329092309273907394319031
private theorem box34449_12_gram42_checked : box34449_12_gram42.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram42_run (by decide +kernel)

def box34449_12_gram38 : Tree 11 := .split 2 0x90419431 3 9 (-75534551577466) box34449_12_gram39 box34449_12_gram42
private theorem box34449_12_gram38_checked : box34449_12_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram38_run box34449_12_gram38_left_eq box34449_12_gram38_right_eq box34449_12_gram39_checked box34449_12_gram42_checked

def box34449_12_gram36 : Tree 11 := .split 2 0x90439431 1 9 (75534551577465) box34449_12_gram37 box34449_12_gram38
private theorem box34449_12_gram36_checked : box34449_12_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram36_run box34449_12_gram36_left_eq box34449_12_gram36_right_eq box34449_12_gram37_checked box34449_12_gram38_checked

def box34449_12_gram34 : Tree 11 := .split 3 0x857376818793 1 9 (50680265935300) box34449_12_gram35 box34449_12_gram36
private theorem box34449_12_gram34_checked : box34449_12_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram34_run box34449_12_gram34_left_eq box34449_12_gram34_right_eq box34449_12_gram35_checked box34449_12_gram36_checked

private def box34449_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram33_right.bind (run row34449Orientation.signs 8 0x85a686a5857365438791549186716571537194317340913071937093879190317195917587937593907390439431))).map Grid.toRows)
private def box34449_12_gram43_run0 : Option (Grid 11) := box34449_12_gram43_run0Rows.map Grid.ofRows
private theorem box34449_12_gram43_run0_eq : (box34449_12_gram33_right.bind (run row34449Orientation.signs 8 0x85a686a5857365438791549186716571537194317340913071937093879190317195917587937593907390439431)) = box34449_12_gram43_run0 := by decide +kernel

private def box34449_12_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram43_run0.bind (run row34449Orientation.signs 8 0x85a686a58573654387915491867165715371943173409130719370938791))).map Grid.toRows)
private def box34449_12_gram43_run8 : Option (Grid 11) := box34449_12_gram43_run8Rows.map Grid.ofRows
private theorem box34449_12_gram43_run8_eq : (box34449_12_gram43_run0.bind (run row34449Orientation.signs 8 0x85a686a58573654387915491867165715371943173409130719370938791)) = box34449_12_gram43_run8 := by decide +kernel

private def box34449_12_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram43_run8.bind (run row34449Orientation.signs 7 0x85a686a585736543879154918671))).map Grid.toRows)
private def box34449_12_gram43_run16 : Option (Grid 11) := box34449_12_gram43_run16Rows.map Grid.ofRows
private theorem box34449_12_gram43_run16_eq : (box34449_12_gram43_run8.bind (run row34449Orientation.signs 7 0x85a686a585736543879154918671)) = box34449_12_gram43_run16 := by decide +kernel

private theorem box34449_12_gram43_run : box34449_12_gram33_right.bind (run row34449Orientation.signs 23 0x85a686a5857365438791549186716571537194317340913071937093879190317195917587937593907390439431) = box34449_12_gram43_run16 :=
  run_from_eq row34449Orientation.signs 8 15 0x85a686a5857365438791549186716571537194317340913071937093879190317195917587937593907390439431 box34449_12_gram43_run0_eq (run_from_eq row34449Orientation.signs 8 7 0x85a686a58573654387915491867165715371943173409130719370938791 box34449_12_gram43_run8_eq (box34449_12_gram43_run16_eq))

def box34449_12_gram43 : Tree 11 := .close 23 0x85a686a5857365438791549186716571537194317340913071937093879190317195917587937593907390439431
private theorem box34449_12_gram43_checked : box34449_12_gram43.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram43_run (by decide +kernel)

def box34449_12_gram33 : Tree 11 := .split 2 0x71957593 3 9 (-50680265935301) box34449_12_gram34 box34449_12_gram43
private theorem box34449_12_gram33_checked : box34449_12_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram33_run box34449_12_gram33_left_eq box34449_12_gram33_right_eq box34449_12_gram34_checked box34449_12_gram43_checked

def box34449_12_gram1 : Tree 11 := .split 0 0x0 3 9 (-100388837219631) box34449_12_gram2 box34449_12_gram33
private theorem box34449_12_gram1_checked : box34449_12_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram1_run box34449_12_gram1_left_eq box34449_12_gram1_right_eq box34449_12_gram2_checked box34449_12_gram33_checked

private def box34449_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram0_right.bind (run row34449Orientation.signs 1 0xa981))).map Grid.toRows)
private def box34449_12_gram44_run0 : Option (Grid 11) := box34449_12_gram44_run0Rows.map Grid.ofRows
private theorem box34449_12_gram44_run0_eq : (box34449_12_gram0_right.bind (run row34449Orientation.signs 1 0xa981)) = box34449_12_gram44_run0 := by decide +kernel

private theorem box34449_12_gram44_run : box34449_12_gram0_right.bind (run row34449Orientation.signs 1 0xa981) = box34449_12_gram44_run0 :=
  box34449_12_gram44_run0_eq

private def box34449_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram44_run0 0 0 3 9 (-79488364531877) false).map Grid.toRows)
private def box34449_12_gram44_left : Option (Grid 11) := box34449_12_gram44_leftRows.map Grid.ofRows
private theorem box34449_12_gram44_left_eq : splitChild? row34449Orientation.signs box34449_12_gram44_run0 0 0 3 9 (-79488364531877) false = box34449_12_gram44_left := by decide +kernel

private def box34449_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram44_run0 0 0 3 9 (-79488364531877) true).map Grid.toRows)
private def box34449_12_gram44_right : Option (Grid 11) := box34449_12_gram44_rightRows.map Grid.ofRows
private theorem box34449_12_gram44_right_eq : splitChild? row34449Orientation.signs box34449_12_gram44_run0 0 0 3 9 (-79488364531877) true = box34449_12_gram44_right := by decide +kernel

private def box34449_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram44_left.bind (run row34449Orientation.signs 1 0x9043))).map Grid.toRows)
private def box34449_12_gram45_run0 : Option (Grid 11) := box34449_12_gram45_run0Rows.map Grid.ofRows
private theorem box34449_12_gram45_run0_eq : (box34449_12_gram44_left.bind (run row34449Orientation.signs 1 0x9043)) = box34449_12_gram45_run0 := by decide +kernel

private theorem box34449_12_gram45_run : box34449_12_gram44_left.bind (run row34449Orientation.signs 1 0x9043) = box34449_12_gram45_run0 :=
  box34449_12_gram45_run0_eq

private def box34449_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram45_run0 0 0 1 9 (142668457966571) false).map Grid.toRows)
private def box34449_12_gram45_left : Option (Grid 11) := box34449_12_gram45_leftRows.map Grid.ofRows
private theorem box34449_12_gram45_left_eq : splitChild? row34449Orientation.signs box34449_12_gram45_run0 0 0 1 9 (142668457966571) false = box34449_12_gram45_left := by decide +kernel

private def box34449_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram45_run0 0 0 1 9 (142668457966571) true).map Grid.toRows)
private def box34449_12_gram45_right : Option (Grid 11) := box34449_12_gram45_rightRows.map Grid.ofRows
private theorem box34449_12_gram45_right_eq : splitChild? row34449Orientation.signs box34449_12_gram45_run0 0 0 1 9 (142668457966571) true = box34449_12_gram45_right := by decide +kernel

private def box34449_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram45_left.bind (run row34449Orientation.signs 4 0x86a1a19590419431))).map Grid.toRows)
private def box34449_12_gram46_run0 : Option (Grid 11) := box34449_12_gram46_run0Rows.map Grid.ofRows
private theorem box34449_12_gram46_run0_eq : (box34449_12_gram45_left.bind (run row34449Orientation.signs 4 0x86a1a19590419431)) = box34449_12_gram46_run0 := by decide +kernel

private theorem box34449_12_gram46_run : box34449_12_gram45_left.bind (run row34449Orientation.signs 4 0x86a1a19590419431) = box34449_12_gram46_run0 :=
  box34449_12_gram46_run0_eq

private def box34449_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram46_run0 0 0 3 9 (-110238984013820) false).map Grid.toRows)
private def box34449_12_gram46_left : Option (Grid 11) := box34449_12_gram46_leftRows.map Grid.ofRows
private theorem box34449_12_gram46_left_eq : splitChild? row34449Orientation.signs box34449_12_gram46_run0 0 0 3 9 (-110238984013820) false = box34449_12_gram46_left := by decide +kernel

private def box34449_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram46_run0 0 0 3 9 (-110238984013820) true).map Grid.toRows)
private def box34449_12_gram46_right : Option (Grid 11) := box34449_12_gram46_rightRows.map Grid.ofRows
private theorem box34449_12_gram46_right_eq : splitChild? row34449Orientation.signs box34449_12_gram46_run0 0 0 3 9 (-110238984013820) true = box34449_12_gram46_right := by decide +kernel

private def box34449_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram46_left.bind (run row34449Orientation.signs 8 0x8732826132618621879021808270612032102197638763846074867382738073864391438143706276816081934190416021879084909470217063407140913032108093706286a1768160819341904194318790913073982197a1957193809370939273a95391439043934190419431))).map Grid.toRows)
private def box34449_12_gram47_run0 : Option (Grid 11) := box34449_12_gram47_run0Rows.map Grid.ofRows
private theorem box34449_12_gram47_run0_eq : (box34449_12_gram46_left.bind (run row34449Orientation.signs 8 0x8732826132618621879021808270612032102197638763846074867382738073864391438143706276816081934190416021879084909470217063407140913032108093706286a1768160819341904194318790913073982197a1957193809370939273a95391439043934190419431)) = box34449_12_gram47_run0 := by decide +kernel

private def box34449_12_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram47_run0.bind (run row34449Orientation.signs 8 0x8732826132618621879021808270612032102197638763846074867382738073864391438143706276816081934190416021879084909470217063407140913032108093706286a1768160819341904194318790913073982197a19571938093))).map Grid.toRows)
private def box34449_12_gram47_run8 : Option (Grid 11) := box34449_12_gram47_run8Rows.map Grid.ofRows
private theorem box34449_12_gram47_run8_eq : (box34449_12_gram47_run0.bind (run row34449Orientation.signs 8 0x8732826132618621879021808270612032102197638763846074867382738073864391438143706276816081934190416021879084909470217063407140913032108093706286a1768160819341904194318790913073982197a19571938093)) = box34449_12_gram47_run8 := by decide +kernel

private def box34449_12_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram47_run8.bind (run row34449Orientation.signs 8 0x8732826132618621879021808270612032102197638763846074867382738073864391438143706276816081934190416021879084909470217063407140913032108093706286a17681608193419041))).map Grid.toRows)
private def box34449_12_gram47_run16 : Option (Grid 11) := box34449_12_gram47_run16Rows.map Grid.ofRows
private theorem box34449_12_gram47_run16_eq : (box34449_12_gram47_run8.bind (run row34449Orientation.signs 8 0x8732826132618621879021808270612032102197638763846074867382738073864391438143706276816081934190416021879084909470217063407140913032108093706286a17681608193419041)) = box34449_12_gram47_run16 := by decide +kernel

private def box34449_12_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram47_run16.bind (run row34449Orientation.signs 8 0x87328261326186218790218082706120321021976387638460748673827380738643914381437062768160819341904160218790849094702170634071409130))).map Grid.toRows)
private def box34449_12_gram47_run24 : Option (Grid 11) := box34449_12_gram47_run24Rows.map Grid.ofRows
private theorem box34449_12_gram47_run24_eq : (box34449_12_gram47_run16.bind (run row34449Orientation.signs 8 0x87328261326186218790218082706120321021976387638460748673827380738643914381437062768160819341904160218790849094702170634071409130)) = box34449_12_gram47_run24 := by decide +kernel

private def box34449_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram47_run24.bind (run row34449Orientation.signs 8 0x873282613261862187902180827061203210219763876384607486738273807386439143814370627681608193419041))).map Grid.toRows)
private def box34449_12_gram47_run32 : Option (Grid 11) := box34449_12_gram47_run32Rows.map Grid.ofRows
private theorem box34449_12_gram47_run32_eq : (box34449_12_gram47_run24.bind (run row34449Orientation.signs 8 0x873282613261862187902180827061203210219763876384607486738273807386439143814370627681608193419041)) = box34449_12_gram47_run32 := by decide +kernel

private def box34449_12_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram47_run32.bind (run row34449Orientation.signs 8 0x8732826132618621879021808270612032102197638763846074867382738073))).map Grid.toRows)
private def box34449_12_gram47_run40 : Option (Grid 11) := box34449_12_gram47_run40Rows.map Grid.ofRows
private theorem box34449_12_gram47_run40_eq : (box34449_12_gram47_run32.bind (run row34449Orientation.signs 8 0x8732826132618621879021808270612032102197638763846074867382738073)) = box34449_12_gram47_run40 := by decide +kernel

private def box34449_12_gram47_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram47_run40.bind (run row34449Orientation.signs 8 0x87328261326186218790218082706120))).map Grid.toRows)
private def box34449_12_gram47_run48 : Option (Grid 11) := box34449_12_gram47_run48Rows.map Grid.ofRows
private theorem box34449_12_gram47_run48_eq : (box34449_12_gram47_run40.bind (run row34449Orientation.signs 8 0x87328261326186218790218082706120)) = box34449_12_gram47_run48 := by decide +kernel

private theorem box34449_12_gram47_run : box34449_12_gram46_left.bind (run row34449Orientation.signs 56 0x8732826132618621879021808270612032102197638763846074867382738073864391438143706276816081934190416021879084909470217063407140913032108093706286a1768160819341904194318790913073982197a1957193809370939273a95391439043934190419431) = box34449_12_gram47_run48 :=
  run_from_eq row34449Orientation.signs 8 48 0x8732826132618621879021808270612032102197638763846074867382738073864391438143706276816081934190416021879084909470217063407140913032108093706286a1768160819341904194318790913073982197a1957193809370939273a95391439043934190419431 box34449_12_gram47_run0_eq (run_from_eq row34449Orientation.signs 8 40 0x8732826132618621879021808270612032102197638763846074867382738073864391438143706276816081934190416021879084909470217063407140913032108093706286a1768160819341904194318790913073982197a19571938093 box34449_12_gram47_run8_eq (run_from_eq row34449Orientation.signs 8 32 0x8732826132618621879021808270612032102197638763846074867382738073864391438143706276816081934190416021879084909470217063407140913032108093706286a17681608193419041 box34449_12_gram47_run16_eq (run_from_eq row34449Orientation.signs 8 24 0x87328261326186218790218082706120321021976387638460748673827380738643914381437062768160819341904160218790849094702170634071409130 box34449_12_gram47_run24_eq (run_from_eq row34449Orientation.signs 8 16 0x873282613261862187902180827061203210219763876384607486738273807386439143814370627681608193419041 box34449_12_gram47_run32_eq (run_from_eq row34449Orientation.signs 8 8 0x8732826132618621879021808270612032102197638763846074867382738073 box34449_12_gram47_run40_eq (box34449_12_gram47_run48_eq))))))

def box34449_12_gram47 : Tree 11 := .close 56 0x8732826132618621879021808270612032102197638763846074867382738073864391438143706276816081934190416021879084909470217063407140913032108093706286a1768160819341904194318790913073982197a1957193809370939273a95391439043934190419431
private theorem box34449_12_gram47_checked : box34449_12_gram47.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram47_run (by decide +kernel)

private def box34449_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram46_right.bind (run row34449Orientation.signs 8 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493927380437062549160819041947050948493804370625491768160819051904194708470714050948043706254916081905190415041947084708043706254917681608190515041947084707140713080437062549176816081905190415041947084707130807370625491768160819470713080737062768160817130809390419470706276816081879375938093))).map Grid.toRows)
private def box34449_12_gram48_run0 : Option (Grid 11) := box34449_12_gram48_run0Rows.map Grid.ofRows
private theorem box34449_12_gram48_run0_eq : (box34449_12_gram46_right.bind (run row34449Orientation.signs 8 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493927380437062549160819041947050948493804370625491768160819051904194708470714050948043706254916081905190415041947084708043706254917681608190515041947084707140713080437062549176816081905190415041947084707130807370625491768160819470713080737062768160817130809390419470706276816081879375938093)) = box34449_12_gram48_run0 := by decide +kernel

private def box34449_12_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run0.bind (run row34449Orientation.signs 8 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491768160819041947071405094905484939273804370625491608190419470509484938043706254917681608190519041947084707140509480437062549160819051904150419470847080437062549176816081905150419470847071407130804370625491768160819051904150419470847071308073706254917681608194707130807370627681608171308093))).map Grid.toRows)
private def box34449_12_gram48_run8 : Option (Grid 11) := box34449_12_gram48_run8Rows.map Grid.ofRows
private theorem box34449_12_gram48_run8_eq : (box34449_12_gram48_run0.bind (run row34449Orientation.signs 8 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491768160819041947071405094905484939273804370625491608190419470509484938043706254917681608190519041947084707140509480437062549160819051904150419470847080437062549176816081905150419470847071407130804370625491768160819051904150419470847071308073706254917681608194707130807370627681608171308093)) = box34449_12_gram48_run8 := by decide +kernel

private def box34449_12_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run8.bind (run row34449Orientation.signs 8 0x2197607490549273827381438043706254917681608190416021879094707340714021975094905484938043706254917681608190419470714050949054849392738043706254916081904194705094849380437062549176816081905190419470847071405094804370625491608190519041504194708470804370625491768160819051504194708470714071308043706254917681608190519041504194708470713080737062549176816081))).map Grid.toRows)
private def box34449_12_gram48_run16 : Option (Grid 11) := box34449_12_gram48_run16Rows.map Grid.ofRows
private theorem box34449_12_gram48_run16_eq : (box34449_12_gram48_run8.bind (run row34449Orientation.signs 8 0x2197607490549273827381438043706254917681608190416021879094707340714021975094905484938043706254917681608190419470714050949054849392738043706254916081904194705094849380437062549176816081905190419470847071405094804370625491608190519041504194708470804370625491768160819051504194708470714071308043706254917681608190519041504194708470713080737062549176816081)) = box34449_12_gram48_run16 := by decide +kernel

private def box34449_12_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run16.bind (run row34449Orientation.signs 8 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493927380437062549160819041947050948493804370625491768160819051904194708470714050948043706254916081905190415041947084708043706254917681608190515041947084707140713080437062549176816081905190415041))).map Grid.toRows)
private def box34449_12_gram48_run24 : Option (Grid 11) := box34449_12_gram48_run24Rows.map Grid.ofRows
private theorem box34449_12_gram48_run24_eq : (box34449_12_gram48_run16.bind (run row34449Orientation.signs 8 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493927380437062549160819041947050948493804370625491768160819051904194708470714050948043706254916081905190415041947084708043706254917681608190515041947084707140713080437062549176816081905190415041)) = box34449_12_gram48_run24 := by decide +kernel

private def box34449_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run24.bind (run row34449Orientation.signs 8 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491768160819041947071405094905484939273804370625491608190419470509484938043706254917681608190519041947084707140509480437062549160819051904150419470847080437062549176816081905150419470847071407130))).map Grid.toRows)
private def box34449_12_gram48_run32 : Option (Grid 11) := box34449_12_gram48_run32Rows.map Grid.ofRows
private theorem box34449_12_gram48_run32_eq : (box34449_12_gram48_run24.bind (run row34449Orientation.signs 8 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491768160819041947071405094905484939273804370625491608190419470509484938043706254917681608190519041947084707140509480437062549160819051904150419470847080437062549176816081905150419470847071407130)) = box34449_12_gram48_run32 := by decide +kernel

private def box34449_12_gram48_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run32.bind (run row34449Orientation.signs 8 0x2197607490549273827381438043706254917681608190416021879094707340714021975094905484938043706254917681608190419470714050949054849392738043706254916081904194705094849380437062549176816081905190419470847071405094804370625491608190519041504194708470804370625491))).map Grid.toRows)
private def box34449_12_gram48_run40 : Option (Grid 11) := box34449_12_gram48_run40Rows.map Grid.ofRows
private theorem box34449_12_gram48_run40_eq : (box34449_12_gram48_run32.bind (run row34449Orientation.signs 8 0x2197607490549273827381438043706254917681608190416021879094707340714021975094905484938043706254917681608190419470714050949054849392738043706254916081904194705094849380437062549176816081905190419470847071405094804370625491608190519041504194708470804370625491)) = box34449_12_gram48_run40 := by decide +kernel

private def box34449_12_gram48_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run40.bind (run row34449Orientation.signs 8 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493927380437062549160819041947050948493804370625491768160819051904194708470714050948043706254916081))).map Grid.toRows)
private def box34449_12_gram48_run48 : Option (Grid 11) := box34449_12_gram48_run48Rows.map Grid.ofRows
private theorem box34449_12_gram48_run48_eq : (box34449_12_gram48_run40.bind (run row34449Orientation.signs 8 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493927380437062549160819041947050948493804370625491768160819051904194708470714050948043706254916081)) = box34449_12_gram48_run48 := by decide +kernel

private def box34449_12_gram48_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run48.bind (run row34449Orientation.signs 8 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491768160819041947071405094905484939273804370625491608190419470509484938043706254917681608190519041))).map Grid.toRows)
private def box34449_12_gram48_run56 : Option (Grid 11) := box34449_12_gram48_run56Rows.map Grid.ofRows
private theorem box34449_12_gram48_run56_eq : (box34449_12_gram48_run48.bind (run row34449Orientation.signs 8 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491768160819041947071405094905484939273804370625491608190419470509484938043706254917681608190519041)) = box34449_12_gram48_run56 := by decide +kernel

private def box34449_12_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run56.bind (run row34449Orientation.signs 8 0x2197607490549273827381438043706254917681608190416021879094707340714021975094905484938043706254917681608190419470714050949054849392738043706254916081904194705094))).map Grid.toRows)
private def box34449_12_gram48_run64 : Option (Grid 11) := box34449_12_gram48_run64Rows.map Grid.ofRows
private theorem box34449_12_gram48_run64_eq : (box34449_12_gram48_run56.bind (run row34449Orientation.signs 8 0x2197607490549273827381438043706254917681608190416021879094707340714021975094905484938043706254917681608190419470714050949054849392738043706254916081904194705094)) = box34449_12_gram48_run64 := by decide +kernel

private def box34449_12_gram48_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run64.bind (run row34449Orientation.signs 8 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493))).map Grid.toRows)
private def box34449_12_gram48_run72 : Option (Grid 11) := box34449_12_gram48_run72Rows.map Grid.ofRows
private theorem box34449_12_gram48_run72_eq : (box34449_12_gram48_run64.bind (run row34449Orientation.signs 8 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493)) = box34449_12_gram48_run72 := by decide +kernel

private def box34449_12_gram48_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run72.bind (run row34449Orientation.signs 8 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491))).map Grid.toRows)
private def box34449_12_gram48_run80 : Option (Grid 11) := box34449_12_gram48_run80Rows.map Grid.ofRows
private theorem box34449_12_gram48_run80_eq : (box34449_12_gram48_run72.bind (run row34449Orientation.signs 8 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491)) = box34449_12_gram48_run80 := by decide +kernel

private def box34449_12_gram48_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run80.bind (run row34449Orientation.signs 8 0x2197607490549273827381438043706254917681608190416021879094707340))).map Grid.toRows)
private def box34449_12_gram48_run88 : Option (Grid 11) := box34449_12_gram48_run88Rows.map Grid.ofRows
private theorem box34449_12_gram48_run88_eq : (box34449_12_gram48_run80.bind (run row34449Orientation.signs 8 0x2197607490549273827381438043706254917681608190416021879094707340)) = box34449_12_gram48_run88 := by decide +kernel

private def box34449_12_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_run88.bind (run row34449Orientation.signs 8 0x21976074905492738273814380437062))).map Grid.toRows)
private def box34449_12_gram48_run96 : Option (Grid 11) := box34449_12_gram48_run96Rows.map Grid.ofRows
private theorem box34449_12_gram48_run96_eq : (box34449_12_gram48_run88.bind (run row34449Orientation.signs 8 0x21976074905492738273814380437062)) = box34449_12_gram48_run96 := by decide +kernel

private theorem box34449_12_gram48_run : box34449_12_gram46_right.bind (run row34449Orientation.signs 104 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493927380437062549160819041947050948493804370625491768160819051904194708470714050948043706254916081905190415041947084708043706254917681608190515041947084707140713080437062549176816081905190415041947084707130807370625491768160819470713080737062768160817130809390419470706276816081879375938093) = box34449_12_gram48_run96 :=
  run_from_eq row34449Orientation.signs 8 96 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493927380437062549160819041947050948493804370625491768160819051904194708470714050948043706254916081905190415041947084708043706254917681608190515041947084707140713080437062549176816081905190415041947084707130807370625491768160819470713080737062768160817130809390419470706276816081879375938093 box34449_12_gram48_run0_eq (run_from_eq row34449Orientation.signs 8 88 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491768160819041947071405094905484939273804370625491608190419470509484938043706254917681608190519041947084707140509480437062549160819051904150419470847080437062549176816081905150419470847071407130804370625491768160819051904150419470847071308073706254917681608194707130807370627681608171308093 box34449_12_gram48_run8_eq (run_from_eq row34449Orientation.signs 8 80 0x2197607490549273827381438043706254917681608190416021879094707340714021975094905484938043706254917681608190419470714050949054849392738043706254916081904194705094849380437062549176816081905190419470847071405094804370625491608190519041504194708470804370625491768160819051504194708470714071308043706254917681608190519041504194708470713080737062549176816081 box34449_12_gram48_run16_eq (run_from_eq row34449Orientation.signs 8 72 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493927380437062549160819041947050948493804370625491768160819051904194708470714050948043706254916081905190415041947084708043706254917681608190515041947084707140713080437062549176816081905190415041 box34449_12_gram48_run24_eq (run_from_eq row34449Orientation.signs 8 64 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491768160819041947071405094905484939273804370625491608190419470509484938043706254917681608190519041947084707140509480437062549160819051904150419470847080437062549176816081905150419470847071407130 box34449_12_gram48_run32_eq (run_from_eq row34449Orientation.signs 8 56 0x2197607490549273827381438043706254917681608190416021879094707340714021975094905484938043706254917681608190419470714050949054849392738043706254916081904194705094849380437062549176816081905190419470847071405094804370625491608190519041504194708470804370625491 box34449_12_gram48_run40_eq (run_from_eq row34449Orientation.signs 8 48 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493927380437062549160819041947050948493804370625491768160819051904194708470714050948043706254916081 box34449_12_gram48_run48_eq (run_from_eq row34449Orientation.signs 8 40 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491768160819041947071405094905484939273804370625491608190419470509484938043706254917681608190519041 box34449_12_gram48_run56_eq (run_from_eq row34449Orientation.signs 8 32 0x2197607490549273827381438043706254917681608190416021879094707340714021975094905484938043706254917681608190419470714050949054849392738043706254916081904194705094 box34449_12_gram48_run64_eq (run_from_eq row34449Orientation.signs 8 24 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493 box34449_12_gram48_run72_eq (run_from_eq row34449Orientation.signs 8 16 0x219760749054927382738143804370625491768160819041602187909470734071402197509490548493804370625491 box34449_12_gram48_run80_eq (run_from_eq row34449Orientation.signs 8 8 0x2197607490549273827381438043706254917681608190416021879094707340 box34449_12_gram48_run88_eq (box34449_12_gram48_run96_eq))))))))))))

private def box34449_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram48_run96 0 0 1 9 (121528647593100) false).map Grid.toRows)
private def box34449_12_gram48_left : Option (Grid 11) := box34449_12_gram48_leftRows.map Grid.ofRows
private theorem box34449_12_gram48_left_eq : splitChild? row34449Orientation.signs box34449_12_gram48_run96 0 0 1 9 (121528647593100) false = box34449_12_gram48_left := by decide +kernel

private def box34449_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram48_run96 0 0 1 9 (121528647593100) true).map Grid.toRows)
private def box34449_12_gram48_right : Option (Grid 11) := box34449_12_gram48_rightRows.map Grid.ofRows
private theorem box34449_12_gram48_right_eq : splitChild? row34449Orientation.signs box34449_12_gram48_run96 0 0 1 9 (121528647593100) true = box34449_12_gram48_right := by decide +kernel

private def box34449_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_left.bind (run row34449Orientation.signs 8 0x81a6a195a973a7538672a7627681a281a26182618790218082707540a398a795a1958273807381437062a9817681905160218790849021809470827075403210))).map Grid.toRows)
private def box34449_12_gram49_run0 : Option (Grid 11) := box34449_12_gram49_run0Rows.map Grid.ofRows
private theorem box34449_12_gram49_run0_eq : (box34449_12_gram48_left.bind (run row34449Orientation.signs 8 0x81a6a195a973a7538672a7627681a281a26182618790218082707540a398a795a1958273807381437062a9817681905160218790849021809470827075403210)) = box34449_12_gram49_run0 := by decide +kernel

private def box34449_12_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram49_run0.bind (run row34449Orientation.signs 8 0x81a6a195a973a7538672a7627681a281a26182618790218082707540a398a795a1958273807381437062a98176819051))).map Grid.toRows)
private def box34449_12_gram49_run8 : Option (Grid 11) := box34449_12_gram49_run8Rows.map Grid.ofRows
private theorem box34449_12_gram49_run8_eq : (box34449_12_gram49_run0.bind (run row34449Orientation.signs 8 0x81a6a195a973a7538672a7627681a281a26182618790218082707540a398a795a1958273807381437062a98176819051)) = box34449_12_gram49_run8 := by decide +kernel

private def box34449_12_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram49_run8.bind (run row34449Orientation.signs 8 0x81a6a195a973a7538672a7627681a281a26182618790218082707540a398a795))).map Grid.toRows)
private def box34449_12_gram49_run16 : Option (Grid 11) := box34449_12_gram49_run16Rows.map Grid.ofRows
private theorem box34449_12_gram49_run16_eq : (box34449_12_gram49_run8.bind (run row34449Orientation.signs 8 0x81a6a195a973a7538672a7627681a281a26182618790218082707540a398a795)) = box34449_12_gram49_run16 := by decide +kernel

private def box34449_12_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram49_run16.bind (run row34449Orientation.signs 8 0x81a6a195a973a7538672a7627681a281))).map Grid.toRows)
private def box34449_12_gram49_run24 : Option (Grid 11) := box34449_12_gram49_run24Rows.map Grid.ofRows
private theorem box34449_12_gram49_run24_eq : (box34449_12_gram49_run16.bind (run row34449Orientation.signs 8 0x81a6a195a973a7538672a7627681a281)) = box34449_12_gram49_run24 := by decide +kernel

private theorem box34449_12_gram49_run : box34449_12_gram48_left.bind (run row34449Orientation.signs 32 0x81a6a195a973a7538672a7627681a281a26182618790218082707540a398a795a1958273807381437062a9817681905160218790849021809470827075403210) = box34449_12_gram49_run24 :=
  run_from_eq row34449Orientation.signs 8 24 0x81a6a195a973a7538672a7627681a281a26182618790218082707540a398a795a1958273807381437062a9817681905160218790849021809470827075403210 box34449_12_gram49_run0_eq (run_from_eq row34449Orientation.signs 8 16 0x81a6a195a973a7538672a7627681a281a26182618790218082707540a398a795a1958273807381437062a98176819051 box34449_12_gram49_run8_eq (run_from_eq row34449Orientation.signs 8 8 0x81a6a195a973a7538672a7627681a281a26182618790218082707540a398a795 box34449_12_gram49_run16_eq (box34449_12_gram49_run24_eq)))

def box34449_12_gram49 : Tree 11 := .close 32 0x81a6a195a973a7538672a7627681a281a26182618790218082707540a398a795a1958273807381437062a9817681905160218790849021809470827075403210
private theorem box34449_12_gram49_checked : box34449_12_gram49.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram49_run (by decide +kernel)

private def box34449_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram48_right.bind (run row34449Orientation.signs 8 0xa281a2618261218082706120a19560949683867382738073864381437062a981768194519051964190416021879084902180947082707340634071403210))).map Grid.toRows)
private def box34449_12_gram50_run0 : Option (Grid 11) := box34449_12_gram50_run0Rows.map Grid.ofRows
private theorem box34449_12_gram50_run0_eq : (box34449_12_gram48_right.bind (run row34449Orientation.signs 8 0xa281a2618261218082706120a19560949683867382738073864381437062a981768194519051964190416021879084902180947082707340634071403210)) = box34449_12_gram50_run0 := by decide +kernel

private def box34449_12_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram50_run0.bind (run row34449Orientation.signs 8 0xa281a2618261218082706120a19560949683867382738073864381437062a9817681945190519641904160218790))).map Grid.toRows)
private def box34449_12_gram50_run8 : Option (Grid 11) := box34449_12_gram50_run8Rows.map Grid.ofRows
private theorem box34449_12_gram50_run8_eq : (box34449_12_gram50_run0.bind (run row34449Orientation.signs 8 0xa281a2618261218082706120a19560949683867382738073864381437062a9817681945190519641904160218790)) = box34449_12_gram50_run8 := by decide +kernel

private def box34449_12_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram50_run8.bind (run row34449Orientation.signs 8 0xa281a2618261218082706120a19560949683867382738073864381437062))).map Grid.toRows)
private def box34449_12_gram50_run16 : Option (Grid 11) := box34449_12_gram50_run16Rows.map Grid.ofRows
private theorem box34449_12_gram50_run16_eq : (box34449_12_gram50_run8.bind (run row34449Orientation.signs 8 0xa281a2618261218082706120a19560949683867382738073864381437062)) = box34449_12_gram50_run16 := by decide +kernel

private def box34449_12_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram50_run16.bind (run row34449Orientation.signs 7 0xa281a2618261218082706120a195))).map Grid.toRows)
private def box34449_12_gram50_run24 : Option (Grid 11) := box34449_12_gram50_run24Rows.map Grid.ofRows
private theorem box34449_12_gram50_run24_eq : (box34449_12_gram50_run16.bind (run row34449Orientation.signs 7 0xa281a2618261218082706120a195)) = box34449_12_gram50_run24 := by decide +kernel

private theorem box34449_12_gram50_run : box34449_12_gram48_right.bind (run row34449Orientation.signs 31 0xa281a2618261218082706120a19560949683867382738073864381437062a981768194519051964190416021879084902180947082707340634071403210) = box34449_12_gram50_run24 :=
  run_from_eq row34449Orientation.signs 8 23 0xa281a2618261218082706120a19560949683867382738073864381437062a981768194519051964190416021879084902180947082707340634071403210 box34449_12_gram50_run0_eq (run_from_eq row34449Orientation.signs 8 15 0xa281a2618261218082706120a19560949683867382738073864381437062a9817681945190519641904160218790 box34449_12_gram50_run8_eq (run_from_eq row34449Orientation.signs 8 7 0xa281a2618261218082706120a19560949683867382738073864381437062 box34449_12_gram50_run16_eq (box34449_12_gram50_run24_eq)))

def box34449_12_gram50 : Tree 11 := .close 31 0xa281a2618261218082706120a19560949683867382738073864381437062a981768194519051964190416021879084902180947082707340634071403210
private theorem box34449_12_gram50_checked : box34449_12_gram50.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram50_run (by decide +kernel)

def box34449_12_gram48 : Tree 11 := .split 104 0x21976074905492738273814380437062549176816081904160218790947073407140219750949054849380437062549176816081904194707140509490548493927380437062549160819041947050948493804370625491768160819051904194708470714050948043706254916081905190415041947084708043706254917681608190515041947084707140713080437062549176816081905190415041947084707130807370625491768160819470713080737062768160817130809390419470706276816081879375938093 1 9 (121528647593100) box34449_12_gram49 box34449_12_gram50
private theorem box34449_12_gram48_checked : box34449_12_gram48.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram48_run box34449_12_gram48_left_eq box34449_12_gram48_right_eq box34449_12_gram49_checked box34449_12_gram50_checked

def box34449_12_gram46 : Tree 11 := .split 4 0x86a1a19590419431 3 9 (-110238984013820) box34449_12_gram47 box34449_12_gram48
private theorem box34449_12_gram46_checked : box34449_12_gram46.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram46_run box34449_12_gram46_left_eq box34449_12_gram46_right_eq box34449_12_gram47_checked box34449_12_gram48_checked

private def box34449_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram45_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_12_gram51_run0 : Option (Grid 11) := box34449_12_gram51_run0Rows.map Grid.ofRows
private theorem box34449_12_gram51_run0_eq : (box34449_12_gram45_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_12_gram51_run0 := by decide +kernel

private theorem box34449_12_gram51_run : box34449_12_gram45_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_12_gram51_run0 :=
  box34449_12_gram51_run0_eq

def box34449_12_gram51 : Tree 11 := .close 1 0x9031
private theorem box34449_12_gram51_checked : box34449_12_gram51.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram51_run (by decide +kernel)

def box34449_12_gram45 : Tree 11 := .split 1 0x9043 1 9 (142668457966571) box34449_12_gram46 box34449_12_gram51
private theorem box34449_12_gram45_checked : box34449_12_gram45.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram45_run box34449_12_gram45_left_eq box34449_12_gram45_right_eq box34449_12_gram46_checked box34449_12_gram51_checked

private theorem box34449_12_gram52_run : box34449_12_gram44_right.bind (run row34449Orientation.signs 0 0x0) = box34449_12_gram44_right :=
  run_from_zero row34449Orientation.signs 0 box34449_12_gram44_right

private def box34449_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram44_right 0 0 1 9 (150097408503960) false).map Grid.toRows)
private def box34449_12_gram52_left : Option (Grid 11) := box34449_12_gram52_leftRows.map Grid.ofRows
private theorem box34449_12_gram52_left_eq : splitChild? row34449Orientation.signs box34449_12_gram44_right 0 0 1 9 (150097408503960) false = box34449_12_gram52_left := by decide +kernel

private def box34449_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram44_right 0 0 1 9 (150097408503960) true).map Grid.toRows)
private def box34449_12_gram52_right : Option (Grid 11) := box34449_12_gram52_rightRows.map Grid.ofRows
private theorem box34449_12_gram52_right_eq : splitChild? row34449Orientation.signs box34449_12_gram44_right 0 0 1 9 (150097408503960) true = box34449_12_gram52_right := by decide +kernel

private def box34449_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram52_left.bind (run row34449Orientation.signs 2 0x86a1a195))).map Grid.toRows)
private def box34449_12_gram53_run0 : Option (Grid 11) := box34449_12_gram53_run0Rows.map Grid.ofRows
private theorem box34449_12_gram53_run0_eq : (box34449_12_gram52_left.bind (run row34449Orientation.signs 2 0x86a1a195)) = box34449_12_gram53_run0 := by decide +kernel

private theorem box34449_12_gram53_run : box34449_12_gram52_left.bind (run row34449Orientation.signs 2 0x86a1a195) = box34449_12_gram53_run0 :=
  box34449_12_gram53_run0_eq

private def box34449_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram53_run0 0 0 3 9 (-40230029591424) false).map Grid.toRows)
private def box34449_12_gram53_left : Option (Grid 11) := box34449_12_gram53_leftRows.map Grid.ofRows
private theorem box34449_12_gram53_left_eq : splitChild? row34449Orientation.signs box34449_12_gram53_run0 0 0 3 9 (-40230029591424) false = box34449_12_gram53_left := by decide +kernel

private def box34449_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram53_run0 0 0 3 9 (-40230029591424) true).map Grid.toRows)
private def box34449_12_gram53_right : Option (Grid 11) := box34449_12_gram53_rightRows.map Grid.ofRows
private theorem box34449_12_gram53_right_eq : splitChild? row34449Orientation.signs box34449_12_gram53_run0 0 0 3 9 (-40230029591424) true = box34449_12_gram53_right := by decide +kernel

private def box34449_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram53_left.bind (run row34449Orientation.signs 5 0x90515041879375935491))).map Grid.toRows)
private def box34449_12_gram54_run0 : Option (Grid 11) := box34449_12_gram54_run0Rows.map Grid.ofRows
private theorem box34449_12_gram54_run0_eq : (box34449_12_gram53_left.bind (run row34449Orientation.signs 5 0x90515041879375935491)) = box34449_12_gram54_run0 := by decide +kernel

private theorem box34449_12_gram54_run : box34449_12_gram53_left.bind (run row34449Orientation.signs 5 0x90515041879375935491) = box34449_12_gram54_run0 :=
  box34449_12_gram54_run0_eq

private def box34449_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram54_run0 0 0 1 9 (125243122861795) false).map Grid.toRows)
private def box34449_12_gram54_left : Option (Grid 11) := box34449_12_gram54_leftRows.map Grid.ofRows
private theorem box34449_12_gram54_left_eq : splitChild? row34449Orientation.signs box34449_12_gram54_run0 0 0 1 9 (125243122861795) false = box34449_12_gram54_left := by decide +kernel

private def box34449_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram54_run0 0 0 1 9 (125243122861795) true).map Grid.toRows)
private def box34449_12_gram54_right : Option (Grid 11) := box34449_12_gram54_rightRows.map Grid.ofRows
private theorem box34449_12_gram54_right_eq : splitChild? row34449Orientation.signs box34449_12_gram54_run0 0 0 1 9 (125243122861795) true = box34449_12_gram54_right := by decide +kernel

private def box34449_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram54_left.bind (run row34449Orientation.signs 7 0x6072768171957093904194319031))).map Grid.toRows)
private def box34449_12_gram55_run0 : Option (Grid 11) := box34449_12_gram55_run0Rows.map Grid.ofRows
private theorem box34449_12_gram55_run0_eq : (box34449_12_gram54_left.bind (run row34449Orientation.signs 7 0x6072768171957093904194319031)) = box34449_12_gram55_run0 := by decide +kernel

private theorem box34449_12_gram55_run : box34449_12_gram54_left.bind (run row34449Orientation.signs 7 0x6072768171957093904194319031) = box34449_12_gram55_run0 :=
  box34449_12_gram55_run0_eq

private def box34449_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram55_run0 0 0 3 9 (-59859197061651) false).map Grid.toRows)
private def box34449_12_gram55_left : Option (Grid 11) := box34449_12_gram55_leftRows.map Grid.ofRows
private theorem box34449_12_gram55_left_eq : splitChild? row34449Orientation.signs box34449_12_gram55_run0 0 0 3 9 (-59859197061651) false = box34449_12_gram55_left := by decide +kernel

private def box34449_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram55_run0 0 0 3 9 (-59859197061651) true).map Grid.toRows)
private def box34449_12_gram55_right : Option (Grid 11) := box34449_12_gram55_rightRows.map Grid.ofRows
private theorem box34449_12_gram55_right_eq : splitChild? row34449Orientation.signs box34449_12_gram55_run0 0 0 3 9 (-59859197061651) true = box34449_12_gram55_right := by decide +kernel

private def box34449_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram55_left.bind (run row34449Orientation.signs 8 0x7064607270627681608187938193809370939031))).map Grid.toRows)
private def box34449_12_gram56_run0 : Option (Grid 11) := box34449_12_gram56_run0Rows.map Grid.ofRows
private theorem box34449_12_gram56_run0_eq : (box34449_12_gram55_left.bind (run row34449Orientation.signs 8 0x7064607270627681608187938193809370939031)) = box34449_12_gram56_run0 := by decide +kernel

private def box34449_12_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram56_run0.bind (run row34449Orientation.signs 2 0x70646072))).map Grid.toRows)
private def box34449_12_gram56_run8 : Option (Grid 11) := box34449_12_gram56_run8Rows.map Grid.ofRows
private theorem box34449_12_gram56_run8_eq : (box34449_12_gram56_run0.bind (run row34449Orientation.signs 2 0x70646072)) = box34449_12_gram56_run8 := by decide +kernel

private theorem box34449_12_gram56_run : box34449_12_gram55_left.bind (run row34449Orientation.signs 10 0x7064607270627681608187938193809370939031) = box34449_12_gram56_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x7064607270627681608187938193809370939031 box34449_12_gram56_run0_eq (box34449_12_gram56_run8_eq)

def box34449_12_gram56 : Tree 11 := .close 10 0x7064607270627681608187938193809370939031
private theorem box34449_12_gram56_checked : box34449_12_gram56.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram56_run (by decide +kernel)

private def box34449_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram55_right.bind (run row34449Orientation.signs 8 0x607460727681719487938193709394319031))).map Grid.toRows)
private def box34449_12_gram57_run0 : Option (Grid 11) := box34449_12_gram57_run0Rows.map Grid.ofRows
private theorem box34449_12_gram57_run0_eq : (box34449_12_gram55_right.bind (run row34449Orientation.signs 8 0x607460727681719487938193709394319031)) = box34449_12_gram57_run0 := by decide +kernel

private def box34449_12_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram57_run0.bind (run row34449Orientation.signs 1 0x6074))).map Grid.toRows)
private def box34449_12_gram57_run8 : Option (Grid 11) := box34449_12_gram57_run8Rows.map Grid.ofRows
private theorem box34449_12_gram57_run8_eq : (box34449_12_gram57_run0.bind (run row34449Orientation.signs 1 0x6074)) = box34449_12_gram57_run8 := by decide +kernel

private theorem box34449_12_gram57_run : box34449_12_gram55_right.bind (run row34449Orientation.signs 9 0x607460727681719487938193709394319031) = box34449_12_gram57_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x607460727681719487938193709394319031 box34449_12_gram57_run0_eq (box34449_12_gram57_run8_eq)

def box34449_12_gram57 : Tree 11 := .close 9 0x607460727681719487938193709394319031
private theorem box34449_12_gram57_checked : box34449_12_gram57.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram57_run (by decide +kernel)

def box34449_12_gram55 : Tree 11 := .split 7 0x6072768171957093904194319031 3 9 (-59859197061651) box34449_12_gram56 box34449_12_gram57
private theorem box34449_12_gram55_checked : box34449_12_gram55.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram55_run box34449_12_gram55_left_eq box34449_12_gram55_right_eq box34449_12_gram56_checked box34449_12_gram57_checked

private def box34449_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram54_right.bind (run row34449Orientation.signs 8 0x807282618670876021607640614060748273807360727062768160818093607286a176819051a195705450435491a981945190419431))).map Grid.toRows)
private def box34449_12_gram58_run0 : Option (Grid 11) := box34449_12_gram58_run0Rows.map Grid.ofRows
private theorem box34449_12_gram58_run0_eq : (box34449_12_gram54_right.bind (run row34449Orientation.signs 8 0x807282618670876021607640614060748273807360727062768160818093607286a176819051a195705450435491a981945190419431)) = box34449_12_gram58_run0 := by decide +kernel

private def box34449_12_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram58_run0.bind (run row34449Orientation.signs 8 0x807282618670876021607640614060748273807360727062768160818093607286a176819051))).map Grid.toRows)
private def box34449_12_gram58_run8 : Option (Grid 11) := box34449_12_gram58_run8Rows.map Grid.ofRows
private theorem box34449_12_gram58_run8_eq : (box34449_12_gram58_run0.bind (run row34449Orientation.signs 8 0x807282618670876021607640614060748273807360727062768160818093607286a176819051)) = box34449_12_gram58_run8 := by decide +kernel

private def box34449_12_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram58_run8.bind (run row34449Orientation.signs 8 0x80728261867087602160764061406074827380736072))).map Grid.toRows)
private def box34449_12_gram58_run16 : Option (Grid 11) := box34449_12_gram58_run16Rows.map Grid.ofRows
private theorem box34449_12_gram58_run16_eq : (box34449_12_gram58_run8.bind (run row34449Orientation.signs 8 0x80728261867087602160764061406074827380736072)) = box34449_12_gram58_run16 := by decide +kernel

private def box34449_12_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram58_run16.bind (run row34449Orientation.signs 3 0x807282618670))).map Grid.toRows)
private def box34449_12_gram58_run24 : Option (Grid 11) := box34449_12_gram58_run24Rows.map Grid.ofRows
private theorem box34449_12_gram58_run24_eq : (box34449_12_gram58_run16.bind (run row34449Orientation.signs 3 0x807282618670)) = box34449_12_gram58_run24 := by decide +kernel

private theorem box34449_12_gram58_run : box34449_12_gram54_right.bind (run row34449Orientation.signs 27 0x807282618670876021607640614060748273807360727062768160818093607286a176819051a195705450435491a981945190419431) = box34449_12_gram58_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x807282618670876021607640614060748273807360727062768160818093607286a176819051a195705450435491a981945190419431 box34449_12_gram58_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x807282618670876021607640614060748273807360727062768160818093607286a176819051 box34449_12_gram58_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x80728261867087602160764061406074827380736072 box34449_12_gram58_run16_eq (box34449_12_gram58_run24_eq)))

def box34449_12_gram58 : Tree 11 := .close 27 0x807282618670876021607640614060748273807360727062768160818093607286a176819051a195705450435491a981945190419431
private theorem box34449_12_gram58_checked : box34449_12_gram58.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram58_run (by decide +kernel)

def box34449_12_gram54 : Tree 11 := .split 5 0x90515041879375935491 1 9 (125243122861795) box34449_12_gram55 box34449_12_gram58
private theorem box34449_12_gram54_checked : box34449_12_gram54.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram54_run box34449_12_gram54_left_eq box34449_12_gram54_right_eq box34449_12_gram55_checked box34449_12_gram58_checked

private def box34449_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram53_right.bind (run row34449Orientation.signs 8 0x9283927382a1a26121303210a1958293219392739132a9212130321021939273a261a251329021309273527390737032329090319043943152979475759392739073))).map Grid.toRows)
private def box34449_12_gram59_run0 : Option (Grid 11) := box34449_12_gram59_run0Rows.map Grid.ofRows
private theorem box34449_12_gram59_run0_eq : (box34449_12_gram53_right.bind (run row34449Orientation.signs 8 0x9283927382a1a26121303210a1958293219392739132a9212130321021939273a261a251329021309273527390737032329090319043943152979475759392739073)) = box34449_12_gram59_run0 := by decide +kernel

private def box34449_12_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram59_run0.bind (run row34449Orientation.signs 8 0x9283927382a1a26121303210a1958293219392739132a9212130321021939273a261a2513290213092735273907370323290))).map Grid.toRows)
private def box34449_12_gram59_run8 : Option (Grid 11) := box34449_12_gram59_run8Rows.map Grid.ofRows
private theorem box34449_12_gram59_run8_eq : (box34449_12_gram59_run0.bind (run row34449Orientation.signs 8 0x9283927382a1a26121303210a1958293219392739132a9212130321021939273a261a2513290213092735273907370323290)) = box34449_12_gram59_run8 := by decide +kernel

private def box34449_12_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram59_run8.bind (run row34449Orientation.signs 8 0x9283927382a1a26121303210a1958293219392739132a9212130321021939273a261))).map Grid.toRows)
private def box34449_12_gram59_run16 : Option (Grid 11) := box34449_12_gram59_run16Rows.map Grid.ofRows
private theorem box34449_12_gram59_run16_eq : (box34449_12_gram59_run8.bind (run row34449Orientation.signs 8 0x9283927382a1a26121303210a1958293219392739132a9212130321021939273a261)) = box34449_12_gram59_run16 := by decide +kernel

private def box34449_12_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram59_run16.bind (run row34449Orientation.signs 8 0x9283927382a1a26121303210a19582932193))).map Grid.toRows)
private def box34449_12_gram59_run24 : Option (Grid 11) := box34449_12_gram59_run24Rows.map Grid.ofRows
private theorem box34449_12_gram59_run24_eq : (box34449_12_gram59_run16.bind (run row34449Orientation.signs 8 0x9283927382a1a26121303210a19582932193)) = box34449_12_gram59_run24 := by decide +kernel

private def box34449_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram59_run24.bind (run row34449Orientation.signs 1 0x9283))).map Grid.toRows)
private def box34449_12_gram59_run32 : Option (Grid 11) := box34449_12_gram59_run32Rows.map Grid.ofRows
private theorem box34449_12_gram59_run32_eq : (box34449_12_gram59_run24.bind (run row34449Orientation.signs 1 0x9283)) = box34449_12_gram59_run32 := by decide +kernel

private theorem box34449_12_gram59_run : box34449_12_gram53_right.bind (run row34449Orientation.signs 33 0x9283927382a1a26121303210a1958293219392739132a9212130321021939273a261a251329021309273527390737032329090319043943152979475759392739073) = box34449_12_gram59_run32 :=
  run_from_eq row34449Orientation.signs 8 25 0x9283927382a1a26121303210a1958293219392739132a9212130321021939273a261a251329021309273527390737032329090319043943152979475759392739073 box34449_12_gram59_run0_eq (run_from_eq row34449Orientation.signs 8 17 0x9283927382a1a26121303210a1958293219392739132a9212130321021939273a261a2513290213092735273907370323290 box34449_12_gram59_run8_eq (run_from_eq row34449Orientation.signs 8 9 0x9283927382a1a26121303210a1958293219392739132a9212130321021939273a261 box34449_12_gram59_run16_eq (run_from_eq row34449Orientation.signs 8 1 0x9283927382a1a26121303210a19582932193 box34449_12_gram59_run24_eq (box34449_12_gram59_run32_eq))))

def box34449_12_gram59 : Tree 11 := .close 33 0x9283927382a1a26121303210a1958293219392739132a9212130321021939273a261a251329021309273527390737032329090319043943152979475759392739073
private theorem box34449_12_gram59_checked : box34449_12_gram59.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram59_run (by decide +kernel)

def box34449_12_gram53 : Tree 11 := .split 2 0x86a1a195 3 9 (-40230029591424) box34449_12_gram54 box34449_12_gram59
private theorem box34449_12_gram53_checked : box34449_12_gram53.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box34449_12_gram53_run box34449_12_gram53_left_eq box34449_12_gram53_right_eq box34449_12_gram54_checked box34449_12_gram59_checked

private def box34449_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram52_right.bind (run row34449Orientation.signs 7 0xa195a951a195a951a195a9819451))).map Grid.toRows)
private def box34449_12_gram60_run0 : Option (Grid 11) := box34449_12_gram60_run0Rows.map Grid.ofRows
private theorem box34449_12_gram60_run0_eq : (box34449_12_gram52_right.bind (run row34449Orientation.signs 7 0xa195a951a195a951a195a9819451)) = box34449_12_gram60_run0 := by decide +kernel

private theorem box34449_12_gram60_run : box34449_12_gram52_right.bind (run row34449Orientation.signs 7 0xa195a951a195a951a195a9819451) = box34449_12_gram60_run0 :=
  box34449_12_gram60_run0_eq

private def box34449_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram60_run0 0 0 3 9 (-40230029591424) false).map Grid.toRows)
private def box34449_12_gram60_left : Option (Grid 11) := box34449_12_gram60_leftRows.map Grid.ofRows
private theorem box34449_12_gram60_left_eq : splitChild? row34449Orientation.signs box34449_12_gram60_run0 0 0 3 9 (-40230029591424) false = box34449_12_gram60_left := by decide +kernel

private def box34449_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram60_run0 0 0 3 9 (-40230029591424) true).map Grid.toRows)
private def box34449_12_gram60_right : Option (Grid 11) := box34449_12_gram60_rightRows.map Grid.ofRows
private theorem box34449_12_gram60_right_eq : splitChild? row34449Orientation.signs box34449_12_gram60_run0 0 0 3 9 (-40230029591424) true = box34449_12_gram60_right := by decide +kernel

private def box34449_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram60_left.bind (run row34449Orientation.signs 8 0x954094305410907450747062768160816031879375938093904386a1549190419431))).map Grid.toRows)
private def box34449_12_gram61_run0 : Option (Grid 11) := box34449_12_gram61_run0Rows.map Grid.ofRows
private theorem box34449_12_gram61_run0_eq : (box34449_12_gram60_left.bind (run row34449Orientation.signs 8 0x954094305410907450747062768160816031879375938093904386a1549190419431)) = box34449_12_gram61_run0 := by decide +kernel

private def box34449_12_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram61_run0.bind (run row34449Orientation.signs 8 0x954094305410907450747062768160816031))).map Grid.toRows)
private def box34449_12_gram61_run8 : Option (Grid 11) := box34449_12_gram61_run8Rows.map Grid.ofRows
private theorem box34449_12_gram61_run8_eq : (box34449_12_gram61_run0.bind (run row34449Orientation.signs 8 0x954094305410907450747062768160816031)) = box34449_12_gram61_run8 := by decide +kernel

private def box34449_12_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram61_run8.bind (run row34449Orientation.signs 1 0x9540))).map Grid.toRows)
private def box34449_12_gram61_run16 : Option (Grid 11) := box34449_12_gram61_run16Rows.map Grid.ofRows
private theorem box34449_12_gram61_run16_eq : (box34449_12_gram61_run8.bind (run row34449Orientation.signs 1 0x9540)) = box34449_12_gram61_run16 := by decide +kernel

private theorem box34449_12_gram61_run : box34449_12_gram60_left.bind (run row34449Orientation.signs 17 0x954094305410907450747062768160816031879375938093904386a1549190419431) = box34449_12_gram61_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x954094305410907450747062768160816031879375938093904386a1549190419431 box34449_12_gram61_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x954094305410907450747062768160816031 box34449_12_gram61_run8_eq (box34449_12_gram61_run16_eq))

def box34449_12_gram61 : Tree 11 := .close 17 0x954094305410907450747062768160816031879375938093904386a1549190419431
private theorem box34449_12_gram61_checked : box34449_12_gram61.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram61_run (by decide +kernel)

private def box34449_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram60_right.bind (run row34449Orientation.signs 3 0x8793759386a1))).map Grid.toRows)
private def box34449_12_gram62_run0 : Option (Grid 11) := box34449_12_gram62_run0Rows.map Grid.ofRows
private theorem box34449_12_gram62_run0_eq : (box34449_12_gram60_right.bind (run row34449Orientation.signs 3 0x8793759386a1)) = box34449_12_gram62_run0 := by decide +kernel

private theorem box34449_12_gram62_run : box34449_12_gram60_right.bind (run row34449Orientation.signs 3 0x8793759386a1) = box34449_12_gram62_run0 :=
  box34449_12_gram62_run0_eq

private def box34449_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram62_run0 0 0 1 9 (174951694146125) false).map Grid.toRows)
private def box34449_12_gram62_left : Option (Grid 11) := box34449_12_gram62_leftRows.map Grid.ofRows
private theorem box34449_12_gram62_left_eq : splitChild? row34449Orientation.signs box34449_12_gram62_run0 0 0 1 9 (174951694146125) false = box34449_12_gram62_left := by decide +kernel

private def box34449_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_12_gram62_run0 0 0 1 9 (174951694146125) true).map Grid.toRows)
private def box34449_12_gram62_right : Option (Grid 11) := box34449_12_gram62_rightRows.map Grid.ofRows
private theorem box34449_12_gram62_right_eq : splitChild? row34449Orientation.signs box34449_12_gram62_run0 0 0 1 9 (174951694146125) true = box34449_12_gram62_right := by decide +kernel

private def box34449_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram62_left.bind (run row34449Orientation.signs 8 0x70647693968396726072706286a192a17681a26121606340714076206310a195608480647054927350a1a061a951327084308410607276818061607286a17681a195715470545491a9519431))).map Grid.toRows)
private def box34449_12_gram63_run0 : Option (Grid 11) := box34449_12_gram63_run0Rows.map Grid.ofRows
private theorem box34449_12_gram63_run0_eq : (box34449_12_gram62_left.bind (run row34449Orientation.signs 8 0x70647693968396726072706286a192a17681a26121606340714076206310a195608480647054927350a1a061a951327084308410607276818061607286a17681a195715470545491a9519431)) = box34449_12_gram63_run0 := by decide +kernel

private def box34449_12_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram63_run0.bind (run row34449Orientation.signs 8 0x70647693968396726072706286a192a17681a26121606340714076206310a195608480647054927350a1a061a9513270843084106072768180616072))).map Grid.toRows)
private def box34449_12_gram63_run8 : Option (Grid 11) := box34449_12_gram63_run8Rows.map Grid.ofRows
private theorem box34449_12_gram63_run8_eq : (box34449_12_gram63_run0.bind (run row34449Orientation.signs 8 0x70647693968396726072706286a192a17681a26121606340714076206310a195608480647054927350a1a061a9513270843084106072768180616072)) = box34449_12_gram63_run8 := by decide +kernel

private def box34449_12_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram63_run8.bind (run row34449Orientation.signs 8 0x70647693968396726072706286a192a17681a26121606340714076206310a195608480647054927350a1a061))).map Grid.toRows)
private def box34449_12_gram63_run16 : Option (Grid 11) := box34449_12_gram63_run16Rows.map Grid.ofRows
private theorem box34449_12_gram63_run16_eq : (box34449_12_gram63_run8.bind (run row34449Orientation.signs 8 0x70647693968396726072706286a192a17681a26121606340714076206310a195608480647054927350a1a061)) = box34449_12_gram63_run16 := by decide +kernel

private def box34449_12_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram63_run16.bind (run row34449Orientation.signs 8 0x70647693968396726072706286a192a17681a2612160634071407620))).map Grid.toRows)
private def box34449_12_gram63_run24 : Option (Grid 11) := box34449_12_gram63_run24Rows.map Grid.ofRows
private theorem box34449_12_gram63_run24_eq : (box34449_12_gram63_run16.bind (run row34449Orientation.signs 8 0x70647693968396726072706286a192a17681a2612160634071407620)) = box34449_12_gram63_run24 := by decide +kernel

private def box34449_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram63_run24.bind (run row34449Orientation.signs 6 0x706476939683967260727062))).map Grid.toRows)
private def box34449_12_gram63_run32 : Option (Grid 11) := box34449_12_gram63_run32Rows.map Grid.ofRows
private theorem box34449_12_gram63_run32_eq : (box34449_12_gram63_run24.bind (run row34449Orientation.signs 6 0x706476939683967260727062)) = box34449_12_gram63_run32 := by decide +kernel

private theorem box34449_12_gram63_run : box34449_12_gram62_left.bind (run row34449Orientation.signs 38 0x70647693968396726072706286a192a17681a26121606340714076206310a195608480647054927350a1a061a951327084308410607276818061607286a17681a195715470545491a9519431) = box34449_12_gram63_run32 :=
  run_from_eq row34449Orientation.signs 8 30 0x70647693968396726072706286a192a17681a26121606340714076206310a195608480647054927350a1a061a951327084308410607276818061607286a17681a195715470545491a9519431 box34449_12_gram63_run0_eq (run_from_eq row34449Orientation.signs 8 22 0x70647693968396726072706286a192a17681a26121606340714076206310a195608480647054927350a1a061a9513270843084106072768180616072 box34449_12_gram63_run8_eq (run_from_eq row34449Orientation.signs 8 14 0x70647693968396726072706286a192a17681a26121606340714076206310a195608480647054927350a1a061 box34449_12_gram63_run16_eq (run_from_eq row34449Orientation.signs 8 6 0x70647693968396726072706286a192a17681a2612160634071407620 box34449_12_gram63_run24_eq (box34449_12_gram63_run32_eq))))

def box34449_12_gram63 : Tree 11 := .close 38 0x70647693968396726072706286a192a17681a26121606340714076206310a195608480647054927350a1a061a951327084308410607276818061607286a17681a195715470545491a9519431
private theorem box34449_12_gram63_checked : box34449_12_gram63.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box34449_12_gram63_run (by decide +kernel)

private def box34449_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram62_right.bind (run row34449Orientation.signs 8 0x864084308064607286a176817140a1957054849380935491a981945190419431))).map Grid.toRows)
private def box34449_12_gram64_run0 : Option (Grid 11) := box34449_12_gram64_run0Rows.map Grid.ofRows
private theorem box34449_12_gram64_run0_eq : (box34449_12_gram62_right.bind (run row34449Orientation.signs 8 0x864084308064607286a176817140a1957054849380935491a981945190419431)) = box34449_12_gram64_run0 := by decide +kernel

private def box34449_12_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_12_gram64_run0.bind (run row34449Orientation.signs 8 0x864084308064607286a176817140a195))).map Grid.toRows)
private def box34449_12_gram64_run8 : Option (Grid 11) := box34449_12_gram64_run8Rows.map Grid.ofRows
private theorem box34449_12_gram64_run8_eq : (box34449_12_gram64_run0.bind (run row34449Orientation.signs 8 0x864084308064607286a176817140a195)) = box34449_12_gram64_run8 := by decide +kernel

private theorem box34449_12_gram64_run : box34449_12_gram62_right.bind (run row34449Orientation.signs 16 0x864084308064607286a176817140a1957054849380935491a981945190419431) = box34449_12_gram64_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x864084308064607286a176817140a1957054849380935491a981945190419431 box34449_12_gram64_run0_eq (box34449_12_gram64_run8_eq)

def box34449_12_gram64 : Tree 11 := .close 16 0x864084308064607286a176817140a1957054849380935491a981945190419431
private theorem box34449_12_gram64_checked : box34449_12_gram64.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box34449_12_gram64_run (by decide +kernel)

def box34449_12_gram62 : Tree 11 := .split 3 0x8793759386a1 1 9 (174951694146125) box34449_12_gram63 box34449_12_gram64
private theorem box34449_12_gram62_checked : box34449_12_gram62.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram62_run box34449_12_gram62_left_eq box34449_12_gram62_right_eq box34449_12_gram63_checked box34449_12_gram64_checked

def box34449_12_gram60 : Tree 11 := .split 7 0xa195a951a195a951a195a9819451 3 9 (-40230029591424) box34449_12_gram61 box34449_12_gram62
private theorem box34449_12_gram60_checked : box34449_12_gram60.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram60_run box34449_12_gram60_left_eq box34449_12_gram60_right_eq box34449_12_gram61_checked box34449_12_gram62_checked

def box34449_12_gram52 : Tree 11 := .split 0 0x0 1 9 (150097408503960) box34449_12_gram53 box34449_12_gram60
private theorem box34449_12_gram52_checked : box34449_12_gram52.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram52_run box34449_12_gram52_left_eq box34449_12_gram52_right_eq box34449_12_gram53_checked box34449_12_gram60_checked

def box34449_12_gram44 : Tree 11 := .split 1 0xa981 3 9 (-79488364531877) box34449_12_gram45 box34449_12_gram52
private theorem box34449_12_gram44_checked : box34449_12_gram44.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_12_gram44_run box34449_12_gram44_left_eq box34449_12_gram44_right_eq box34449_12_gram45_checked box34449_12_gram52_checked

def box34449_12_gram0 : Tree 11 := .split 3 0x327070322160 1 9 (100388837219630) box34449_12_gram1 box34449_12_gram44
private theorem box34449_12_gram0_checked : box34449_12_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_12_start = true :=
  Tree.checkToFrom_split_eq box34449_12_gram0_run box34449_12_gram0_left_eq box34449_12_gram0_right_eq box34449_12_gram1_checked box34449_12_gram44_checked

def box34449_12 : CoherenceTree 11 := .box box34449_12_gram0

theorem box34449_12_checked : box34449_12.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (199376114722296, 199805979788291) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (199376114722296, 199805979788291)) (t := box34449_12_gram0)
    box34449_12_start_eq box34449_12_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
