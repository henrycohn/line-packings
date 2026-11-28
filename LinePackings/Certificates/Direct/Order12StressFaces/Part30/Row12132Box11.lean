module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12132_11_start : Option (Grid 12) := box12132_11_startRows.map Grid.ofRows
private theorem box12132_11_start_eq : (some (angleStart row12132Pattern row12132Cuts (207851678114774, 208221114021707))) = box12132_11_start := by decide +kernel

private def box12132_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_start.bind (run row12132Orientation.signs 9 0x21303210a1942130321021303210213051a4))).map Grid.toRows)
private def box12132_11_gram0_run0 : Option (Grid 12) := box12132_11_gram0_run0Rows.map Grid.ofRows
private theorem box12132_11_gram0_run0_eq : (box12132_11_start.bind (run row12132Orientation.signs 9 0x21303210a1942130321021303210213051a4)) = box12132_11_gram0_run0 := by decide +kernel

private theorem box12132_11_gram0_run : box12132_11_start.bind (run row12132Orientation.signs 9 0x21303210a1942130321021303210213051a4) = box12132_11_gram0_run0 :=
  box12132_11_gram0_run0_eq

private def box12132_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram0_run0 0 0 1 5 (21077046584609) false).map Grid.toRows)
private def box12132_11_gram0_left : Option (Grid 12) := box12132_11_gram0_leftRows.map Grid.ofRows
private theorem box12132_11_gram0_left_eq : splitChild? row12132Orientation.signs box12132_11_gram0_run0 0 0 1 5 (21077046584609) false = box12132_11_gram0_left := by decide +kernel

private def box12132_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram0_run0 0 0 1 5 (21077046584609) true).map Grid.toRows)
private def box12132_11_gram0_right : Option (Grid 12) := box12132_11_gram0_rightRows.map Grid.ofRows
private theorem box12132_11_gram0_right_eq : splitChild? row12132Orientation.signs box12132_11_gram0_run0 0 0 1 5 (21077046584609) true = box12132_11_gram0_right := by decide +kernel

private theorem box12132_11_gram1_run : box12132_11_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram0_left

private def box12132_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram0_left 0 0 1 5 (-72494987133940) false).map Grid.toRows)
private def box12132_11_gram1_left : Option (Grid 12) := box12132_11_gram1_leftRows.map Grid.ofRows
private theorem box12132_11_gram1_left_eq : splitChild? row12132Orientation.signs box12132_11_gram0_left 0 0 1 5 (-72494987133940) false = box12132_11_gram1_left := by decide +kernel

private def box12132_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram0_left 0 0 1 5 (-72494987133940) true).map Grid.toRows)
private def box12132_11_gram1_right : Option (Grid 12) := box12132_11_gram1_rightRows.map Grid.ofRows
private theorem box12132_11_gram1_right_eq : splitChild? row12132Orientation.signs box12132_11_gram0_left 0 0 1 5 (-72494987133940) true = box12132_11_gram1_right := by decide +kernel

private def box12132_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram1_left.bind (run row12132Orientation.signs 8 0x40314310403143104031431040314051))).map Grid.toRows)
private def box12132_11_gram2_run0 : Option (Grid 12) := box12132_11_gram2_run0Rows.map Grid.ofRows
private theorem box12132_11_gram2_run0_eq : (box12132_11_gram1_left.bind (run row12132Orientation.signs 8 0x40314310403143104031431040314051)) = box12132_11_gram2_run0 := by decide +kernel

private theorem box12132_11_gram2_run : box12132_11_gram1_left.bind (run row12132Orientation.signs 8 0x40314310403143104031431040314051) = box12132_11_gram2_run0 :=
  box12132_11_gram2_run0_eq

private def box12132_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram2_run0 0 0 3 10 (-116858542213403) false).map Grid.toRows)
private def box12132_11_gram2_left : Option (Grid 12) := box12132_11_gram2_leftRows.map Grid.ofRows
private theorem box12132_11_gram2_left_eq : splitChild? row12132Orientation.signs box12132_11_gram2_run0 0 0 3 10 (-116858542213403) false = box12132_11_gram2_left := by decide +kernel

private def box12132_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram2_run0 0 0 3 10 (-116858542213403) true).map Grid.toRows)
private def box12132_11_gram2_right : Option (Grid 12) := box12132_11_gram2_rightRows.map Grid.ofRows
private theorem box12132_11_gram2_right_eq : splitChild? row12132Orientation.signs box12132_11_gram2_run0 0 0 3 10 (-116858542213403) true = box12132_11_gram2_right := by decide +kernel

private def box12132_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram2_left.bind (run row12132Orientation.signs 10 0xa154504140315410431050414031431040314310))).map Grid.toRows)
private def box12132_11_gram3_run0 : Option (Grid 12) := box12132_11_gram3_run0Rows.map Grid.ofRows
private theorem box12132_11_gram3_run0_eq : (box12132_11_gram2_left.bind (run row12132Orientation.signs 10 0xa154504140315410431050414031431040314310)) = box12132_11_gram3_run0 := by decide +kernel

private theorem box12132_11_gram3_run : box12132_11_gram2_left.bind (run row12132Orientation.signs 10 0xa154504140315410431050414031431040314310) = box12132_11_gram3_run0 :=
  box12132_11_gram3_run0_eq

private def box12132_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram3_run0 0 0 1 10 (72712784612207) false).map Grid.toRows)
private def box12132_11_gram3_left : Option (Grid 12) := box12132_11_gram3_leftRows.map Grid.ofRows
private theorem box12132_11_gram3_left_eq : splitChild? row12132Orientation.signs box12132_11_gram3_run0 0 0 1 10 (72712784612207) false = box12132_11_gram3_left := by decide +kernel

private def box12132_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram3_run0 0 0 1 10 (72712784612207) true).map Grid.toRows)
private def box12132_11_gram3_right : Option (Grid 12) := box12132_11_gram3_rightRows.map Grid.ofRows
private theorem box12132_11_gram3_right_eq : splitChild? row12132Orientation.signs box12132_11_gram3_run0 0 0 1 10 (72712784612207) true = box12132_11_gram3_right := by decide +kernel

private def box12132_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram3_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_11_gram4_run0 : Option (Grid 12) := box12132_11_gram4_run0Rows.map Grid.ofRows
private theorem box12132_11_gram4_run0_eq : (box12132_11_gram3_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_11_gram4_run0 := by decide +kernel

private theorem box12132_11_gram4_run : box12132_11_gram3_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_11_gram4_run0 :=
  box12132_11_gram4_run0_eq

private def box12132_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram4_run0 0 0 1 5 (-119281003993215) false).map Grid.toRows)
private def box12132_11_gram4_left : Option (Grid 12) := box12132_11_gram4_leftRows.map Grid.ofRows
private theorem box12132_11_gram4_left_eq : splitChild? row12132Orientation.signs box12132_11_gram4_run0 0 0 1 5 (-119281003993215) false = box12132_11_gram4_left := by decide +kernel

private def box12132_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram4_run0 0 0 1 5 (-119281003993215) true).map Grid.toRows)
private def box12132_11_gram4_right : Option (Grid 12) := box12132_11_gram4_rightRows.map Grid.ofRows
private theorem box12132_11_gram4_right_eq : splitChild? row12132Orientation.signs box12132_11_gram4_run0 0 0 1 5 (-119281003993215) true = box12132_11_gram4_right := by decide +kernel

private def box12132_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram4_left.bind (run row12132Orientation.signs 7 0x951091a797549054405150415410))).map Grid.toRows)
private def box12132_11_gram5_run0 : Option (Grid 12) := box12132_11_gram5_run0Rows.map Grid.ofRows
private theorem box12132_11_gram5_run0_eq : (box12132_11_gram4_left.bind (run row12132Orientation.signs 7 0x951091a797549054405150415410)) = box12132_11_gram5_run0 := by decide +kernel

private theorem box12132_11_gram5_run : box12132_11_gram4_left.bind (run row12132Orientation.signs 7 0x951091a797549054405150415410) = box12132_11_gram5_run0 :=
  box12132_11_gram5_run0_eq

def box12132_11_gram5 : Tree 12 := .close 7 0x951091a797549054405150415410
private theorem box12132_11_gram5_checked : box12132_11_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram5_run (by decide +kernel)

private def box12132_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram4_right.bind (run row12132Orientation.signs 7 0x71a991a791a4a194974191a79751))).map Grid.toRows)
private def box12132_11_gram6_run0 : Option (Grid 12) := box12132_11_gram6_run0Rows.map Grid.ofRows
private theorem box12132_11_gram6_run0_eq : (box12132_11_gram4_right.bind (run row12132Orientation.signs 7 0x71a991a791a4a194974191a79751)) = box12132_11_gram6_run0 := by decide +kernel

private theorem box12132_11_gram6_run : box12132_11_gram4_right.bind (run row12132Orientation.signs 7 0x71a991a791a4a194974191a79751) = box12132_11_gram6_run0 :=
  box12132_11_gram6_run0_eq

def box12132_11_gram6 : Tree 12 := .close 7 0x71a991a791a4a194974191a79751
private theorem box12132_11_gram6_checked : box12132_11_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram6_run (by decide +kernel)

def box12132_11_gram4 : Tree 12 := .split 1 0x91a4 1 5 (-119281003993215) box12132_11_gram5 box12132_11_gram6
private theorem box12132_11_gram4_checked : box12132_11_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram4_run box12132_11_gram4_left_eq box12132_11_gram4_right_eq box12132_11_gram5_checked box12132_11_gram6_checked

private def box12132_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram3_right.bind (run row12132Orientation.signs 15 0x74517541752154a0215051a421a340a3508375a153a140a1a251a051a031))).map Grid.toRows)
private def box12132_11_gram7_run0 : Option (Grid 12) := box12132_11_gram7_run0Rows.map Grid.ofRows
private theorem box12132_11_gram7_run0_eq : (box12132_11_gram3_right.bind (run row12132Orientation.signs 15 0x74517541752154a0215051a421a340a3508375a153a140a1a251a051a031)) = box12132_11_gram7_run0 := by decide +kernel

private theorem box12132_11_gram7_run : box12132_11_gram3_right.bind (run row12132Orientation.signs 15 0x74517541752154a0215051a421a340a3508375a153a140a1a251a051a031) = box12132_11_gram7_run0 :=
  box12132_11_gram7_run0_eq

def box12132_11_gram7 : Tree 12 := .close 15 0x74517541752154a0215051a421a340a3508375a153a140a1a251a051a031
private theorem box12132_11_gram7_checked : box12132_11_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram7_run (by decide +kernel)

def box12132_11_gram3 : Tree 12 := .split 10 0xa154504140315410431050414031431040314310 1 10 (72712784612207) box12132_11_gram4 box12132_11_gram7
private theorem box12132_11_gram3_checked : box12132_11_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram3_run box12132_11_gram3_left_eq box12132_11_gram3_right_eq box12132_11_gram4_checked box12132_11_gram7_checked

private def box12132_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram2_right.bind (run row12132Orientation.signs 10 0xa154504140315410431050414031431040314310))).map Grid.toRows)
private def box12132_11_gram8_run0 : Option (Grid 12) := box12132_11_gram8_run0Rows.map Grid.ofRows
private theorem box12132_11_gram8_run0_eq : (box12132_11_gram2_right.bind (run row12132Orientation.signs 10 0xa154504140315410431050414031431040314310)) = box12132_11_gram8_run0 := by decide +kernel

private theorem box12132_11_gram8_run : box12132_11_gram2_right.bind (run row12132Orientation.signs 10 0xa154504140315410431050414031431040314310) = box12132_11_gram8_run0 :=
  box12132_11_gram8_run0_eq

private def box12132_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram8_run0 0 0 1 10 (72712784612207) false).map Grid.toRows)
private def box12132_11_gram8_left : Option (Grid 12) := box12132_11_gram8_leftRows.map Grid.ofRows
private theorem box12132_11_gram8_left_eq : splitChild? row12132Orientation.signs box12132_11_gram8_run0 0 0 1 10 (72712784612207) false = box12132_11_gram8_left := by decide +kernel

private def box12132_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram8_run0 0 0 1 10 (72712784612207) true).map Grid.toRows)
private def box12132_11_gram8_right : Option (Grid 12) := box12132_11_gram8_rightRows.map Grid.ofRows
private theorem box12132_11_gram8_right_eq : splitChild? row12132Orientation.signs box12132_11_gram8_run0 0 0 1 10 (72712784612207) true = box12132_11_gram8_right := by decide +kernel

private def box12132_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram8_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_11_gram9_run0 : Option (Grid 12) := box12132_11_gram9_run0Rows.map Grid.ofRows
private theorem box12132_11_gram9_run0_eq : (box12132_11_gram8_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_11_gram9_run0 := by decide +kernel

private theorem box12132_11_gram9_run : box12132_11_gram8_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_11_gram9_run0 :=
  box12132_11_gram9_run0_eq

private def box12132_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram9_run0 0 0 1 5 (-119281003993215) false).map Grid.toRows)
private def box12132_11_gram9_left : Option (Grid 12) := box12132_11_gram9_leftRows.map Grid.ofRows
private theorem box12132_11_gram9_left_eq : splitChild? row12132Orientation.signs box12132_11_gram9_run0 0 0 1 5 (-119281003993215) false = box12132_11_gram9_left := by decide +kernel

private def box12132_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram9_run0 0 0 1 5 (-119281003993215) true).map Grid.toRows)
private def box12132_11_gram9_right : Option (Grid 12) := box12132_11_gram9_rightRows.map Grid.ofRows
private theorem box12132_11_gram9_right_eq : splitChild? row12132Orientation.signs box12132_11_gram9_run0 0 0 1 5 (-119281003993215) true = box12132_11_gram9_right := by decide +kernel

private def box12132_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram9_left.bind (run row12132Orientation.signs 7 0x951091a797549054405150415410))).map Grid.toRows)
private def box12132_11_gram10_run0 : Option (Grid 12) := box12132_11_gram10_run0Rows.map Grid.ofRows
private theorem box12132_11_gram10_run0_eq : (box12132_11_gram9_left.bind (run row12132Orientation.signs 7 0x951091a797549054405150415410)) = box12132_11_gram10_run0 := by decide +kernel

private theorem box12132_11_gram10_run : box12132_11_gram9_left.bind (run row12132Orientation.signs 7 0x951091a797549054405150415410) = box12132_11_gram10_run0 :=
  box12132_11_gram10_run0_eq

def box12132_11_gram10 : Tree 12 := .close 7 0x951091a797549054405150415410
private theorem box12132_11_gram10_checked : box12132_11_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram10_run (by decide +kernel)

private def box12132_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram9_right.bind (run row12132Orientation.signs 7 0x71a991a791a4a194974191a79751))).map Grid.toRows)
private def box12132_11_gram11_run0 : Option (Grid 12) := box12132_11_gram11_run0Rows.map Grid.ofRows
private theorem box12132_11_gram11_run0_eq : (box12132_11_gram9_right.bind (run row12132Orientation.signs 7 0x71a991a791a4a194974191a79751)) = box12132_11_gram11_run0 := by decide +kernel

private theorem box12132_11_gram11_run : box12132_11_gram9_right.bind (run row12132Orientation.signs 7 0x71a991a791a4a194974191a79751) = box12132_11_gram11_run0 :=
  box12132_11_gram11_run0_eq

def box12132_11_gram11 : Tree 12 := .close 7 0x71a991a791a4a194974191a79751
private theorem box12132_11_gram11_checked : box12132_11_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram11_run (by decide +kernel)

def box12132_11_gram9 : Tree 12 := .split 1 0x91a4 1 5 (-119281003993215) box12132_11_gram10 box12132_11_gram11
private theorem box12132_11_gram9_checked : box12132_11_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram9_run box12132_11_gram9_left_eq box12132_11_gram9_right_eq box12132_11_gram10_checked box12132_11_gram11_checked

private def box12132_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram8_right.bind (run row12132Orientation.signs 10 0x715275919571975191a591a451a4a15475a154a1))).map Grid.toRows)
private def box12132_11_gram12_run0 : Option (Grid 12) := box12132_11_gram12_run0Rows.map Grid.ofRows
private theorem box12132_11_gram12_run0_eq : (box12132_11_gram8_right.bind (run row12132Orientation.signs 10 0x715275919571975191a591a451a4a15475a154a1)) = box12132_11_gram12_run0 := by decide +kernel

private theorem box12132_11_gram12_run : box12132_11_gram8_right.bind (run row12132Orientation.signs 10 0x715275919571975191a591a451a4a15475a154a1) = box12132_11_gram12_run0 :=
  box12132_11_gram12_run0_eq

def box12132_11_gram12 : Tree 12 := .close 10 0x715275919571975191a591a451a4a15475a154a1
private theorem box12132_11_gram12_checked : box12132_11_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram12_run (by decide +kernel)

def box12132_11_gram8 : Tree 12 := .split 10 0xa154504140315410431050414031431040314310 1 10 (72712784612207) box12132_11_gram9 box12132_11_gram12
private theorem box12132_11_gram8_checked : box12132_11_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram8_run box12132_11_gram8_left_eq box12132_11_gram8_right_eq box12132_11_gram9_checked box12132_11_gram12_checked

def box12132_11_gram2 : Tree 12 := .split 8 0x40314310403143104031431040314051 3 10 (-116858542213403) box12132_11_gram3 box12132_11_gram8
private theorem box12132_11_gram2_checked : box12132_11_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram2_run box12132_11_gram2_left_eq box12132_11_gram2_right_eq box12132_11_gram3_checked box12132_11_gram8_checked

private theorem box12132_11_gram13_run : box12132_11_gram1_right.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram1_right :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram1_right

private def box12132_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram1_right 0 0 3 10 (-116858542213403) false).map Grid.toRows)
private def box12132_11_gram13_left : Option (Grid 12) := box12132_11_gram13_leftRows.map Grid.ofRows
private theorem box12132_11_gram13_left_eq : splitChild? row12132Orientation.signs box12132_11_gram1_right 0 0 3 10 (-116858542213403) false = box12132_11_gram13_left := by decide +kernel

private def box12132_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram1_right 0 0 3 10 (-116858542213403) true).map Grid.toRows)
private def box12132_11_gram13_right : Option (Grid 12) := box12132_11_gram13_rightRows.map Grid.ofRows
private theorem box12132_11_gram13_right_eq : splitChild? row12132Orientation.signs box12132_11_gram1_right 0 0 3 10 (-116858542213403) true = box12132_11_gram13_right := by decide +kernel

private def box12132_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram13_left.bind (run row12132Orientation.signs 3 0x975191a4a173))).map Grid.toRows)
private def box12132_11_gram14_run0 : Option (Grid 12) := box12132_11_gram14_run0Rows.map Grid.ofRows
private theorem box12132_11_gram14_run0_eq : (box12132_11_gram13_left.bind (run row12132Orientation.signs 3 0x975191a4a173)) = box12132_11_gram14_run0 := by decide +kernel

private theorem box12132_11_gram14_run : box12132_11_gram13_left.bind (run row12132Orientation.signs 3 0x975191a4a173) = box12132_11_gram14_run0 :=
  box12132_11_gram14_run0_eq

private def box12132_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram14_run0 0 0 1 10 (80925531998499) false).map Grid.toRows)
private def box12132_11_gram14_left : Option (Grid 12) := box12132_11_gram14_leftRows.map Grid.ofRows
private theorem box12132_11_gram14_left_eq : splitChild? row12132Orientation.signs box12132_11_gram14_run0 0 0 1 10 (80925531998499) false = box12132_11_gram14_left := by decide +kernel

private def box12132_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram14_run0 0 0 1 10 (80925531998499) true).map Grid.toRows)
private def box12132_11_gram14_right : Option (Grid 12) := box12132_11_gram14_rightRows.map Grid.ofRows
private theorem box12132_11_gram14_right_eq : splitChild? row12132Orientation.signs box12132_11_gram14_run0 0 0 1 10 (80925531998499) true = box12132_11_gram14_right := by decide +kernel

private def box12132_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram14_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_11_gram15_run0 : Option (Grid 12) := box12132_11_gram15_run0Rows.map Grid.ofRows
private theorem box12132_11_gram15_run0_eq : (box12132_11_gram14_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_11_gram15_run0 := by decide +kernel

private theorem box12132_11_gram15_run : box12132_11_gram14_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_11_gram15_run0 :=
  box12132_11_gram15_run0_eq

private def box12132_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram15_run0 0 0 1 5 (-25708970274666) false).map Grid.toRows)
private def box12132_11_gram15_left : Option (Grid 12) := box12132_11_gram15_leftRows.map Grid.ofRows
private theorem box12132_11_gram15_left_eq : splitChild? row12132Orientation.signs box12132_11_gram15_run0 0 0 1 5 (-25708970274666) false = box12132_11_gram15_left := by decide +kernel

private def box12132_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram15_run0 0 0 1 5 (-25708970274666) true).map Grid.toRows)
private def box12132_11_gram15_right : Option (Grid 12) := box12132_11_gram15_rightRows.map Grid.ofRows
private theorem box12132_11_gram15_right_eq : splitChild? row12132Orientation.signs box12132_11_gram15_run0 0 0 1 5 (-25708970274666) true = box12132_11_gram15_right := by decide +kernel

private def box12132_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram15_left.bind (run row12132Orientation.signs 6 0x71a991a791a4a19491a79751))).map Grid.toRows)
private def box12132_11_gram16_run0 : Option (Grid 12) := box12132_11_gram16_run0Rows.map Grid.ofRows
private theorem box12132_11_gram16_run0_eq : (box12132_11_gram15_left.bind (run row12132Orientation.signs 6 0x71a991a791a4a19491a79751)) = box12132_11_gram16_run0 := by decide +kernel

private theorem box12132_11_gram16_run : box12132_11_gram15_left.bind (run row12132Orientation.signs 6 0x71a991a791a4a19491a79751) = box12132_11_gram16_run0 :=
  box12132_11_gram16_run0_eq

def box12132_11_gram16 : Tree 12 := .close 6 0x71a991a791a4a19491a79751
private theorem box12132_11_gram16_checked : box12132_11_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram16_run (by decide +kernel)

private def box12132_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram15_right.bind (run row12132Orientation.signs 6 0x71a991a791a4a19491a79751))).map Grid.toRows)
private def box12132_11_gram17_run0 : Option (Grid 12) := box12132_11_gram17_run0Rows.map Grid.ofRows
private theorem box12132_11_gram17_run0_eq : (box12132_11_gram15_right.bind (run row12132Orientation.signs 6 0x71a991a791a4a19491a79751)) = box12132_11_gram17_run0 := by decide +kernel

private theorem box12132_11_gram17_run : box12132_11_gram15_right.bind (run row12132Orientation.signs 6 0x71a991a791a4a19491a79751) = box12132_11_gram17_run0 :=
  box12132_11_gram17_run0_eq

def box12132_11_gram17 : Tree 12 := .close 6 0x71a991a791a4a19491a79751
private theorem box12132_11_gram17_checked : box12132_11_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram17_run (by decide +kernel)

def box12132_11_gram15 : Tree 12 := .split 1 0x91a4 1 5 (-25708970274666) box12132_11_gram16 box12132_11_gram17
private theorem box12132_11_gram15_checked : box12132_11_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram15_run box12132_11_gram15_left_eq box12132_11_gram15_right_eq box12132_11_gram16_checked box12132_11_gram17_checked

private def box12132_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram14_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371))).map Grid.toRows)
private def box12132_11_gram18_run0 : Option (Grid 12) := box12132_11_gram18_run0Rows.map Grid.ofRows
private theorem box12132_11_gram18_run0_eq : (box12132_11_gram14_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371)) = box12132_11_gram18_run0 := by decide +kernel

private theorem box12132_11_gram18_run : box12132_11_gram14_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371) = box12132_11_gram18_run0 :=
  box12132_11_gram18_run0_eq

def box12132_11_gram18 : Tree 12 := .close 7 0x93a793a1a391975193a791a4a371
private theorem box12132_11_gram18_checked : box12132_11_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram18_run (by decide +kernel)

def box12132_11_gram14 : Tree 12 := .split 3 0x975191a4a173 1 10 (80925531998499) box12132_11_gram15 box12132_11_gram18
private theorem box12132_11_gram14_checked : box12132_11_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram14_run box12132_11_gram14_left_eq box12132_11_gram14_right_eq box12132_11_gram15_checked box12132_11_gram18_checked

private theorem box12132_11_gram19_run : box12132_11_gram13_right.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram13_right :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram13_right

private def box12132_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram13_right 0 0 1 10 (89686575934147) false).map Grid.toRows)
private def box12132_11_gram19_left : Option (Grid 12) := box12132_11_gram19_leftRows.map Grid.ofRows
private theorem box12132_11_gram19_left_eq : splitChild? row12132Orientation.signs box12132_11_gram13_right 0 0 1 10 (89686575934147) false = box12132_11_gram19_left := by decide +kernel

private def box12132_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram13_right 0 0 1 10 (89686575934147) true).map Grid.toRows)
private def box12132_11_gram19_right : Option (Grid 12) := box12132_11_gram19_rightRows.map Grid.ofRows
private theorem box12132_11_gram19_right_eq : splitChild? row12132Orientation.signs box12132_11_gram13_right 0 0 1 10 (89686575934147) true = box12132_11_gram19_right := by decide +kernel

private def box12132_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram19_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_11_gram20_run0 : Option (Grid 12) := box12132_11_gram20_run0Rows.map Grid.ofRows
private theorem box12132_11_gram20_run0_eq : (box12132_11_gram19_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_11_gram20_run0 := by decide +kernel

private theorem box12132_11_gram20_run : box12132_11_gram19_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_11_gram20_run0 :=
  box12132_11_gram20_run0_eq

private def box12132_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram20_run0 0 0 1 5 (-25708970274666) false).map Grid.toRows)
private def box12132_11_gram20_left : Option (Grid 12) := box12132_11_gram20_leftRows.map Grid.ofRows
private theorem box12132_11_gram20_left_eq : splitChild? row12132Orientation.signs box12132_11_gram20_run0 0 0 1 5 (-25708970274666) false = box12132_11_gram20_left := by decide +kernel

private def box12132_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram20_run0 0 0 1 5 (-25708970274666) true).map Grid.toRows)
private def box12132_11_gram20_right : Option (Grid 12) := box12132_11_gram20_rightRows.map Grid.ofRows
private theorem box12132_11_gram20_right_eq : splitChild? row12132Orientation.signs box12132_11_gram20_run0 0 0 1 5 (-25708970274666) true = box12132_11_gram20_right := by decide +kernel

private def box12132_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram20_left.bind (run row12132Orientation.signs 3 0x9751a0514051))).map Grid.toRows)
private def box12132_11_gram21_run0 : Option (Grid 12) := box12132_11_gram21_run0Rows.map Grid.ofRows
private theorem box12132_11_gram21_run0_eq : (box12132_11_gram20_left.bind (run row12132Orientation.signs 3 0x9751a0514051)) = box12132_11_gram21_run0 := by decide +kernel

private theorem box12132_11_gram21_run : box12132_11_gram20_left.bind (run row12132Orientation.signs 3 0x9751a0514051) = box12132_11_gram21_run0 :=
  box12132_11_gram21_run0_eq

private def box12132_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram21_run0 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box12132_11_gram21_left : Option (Grid 12) := box12132_11_gram21_leftRows.map Grid.ofRows
private theorem box12132_11_gram21_left_eq : splitChild? row12132Orientation.signs box12132_11_gram21_run0 0 0 3 10 (-71177256309251) false = box12132_11_gram21_left := by decide +kernel

private def box12132_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram21_run0 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box12132_11_gram21_right : Option (Grid 12) := box12132_11_gram21_rightRows.map Grid.ofRows
private theorem box12132_11_gram21_right_eq : splitChild? row12132Orientation.signs box12132_11_gram21_run0 0 0 3 10 (-71177256309251) true = box12132_11_gram21_right := by decide +kernel

private theorem box12132_11_gram22_run : box12132_11_gram21_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram21_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram21_left

private def box12132_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram21_left 0 0 1 10 (57591273169622) false).map Grid.toRows)
private def box12132_11_gram22_left : Option (Grid 12) := box12132_11_gram22_leftRows.map Grid.ofRows
private theorem box12132_11_gram22_left_eq : splitChild? row12132Orientation.signs box12132_11_gram21_left 0 0 1 10 (57591273169622) false = box12132_11_gram22_left := by decide +kernel

private def box12132_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram21_left 0 0 1 10 (57591273169622) true).map Grid.toRows)
private def box12132_11_gram22_right : Option (Grid 12) := box12132_11_gram22_rightRows.map Grid.ofRows
private theorem box12132_11_gram22_right_eq : splitChild? row12132Orientation.signs box12132_11_gram21_left 0 0 1 10 (57591273169622) true = box12132_11_gram22_right := by decide +kernel

private def box12132_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram22_left.bind (run row12132Orientation.signs 8 0x7041703171a991a791a470a140a1a031))).map Grid.toRows)
private def box12132_11_gram23_run0 : Option (Grid 12) := box12132_11_gram23_run0Rows.map Grid.ofRows
private theorem box12132_11_gram23_run0_eq : (box12132_11_gram22_left.bind (run row12132Orientation.signs 8 0x7041703171a991a791a470a140a1a031)) = box12132_11_gram23_run0 := by decide +kernel

private theorem box12132_11_gram23_run : box12132_11_gram22_left.bind (run row12132Orientation.signs 8 0x7041703171a991a791a470a140a1a031) = box12132_11_gram23_run0 :=
  box12132_11_gram23_run0_eq

def box12132_11_gram23 : Tree 12 := .close 8 0x7041703171a991a791a470a140a1a031
private theorem box12132_11_gram23_checked : box12132_11_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram23_run (by decide +kernel)

private def box12132_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram22_right.bind (run row12132Orientation.signs 4 0x957191a791a475a1))).map Grid.toRows)
private def box12132_11_gram24_run0 : Option (Grid 12) := box12132_11_gram24_run0Rows.map Grid.ofRows
private theorem box12132_11_gram24_run0_eq : (box12132_11_gram22_right.bind (run row12132Orientation.signs 4 0x957191a791a475a1)) = box12132_11_gram24_run0 := by decide +kernel

private theorem box12132_11_gram24_run : box12132_11_gram22_right.bind (run row12132Orientation.signs 4 0x957191a791a475a1) = box12132_11_gram24_run0 :=
  box12132_11_gram24_run0_eq

def box12132_11_gram24 : Tree 12 := .close 4 0x957191a791a475a1
private theorem box12132_11_gram24_checked : box12132_11_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram24_run (by decide +kernel)

def box12132_11_gram22 : Tree 12 := .split 0 0x0 1 10 (57591273169622) box12132_11_gram23 box12132_11_gram24
private theorem box12132_11_gram22_checked : box12132_11_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram22_run box12132_11_gram22_left_eq box12132_11_gram22_right_eq box12132_11_gram23_checked box12132_11_gram24_checked

private def box12132_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram21_right.bind (run row12132Orientation.signs 5 0x40314310403143104031))).map Grid.toRows)
private def box12132_11_gram25_run0 : Option (Grid 12) := box12132_11_gram25_run0Rows.map Grid.ofRows
private theorem box12132_11_gram25_run0_eq : (box12132_11_gram21_right.bind (run row12132Orientation.signs 5 0x40314310403143104031)) = box12132_11_gram25_run0 := by decide +kernel

private theorem box12132_11_gram25_run : box12132_11_gram21_right.bind (run row12132Orientation.signs 5 0x40314310403143104031) = box12132_11_gram25_run0 :=
  box12132_11_gram25_run0_eq

private def box12132_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram25_run0 0 0 1 10 (57591273169622) false).map Grid.toRows)
private def box12132_11_gram25_left : Option (Grid 12) := box12132_11_gram25_leftRows.map Grid.ofRows
private theorem box12132_11_gram25_left_eq : splitChild? row12132Orientation.signs box12132_11_gram25_run0 0 0 1 10 (57591273169622) false = box12132_11_gram25_left := by decide +kernel

private def box12132_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram25_run0 0 0 1 10 (57591273169622) true).map Grid.toRows)
private def box12132_11_gram25_right : Option (Grid 12) := box12132_11_gram25_rightRows.map Grid.ofRows
private theorem box12132_11_gram25_right_eq : splitChild? row12132Orientation.signs box12132_11_gram25_run0 0 0 1 10 (57591273169622) true = box12132_11_gram25_right := by decide +kernel

private def box12132_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram25_left.bind (run row12132Orientation.signs 6 0x10a991a790a440a1a041a031))).map Grid.toRows)
private def box12132_11_gram26_run0 : Option (Grid 12) := box12132_11_gram26_run0Rows.map Grid.ofRows
private theorem box12132_11_gram26_run0_eq : (box12132_11_gram25_left.bind (run row12132Orientation.signs 6 0x10a991a790a440a1a041a031)) = box12132_11_gram26_run0 := by decide +kernel

private theorem box12132_11_gram26_run : box12132_11_gram25_left.bind (run row12132Orientation.signs 6 0x10a991a790a440a1a041a031) = box12132_11_gram26_run0 :=
  box12132_11_gram26_run0_eq

def box12132_11_gram26 : Tree 12 := .close 6 0x10a991a790a440a1a041a031
private theorem box12132_11_gram26_checked : box12132_11_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram26_run (by decide +kernel)

private def box12132_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram25_right.bind (run row12132Orientation.signs 4 0x957191a791a475a1))).map Grid.toRows)
private def box12132_11_gram27_run0 : Option (Grid 12) := box12132_11_gram27_run0Rows.map Grid.ofRows
private theorem box12132_11_gram27_run0_eq : (box12132_11_gram25_right.bind (run row12132Orientation.signs 4 0x957191a791a475a1)) = box12132_11_gram27_run0 := by decide +kernel

private theorem box12132_11_gram27_run : box12132_11_gram25_right.bind (run row12132Orientation.signs 4 0x957191a791a475a1) = box12132_11_gram27_run0 :=
  box12132_11_gram27_run0_eq

def box12132_11_gram27 : Tree 12 := .close 4 0x957191a791a475a1
private theorem box12132_11_gram27_checked : box12132_11_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram27_run (by decide +kernel)

def box12132_11_gram25 : Tree 12 := .split 5 0x40314310403143104031 1 10 (57591273169622) box12132_11_gram26 box12132_11_gram27
private theorem box12132_11_gram25_checked : box12132_11_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram25_run box12132_11_gram25_left_eq box12132_11_gram25_right_eq box12132_11_gram26_checked box12132_11_gram27_checked

def box12132_11_gram21 : Tree 12 := .split 3 0x9751a0514051 3 10 (-71177256309251) box12132_11_gram22 box12132_11_gram25
private theorem box12132_11_gram21_checked : box12132_11_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram21_run box12132_11_gram21_left_eq box12132_11_gram21_right_eq box12132_11_gram22_checked box12132_11_gram25_checked

private def box12132_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram20_right.bind (run row12132Orientation.signs 12 0xa57375a153a1a37171a991a791a4a19491a7917575a19751))).map Grid.toRows)
private def box12132_11_gram28_run0 : Option (Grid 12) := box12132_11_gram28_run0Rows.map Grid.ofRows
private theorem box12132_11_gram28_run0_eq : (box12132_11_gram20_right.bind (run row12132Orientation.signs 12 0xa57375a153a1a37171a991a791a4a19491a7917575a19751)) = box12132_11_gram28_run0 := by decide +kernel

private theorem box12132_11_gram28_run : box12132_11_gram20_right.bind (run row12132Orientation.signs 12 0xa57375a153a1a37171a991a791a4a19491a7917575a19751) = box12132_11_gram28_run0 :=
  box12132_11_gram28_run0_eq

def box12132_11_gram28 : Tree 12 := .close 12 0xa57375a153a1a37171a991a791a4a19491a7917575a19751
private theorem box12132_11_gram28_checked : box12132_11_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram28_run (by decide +kernel)

def box12132_11_gram20 : Tree 12 := .split 1 0x91a4 1 5 (-25708970274666) box12132_11_gram21 box12132_11_gram28
private theorem box12132_11_gram20_checked : box12132_11_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram20_run box12132_11_gram20_left_eq box12132_11_gram20_right_eq box12132_11_gram21_checked box12132_11_gram28_checked

private def box12132_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram19_right.bind (run row12132Orientation.signs 11 0xa197a19497a1975171a991a4a194975191a451a4a154))).map Grid.toRows)
private def box12132_11_gram29_run0 : Option (Grid 12) := box12132_11_gram29_run0Rows.map Grid.ofRows
private theorem box12132_11_gram29_run0_eq : (box12132_11_gram19_right.bind (run row12132Orientation.signs 11 0xa197a19497a1975171a991a4a194975191a451a4a154)) = box12132_11_gram29_run0 := by decide +kernel

private theorem box12132_11_gram29_run : box12132_11_gram19_right.bind (run row12132Orientation.signs 11 0xa197a19497a1975171a991a4a194975191a451a4a154) = box12132_11_gram29_run0 :=
  box12132_11_gram29_run0_eq

def box12132_11_gram29 : Tree 12 := .close 11 0xa197a19497a1975171a991a4a194975191a451a4a154
private theorem box12132_11_gram29_checked : box12132_11_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram29_run (by decide +kernel)

def box12132_11_gram19 : Tree 12 := .split 0 0x0 1 10 (89686575934147) box12132_11_gram20 box12132_11_gram29
private theorem box12132_11_gram19_checked : box12132_11_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram19_run box12132_11_gram19_left_eq box12132_11_gram19_right_eq box12132_11_gram20_checked box12132_11_gram29_checked

def box12132_11_gram13 : Tree 12 := .split 0 0x0 3 10 (-116858542213403) box12132_11_gram14 box12132_11_gram19
private theorem box12132_11_gram13_checked : box12132_11_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram13_run box12132_11_gram13_left_eq box12132_11_gram13_right_eq box12132_11_gram14_checked box12132_11_gram19_checked

def box12132_11_gram1 : Tree 12 := .split 0 0x0 1 5 (-72494987133940) box12132_11_gram2 box12132_11_gram13
private theorem box12132_11_gram1_checked : box12132_11_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram1_run box12132_11_gram1_left_eq box12132_11_gram1_right_eq box12132_11_gram2_checked box12132_11_gram13_checked

private theorem box12132_11_gram30_run : box12132_11_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram0_right

private def box12132_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram0_right 0 0 1 5 (114649080303158) false).map Grid.toRows)
private def box12132_11_gram30_left : Option (Grid 12) := box12132_11_gram30_leftRows.map Grid.ofRows
private theorem box12132_11_gram30_left_eq : splitChild? row12132Orientation.signs box12132_11_gram0_right 0 0 1 5 (114649080303158) false = box12132_11_gram30_left := by decide +kernel

private def box12132_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram0_right 0 0 1 5 (114649080303158) true).map Grid.toRows)
private def box12132_11_gram30_right : Option (Grid 12) := box12132_11_gram30_rightRows.map Grid.ofRows
private theorem box12132_11_gram30_right_eq : splitChild? row12132Orientation.signs box12132_11_gram0_right 0 0 1 5 (114649080303158) true = box12132_11_gram30_right := by decide +kernel

private theorem box12132_11_gram31_run : box12132_11_gram30_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram30_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram30_left

private def box12132_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram30_left 0 0 3 10 (-116858542213403) false).map Grid.toRows)
private def box12132_11_gram31_left : Option (Grid 12) := box12132_11_gram31_leftRows.map Grid.ofRows
private theorem box12132_11_gram31_left_eq : splitChild? row12132Orientation.signs box12132_11_gram30_left 0 0 3 10 (-116858542213403) false = box12132_11_gram31_left := by decide +kernel

private def box12132_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram30_left 0 0 3 10 (-116858542213403) true).map Grid.toRows)
private def box12132_11_gram31_right : Option (Grid 12) := box12132_11_gram31_rightRows.map Grid.ofRows
private theorem box12132_11_gram31_right_eq : splitChild? row12132Orientation.signs box12132_11_gram30_left 0 0 3 10 (-116858542213403) true = box12132_11_gram31_right := by decide +kernel

private theorem box12132_11_gram32_run : box12132_11_gram31_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram31_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram31_left

private def box12132_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram31_left 0 0 1 10 (80925531998499) false).map Grid.toRows)
private def box12132_11_gram32_left : Option (Grid 12) := box12132_11_gram32_leftRows.map Grid.ofRows
private theorem box12132_11_gram32_left_eq : splitChild? row12132Orientation.signs box12132_11_gram31_left 0 0 1 10 (80925531998499) false = box12132_11_gram32_left := by decide +kernel

private def box12132_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram31_left 0 0 1 10 (80925531998499) true).map Grid.toRows)
private def box12132_11_gram32_right : Option (Grid 12) := box12132_11_gram32_rightRows.map Grid.ofRows
private theorem box12132_11_gram32_right_eq : splitChild? row12132Orientation.signs box12132_11_gram31_left 0 0 1 10 (80925531998499) true = box12132_11_gram32_right := by decide +kernel

private theorem box12132_11_gram33_run : box12132_11_gram32_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram32_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram32_left

private def box12132_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram32_left 0 0 1 5 (67863063443883) false).map Grid.toRows)
private def box12132_11_gram33_left : Option (Grid 12) := box12132_11_gram33_leftRows.map Grid.ofRows
private theorem box12132_11_gram33_left_eq : splitChild? row12132Orientation.signs box12132_11_gram32_left 0 0 1 5 (67863063443883) false = box12132_11_gram33_left := by decide +kernel

private def box12132_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram32_left 0 0 1 5 (67863063443883) true).map Grid.toRows)
private def box12132_11_gram33_right : Option (Grid 12) := box12132_11_gram33_rightRows.map Grid.ofRows
private theorem box12132_11_gram33_right_eq : splitChild? row12132Orientation.signs box12132_11_gram32_left 0 0 1 5 (67863063443883) true = box12132_11_gram33_right := by decide +kernel

private theorem box12132_11_gram34_run : box12132_11_gram33_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram33_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram33_left

private def box12132_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram33_left 0 0 3 10 (-162539828117555) false).map Grid.toRows)
private def box12132_11_gram34_left : Option (Grid 12) := box12132_11_gram34_leftRows.map Grid.ofRows
private theorem box12132_11_gram34_left_eq : splitChild? row12132Orientation.signs box12132_11_gram33_left 0 0 3 10 (-162539828117555) false = box12132_11_gram34_left := by decide +kernel

private def box12132_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram33_left 0 0 3 10 (-162539828117555) true).map Grid.toRows)
private def box12132_11_gram34_right : Option (Grid 12) := box12132_11_gram34_rightRows.map Grid.ofRows
private theorem box12132_11_gram34_right_eq : splitChild? row12132Orientation.signs box12132_11_gram33_left 0 0 3 10 (-162539828117555) true = box12132_11_gram34_right := by decide +kernel

private def box12132_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram34_left.bind (run row12132Orientation.signs 11 0xa19791a4a19497a171a991a797a5719575a191a4a173))).map Grid.toRows)
private def box12132_11_gram35_run0 : Option (Grid 12) := box12132_11_gram35_run0Rows.map Grid.ofRows
private theorem box12132_11_gram35_run0_eq : (box12132_11_gram34_left.bind (run row12132Orientation.signs 11 0xa19791a4a19497a171a991a797a5719575a191a4a173)) = box12132_11_gram35_run0 := by decide +kernel

private theorem box12132_11_gram35_run : box12132_11_gram34_left.bind (run row12132Orientation.signs 11 0xa19791a4a19497a171a991a797a5719575a191a4a173) = box12132_11_gram35_run0 :=
  box12132_11_gram35_run0_eq

def box12132_11_gram35 : Tree 12 := .close 11 0xa19791a4a19497a171a991a797a5719575a191a4a173
private theorem box12132_11_gram35_checked : box12132_11_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram35_run (by decide +kernel)

private theorem box12132_11_gram36_run : box12132_11_gram34_right.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram34_right :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram34_right

private def box12132_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram34_right 0 0 1 10 (53210751201798) false).map Grid.toRows)
private def box12132_11_gram36_left : Option (Grid 12) := box12132_11_gram36_leftRows.map Grid.ofRows
private theorem box12132_11_gram36_left_eq : splitChild? row12132Orientation.signs box12132_11_gram34_right 0 0 1 10 (53210751201798) false = box12132_11_gram36_left := by decide +kernel

private def box12132_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram34_right 0 0 1 10 (53210751201798) true).map Grid.toRows)
private def box12132_11_gram36_right : Option (Grid 12) := box12132_11_gram36_rightRows.map Grid.ofRows
private theorem box12132_11_gram36_right_eq : splitChild? row12132Orientation.signs box12132_11_gram34_right 0 0 1 10 (53210751201798) true = box12132_11_gram36_right := by decide +kernel

private def box12132_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram36_left.bind (run row12132Orientation.signs 5 0x71a991a797a591a475a1))).map Grid.toRows)
private def box12132_11_gram37_run0 : Option (Grid 12) := box12132_11_gram37_run0Rows.map Grid.ofRows
private theorem box12132_11_gram37_run0_eq : (box12132_11_gram36_left.bind (run row12132Orientation.signs 5 0x71a991a797a591a475a1)) = box12132_11_gram37_run0 := by decide +kernel

private theorem box12132_11_gram37_run : box12132_11_gram36_left.bind (run row12132Orientation.signs 5 0x71a991a797a591a475a1) = box12132_11_gram37_run0 :=
  box12132_11_gram37_run0_eq

def box12132_11_gram37 : Tree 12 := .close 5 0x71a991a797a591a475a1
private theorem box12132_11_gram37_checked : box12132_11_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram37_run (by decide +kernel)

private def box12132_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram36_right.bind (run row12132Orientation.signs 3 0x517475a154a1))).map Grid.toRows)
private def box12132_11_gram38_run0 : Option (Grid 12) := box12132_11_gram38_run0Rows.map Grid.ofRows
private theorem box12132_11_gram38_run0_eq : (box12132_11_gram36_right.bind (run row12132Orientation.signs 3 0x517475a154a1)) = box12132_11_gram38_run0 := by decide +kernel

private theorem box12132_11_gram38_run : box12132_11_gram36_right.bind (run row12132Orientation.signs 3 0x517475a154a1) = box12132_11_gram38_run0 :=
  box12132_11_gram38_run0_eq

def box12132_11_gram38 : Tree 12 := .close 3 0x517475a154a1
private theorem box12132_11_gram38_checked : box12132_11_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram38_run (by decide +kernel)

def box12132_11_gram36 : Tree 12 := .split 0 0x0 1 10 (53210751201798) box12132_11_gram37 box12132_11_gram38
private theorem box12132_11_gram36_checked : box12132_11_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram36_run box12132_11_gram36_left_eq box12132_11_gram36_right_eq box12132_11_gram37_checked box12132_11_gram38_checked

def box12132_11_gram34 : Tree 12 := .split 0 0x0 3 10 (-162539828117555) box12132_11_gram35 box12132_11_gram36
private theorem box12132_11_gram34_checked : box12132_11_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram34_run box12132_11_gram34_left_eq box12132_11_gram34_right_eq box12132_11_gram35_checked box12132_11_gram36_checked

private theorem box12132_11_gram39_run : box12132_11_gram33_right.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram33_right :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram33_right

private def box12132_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram33_right 0 0 3 10 (-162539828117555) false).map Grid.toRows)
private def box12132_11_gram39_left : Option (Grid 12) := box12132_11_gram39_leftRows.map Grid.ofRows
private theorem box12132_11_gram39_left_eq : splitChild? row12132Orientation.signs box12132_11_gram33_right 0 0 3 10 (-162539828117555) false = box12132_11_gram39_left := by decide +kernel

private def box12132_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram33_right 0 0 3 10 (-162539828117555) true).map Grid.toRows)
private def box12132_11_gram39_right : Option (Grid 12) := box12132_11_gram39_rightRows.map Grid.ofRows
private theorem box12132_11_gram39_right_eq : splitChild? row12132Orientation.signs box12132_11_gram33_right 0 0 3 10 (-162539828117555) true = box12132_11_gram39_right := by decide +kernel

private def box12132_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram39_left.bind (run row12132Orientation.signs 9 0x75a3531053a750a2a25154a191a4a173a031))).map Grid.toRows)
private def box12132_11_gram40_run0 : Option (Grid 12) := box12132_11_gram40_run0Rows.map Grid.ofRows
private theorem box12132_11_gram40_run0_eq : (box12132_11_gram39_left.bind (run row12132Orientation.signs 9 0x75a3531053a750a2a25154a191a4a173a031)) = box12132_11_gram40_run0 := by decide +kernel

private theorem box12132_11_gram40_run : box12132_11_gram39_left.bind (run row12132Orientation.signs 9 0x75a3531053a750a2a25154a191a4a173a031) = box12132_11_gram40_run0 :=
  box12132_11_gram40_run0_eq

private def box12132_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram40_run0 0 0 1 5 (91256071873520) false).map Grid.toRows)
private def box12132_11_gram40_left : Option (Grid 12) := box12132_11_gram40_leftRows.map Grid.ofRows
private theorem box12132_11_gram40_left_eq : splitChild? row12132Orientation.signs box12132_11_gram40_run0 0 0 1 5 (91256071873520) false = box12132_11_gram40_left := by decide +kernel

private def box12132_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram40_run0 0 0 1 5 (91256071873520) true).map Grid.toRows)
private def box12132_11_gram40_right : Option (Grid 12) := box12132_11_gram40_rightRows.map Grid.ofRows
private theorem box12132_11_gram40_right_eq : splitChild? row12132Orientation.signs box12132_11_gram40_run0 0 0 1 5 (91256071873520) true = box12132_11_gram40_right := by decide +kernel

private def box12132_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram40_left.bind (run row12132Orientation.signs 9 0x95a495715471754171a991a797a5517475a1))).map Grid.toRows)
private def box12132_11_gram41_run0 : Option (Grid 12) := box12132_11_gram41_run0Rows.map Grid.ofRows
private theorem box12132_11_gram41_run0_eq : (box12132_11_gram40_left.bind (run row12132Orientation.signs 9 0x95a495715471754171a991a797a5517475a1)) = box12132_11_gram41_run0 := by decide +kernel

private theorem box12132_11_gram41_run : box12132_11_gram40_left.bind (run row12132Orientation.signs 9 0x95a495715471754171a991a797a5517475a1) = box12132_11_gram41_run0 :=
  box12132_11_gram41_run0_eq

def box12132_11_gram41 : Tree 12 := .close 9 0x95a495715471754171a991a797a5517475a1
private theorem box12132_11_gram41_checked : box12132_11_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram41_run (by decide +kernel)

private def box12132_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram40_right.bind (run row12132Orientation.signs 3 0x53a775415310))).map Grid.toRows)
private def box12132_11_gram42_run0 : Option (Grid 12) := box12132_11_gram42_run0Rows.map Grid.ofRows
private theorem box12132_11_gram42_run0_eq : (box12132_11_gram40_right.bind (run row12132Orientation.signs 3 0x53a775415310)) = box12132_11_gram42_run0 := by decide +kernel

private theorem box12132_11_gram42_run : box12132_11_gram40_right.bind (run row12132Orientation.signs 3 0x53a775415310) = box12132_11_gram42_run0 :=
  box12132_11_gram42_run0_eq

def box12132_11_gram42 : Tree 12 := .close 3 0x53a775415310
private theorem box12132_11_gram42_checked : box12132_11_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram42_run (by decide +kernel)

def box12132_11_gram40 : Tree 12 := .split 9 0x75a3531053a750a2a25154a191a4a173a031 1 5 (91256071873520) box12132_11_gram41 box12132_11_gram42
private theorem box12132_11_gram40_checked : box12132_11_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram40_run box12132_11_gram40_left_eq box12132_11_gram40_right_eq box12132_11_gram41_checked box12132_11_gram42_checked

private theorem box12132_11_gram43_run : box12132_11_gram39_right.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram39_right :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram39_right

private def box12132_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram39_right 0 0 1 10 (53210751201798) false).map Grid.toRows)
private def box12132_11_gram43_left : Option (Grid 12) := box12132_11_gram43_leftRows.map Grid.ofRows
private theorem box12132_11_gram43_left_eq : splitChild? row12132Orientation.signs box12132_11_gram39_right 0 0 1 10 (53210751201798) false = box12132_11_gram43_left := by decide +kernel

private def box12132_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram39_right 0 0 1 10 (53210751201798) true).map Grid.toRows)
private def box12132_11_gram43_right : Option (Grid 12) := box12132_11_gram43_rightRows.map Grid.ofRows
private theorem box12132_11_gram43_right_eq : splitChild? row12132Orientation.signs box12132_11_gram39_right 0 0 1 10 (53210751201798) true = box12132_11_gram43_right := by decide +kernel

private def box12132_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram43_left.bind (run row12132Orientation.signs 11 0x71a991a797a575a175a353212130321021a591a4a251))).map Grid.toRows)
private def box12132_11_gram44_run0 : Option (Grid 12) := box12132_11_gram44_run0Rows.map Grid.ofRows
private theorem box12132_11_gram44_run0_eq : (box12132_11_gram43_left.bind (run row12132Orientation.signs 11 0x71a991a797a575a175a353212130321021a591a4a251)) = box12132_11_gram44_run0 := by decide +kernel

private theorem box12132_11_gram44_run : box12132_11_gram43_left.bind (run row12132Orientation.signs 11 0x71a991a797a575a175a353212130321021a591a4a251) = box12132_11_gram44_run0 :=
  box12132_11_gram44_run0_eq

def box12132_11_gram44 : Tree 12 := .close 11 0x71a991a797a575a175a353212130321021a591a4a251
private theorem box12132_11_gram44_checked : box12132_11_gram44.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram44_run (by decide +kernel)

private def box12132_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram43_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_11_gram45_run0 : Option (Grid 12) := box12132_11_gram45_run0Rows.map Grid.ofRows
private theorem box12132_11_gram45_run0_eq : (box12132_11_gram43_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_11_gram45_run0 := by decide +kernel

private theorem box12132_11_gram45_run : box12132_11_gram43_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_11_gram45_run0 :=
  box12132_11_gram45_run0_eq

def box12132_11_gram45 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_11_gram45_checked : box12132_11_gram45.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram45_run (by decide +kernel)

def box12132_11_gram43 : Tree 12 := .split 0 0x0 1 10 (53210751201798) box12132_11_gram44 box12132_11_gram45
private theorem box12132_11_gram43_checked : box12132_11_gram43.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram43_run box12132_11_gram43_left_eq box12132_11_gram43_right_eq box12132_11_gram44_checked box12132_11_gram45_checked

def box12132_11_gram39 : Tree 12 := .split 0 0x0 3 10 (-162539828117555) box12132_11_gram40 box12132_11_gram43
private theorem box12132_11_gram39_checked : box12132_11_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram39_run box12132_11_gram39_left_eq box12132_11_gram39_right_eq box12132_11_gram40_checked box12132_11_gram43_checked

def box12132_11_gram33 : Tree 12 := .split 0 0x0 1 5 (67863063443883) box12132_11_gram34 box12132_11_gram39
private theorem box12132_11_gram33_checked : box12132_11_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram33_run box12132_11_gram33_left_eq box12132_11_gram33_right_eq box12132_11_gram34_checked box12132_11_gram39_checked

private def box12132_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram32_right.bind (run row12132Orientation.signs 9 0xa1b991a4ba94a194b1a3b49393a1a37191a4))).map Grid.toRows)
private def box12132_11_gram46_run0 : Option (Grid 12) := box12132_11_gram46_run0Rows.map Grid.ofRows
private theorem box12132_11_gram46_run0_eq : (box12132_11_gram32_right.bind (run row12132Orientation.signs 9 0xa1b991a4ba94a194b1a3b49393a1a37191a4)) = box12132_11_gram46_run0 := by decide +kernel

private theorem box12132_11_gram46_run : box12132_11_gram32_right.bind (run row12132Orientation.signs 9 0xa1b991a4ba94a194b1a3b49393a1a37191a4) = box12132_11_gram46_run0 :=
  box12132_11_gram46_run0_eq

def box12132_11_gram46 : Tree 12 := .close 9 0xa1b991a4ba94a194b1a3b49393a1a37191a4
private theorem box12132_11_gram46_checked : box12132_11_gram46.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram46_run (by decide +kernel)

def box12132_11_gram32 : Tree 12 := .split 0 0x0 1 10 (80925531998499) box12132_11_gram33 box12132_11_gram46
private theorem box12132_11_gram32_checked : box12132_11_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram32_run box12132_11_gram32_left_eq box12132_11_gram32_right_eq box12132_11_gram33_checked box12132_11_gram46_checked

private theorem box12132_11_gram47_run : box12132_11_gram31_right.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram31_right :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram31_right

private def box12132_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram31_right 0 0 1 10 (89969325270949) false).map Grid.toRows)
private def box12132_11_gram47_left : Option (Grid 12) := box12132_11_gram47_leftRows.map Grid.ofRows
private theorem box12132_11_gram47_left_eq : splitChild? row12132Orientation.signs box12132_11_gram31_right 0 0 1 10 (89969325270949) false = box12132_11_gram47_left := by decide +kernel

private def box12132_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram31_right 0 0 1 10 (89969325270949) true).map Grid.toRows)
private def box12132_11_gram47_right : Option (Grid 12) := box12132_11_gram47_rightRows.map Grid.ofRows
private theorem box12132_11_gram47_right_eq : splitChild? row12132Orientation.signs box12132_11_gram31_right 0 0 1 10 (89969325270949) true = box12132_11_gram47_right := by decide +kernel

private theorem box12132_11_gram48_run : box12132_11_gram47_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram47_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram47_left

private def box12132_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram47_left 0 0 1 5 (67863063443883) false).map Grid.toRows)
private def box12132_11_gram48_left : Option (Grid 12) := box12132_11_gram48_leftRows.map Grid.ofRows
private theorem box12132_11_gram48_left_eq : splitChild? row12132Orientation.signs box12132_11_gram47_left 0 0 1 5 (67863063443883) false = box12132_11_gram48_left := by decide +kernel

private def box12132_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram47_left 0 0 1 5 (67863063443883) true).map Grid.toRows)
private def box12132_11_gram48_right : Option (Grid 12) := box12132_11_gram48_rightRows.map Grid.ofRows
private theorem box12132_11_gram48_right_eq : splitChild? row12132Orientation.signs box12132_11_gram47_left 0 0 1 5 (67863063443883) true = box12132_11_gram48_right := by decide +kernel

private theorem box12132_11_gram49_run : box12132_11_gram48_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram48_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram48_left

private def box12132_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram48_left 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box12132_11_gram49_left : Option (Grid 12) := box12132_11_gram49_leftRows.map Grid.ofRows
private theorem box12132_11_gram49_left_eq : splitChild? row12132Orientation.signs box12132_11_gram48_left 0 0 3 10 (-71177256309251) false = box12132_11_gram49_left := by decide +kernel

private def box12132_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram48_left 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box12132_11_gram49_right : Option (Grid 12) := box12132_11_gram49_rightRows.map Grid.ofRows
private theorem box12132_11_gram49_right_eq : splitChild? row12132Orientation.signs box12132_11_gram48_left 0 0 3 10 (-71177256309251) true = box12132_11_gram49_right := by decide +kernel

private theorem box12132_11_gram50_run : box12132_11_gram49_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram49_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram49_left

private def box12132_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram49_left 0 0 1 10 (57732647838023) false).map Grid.toRows)
private def box12132_11_gram50_left : Option (Grid 12) := box12132_11_gram50_leftRows.map Grid.ofRows
private theorem box12132_11_gram50_left_eq : splitChild? row12132Orientation.signs box12132_11_gram49_left 0 0 1 10 (57732647838023) false = box12132_11_gram50_left := by decide +kernel

private def box12132_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram49_left 0 0 1 10 (57732647838023) true).map Grid.toRows)
private def box12132_11_gram50_right : Option (Grid 12) := box12132_11_gram50_rightRows.map Grid.ofRows
private theorem box12132_11_gram50_right_eq : splitChild? row12132Orientation.signs box12132_11_gram49_left 0 0 1 10 (57732647838023) true = box12132_11_gram50_right := by decide +kernel

private def box12132_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram50_left.bind (run row12132Orientation.signs 6 0xa37171a991a797a591a475a1))).map Grid.toRows)
private def box12132_11_gram51_run0 : Option (Grid 12) := box12132_11_gram51_run0Rows.map Grid.ofRows
private theorem box12132_11_gram51_run0_eq : (box12132_11_gram50_left.bind (run row12132Orientation.signs 6 0xa37171a991a797a591a475a1)) = box12132_11_gram51_run0 := by decide +kernel

private theorem box12132_11_gram51_run : box12132_11_gram50_left.bind (run row12132Orientation.signs 6 0xa37171a991a797a591a475a1) = box12132_11_gram51_run0 :=
  box12132_11_gram51_run0_eq

def box12132_11_gram51 : Tree 12 := .close 6 0xa37171a991a797a591a475a1
private theorem box12132_11_gram51_checked : box12132_11_gram51.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram51_run (by decide +kernel)

private def box12132_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram50_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_11_gram52_run0 : Option (Grid 12) := box12132_11_gram52_run0Rows.map Grid.ofRows
private theorem box12132_11_gram52_run0_eq : (box12132_11_gram50_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_11_gram52_run0 := by decide +kernel

private theorem box12132_11_gram52_run : box12132_11_gram50_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_11_gram52_run0 :=
  box12132_11_gram52_run0_eq

def box12132_11_gram52 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_11_gram52_checked : box12132_11_gram52.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram52_run (by decide +kernel)

def box12132_11_gram50 : Tree 12 := .split 0 0x0 1 10 (57732647838023) box12132_11_gram51 box12132_11_gram52
private theorem box12132_11_gram50_checked : box12132_11_gram50.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram50_run box12132_11_gram50_left_eq box12132_11_gram50_right_eq box12132_11_gram51_checked box12132_11_gram52_checked

private theorem box12132_11_gram53_run : box12132_11_gram49_right.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram49_right :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram49_right

private def box12132_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram49_right 0 0 1 10 (57732647838023) false).map Grid.toRows)
private def box12132_11_gram53_left : Option (Grid 12) := box12132_11_gram53_leftRows.map Grid.ofRows
private theorem box12132_11_gram53_left_eq : splitChild? row12132Orientation.signs box12132_11_gram49_right 0 0 1 10 (57732647838023) false = box12132_11_gram53_left := by decide +kernel

private def box12132_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram49_right 0 0 1 10 (57732647838023) true).map Grid.toRows)
private def box12132_11_gram53_right : Option (Grid 12) := box12132_11_gram53_rightRows.map Grid.ofRows
private theorem box12132_11_gram53_right_eq : splitChild? row12132Orientation.signs box12132_11_gram49_right 0 0 1 10 (57732647838023) true = box12132_11_gram53_right := by decide +kernel

private def box12132_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram53_left.bind (run row12132Orientation.signs 4 0xa37575a375a153a1))).map Grid.toRows)
private def box12132_11_gram54_run0 : Option (Grid 12) := box12132_11_gram54_run0Rows.map Grid.ofRows
private theorem box12132_11_gram54_run0_eq : (box12132_11_gram53_left.bind (run row12132Orientation.signs 4 0xa37575a375a153a1)) = box12132_11_gram54_run0 := by decide +kernel

private theorem box12132_11_gram54_run : box12132_11_gram53_left.bind (run row12132Orientation.signs 4 0xa37575a375a153a1) = box12132_11_gram54_run0 :=
  box12132_11_gram54_run0_eq

def box12132_11_gram54 : Tree 12 := .close 4 0xa37575a375a153a1
private theorem box12132_11_gram54_checked : box12132_11_gram54.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram54_run (by decide +kernel)

private def box12132_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram53_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_11_gram55_run0 : Option (Grid 12) := box12132_11_gram55_run0Rows.map Grid.ofRows
private theorem box12132_11_gram55_run0_eq : (box12132_11_gram53_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_11_gram55_run0 := by decide +kernel

private theorem box12132_11_gram55_run : box12132_11_gram53_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_11_gram55_run0 :=
  box12132_11_gram55_run0_eq

def box12132_11_gram55 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_11_gram55_checked : box12132_11_gram55.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram55_run (by decide +kernel)

def box12132_11_gram53 : Tree 12 := .split 0 0x0 1 10 (57732647838023) box12132_11_gram54 box12132_11_gram55
private theorem box12132_11_gram53_checked : box12132_11_gram53.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram53_run box12132_11_gram53_left_eq box12132_11_gram53_right_eq box12132_11_gram54_checked box12132_11_gram55_checked

def box12132_11_gram49 : Tree 12 := .split 0 0x0 3 10 (-71177256309251) box12132_11_gram50 box12132_11_gram53
private theorem box12132_11_gram49_checked : box12132_11_gram49.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram49_run box12132_11_gram49_left_eq box12132_11_gram49_right_eq box12132_11_gram50_checked box12132_11_gram53_checked

private theorem box12132_11_gram56_run : box12132_11_gram48_right.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram48_right :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram48_right

private def box12132_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram48_right 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box12132_11_gram56_left : Option (Grid 12) := box12132_11_gram56_leftRows.map Grid.ofRows
private theorem box12132_11_gram56_left_eq : splitChild? row12132Orientation.signs box12132_11_gram48_right 0 0 3 10 (-71177256309251) false = box12132_11_gram56_left := by decide +kernel

private def box12132_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram48_right 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box12132_11_gram56_right : Option (Grid 12) := box12132_11_gram56_rightRows.map Grid.ofRows
private theorem box12132_11_gram56_right_eq : splitChild? row12132Orientation.signs box12132_11_gram48_right 0 0 3 10 (-71177256309251) true = box12132_11_gram56_right := by decide +kernel

private theorem box12132_11_gram57_run : box12132_11_gram56_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram56_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram56_left

private def box12132_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram56_left 0 0 1 10 (57732647838023) false).map Grid.toRows)
private def box12132_11_gram57_left : Option (Grid 12) := box12132_11_gram57_leftRows.map Grid.ofRows
private theorem box12132_11_gram57_left_eq : splitChild? row12132Orientation.signs box12132_11_gram56_left 0 0 1 10 (57732647838023) false = box12132_11_gram57_left := by decide +kernel

private def box12132_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram56_left 0 0 1 10 (57732647838023) true).map Grid.toRows)
private def box12132_11_gram57_right : Option (Grid 12) := box12132_11_gram57_rightRows.map Grid.ofRows
private theorem box12132_11_gram57_right_eq : splitChild? row12132Orientation.signs box12132_11_gram56_left 0 0 1 10 (57732647838023) true = box12132_11_gram57_right := by decide +kernel

private def box12132_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram57_left.bind (run row12132Orientation.signs 9 0x321021a532a1a251a2312130321021a5a251))).map Grid.toRows)
private def box12132_11_gram58_run0 : Option (Grid 12) := box12132_11_gram58_run0Rows.map Grid.ofRows
private theorem box12132_11_gram58_run0_eq : (box12132_11_gram57_left.bind (run row12132Orientation.signs 9 0x321021a532a1a251a2312130321021a5a251)) = box12132_11_gram58_run0 := by decide +kernel

private theorem box12132_11_gram58_run : box12132_11_gram57_left.bind (run row12132Orientation.signs 9 0x321021a532a1a251a2312130321021a5a251) = box12132_11_gram58_run0 :=
  box12132_11_gram58_run0_eq

def box12132_11_gram58 : Tree 12 := .close 9 0x321021a532a1a251a2312130321021a5a251
private theorem box12132_11_gram58_checked : box12132_11_gram58.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram58_run (by decide +kernel)

private def box12132_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram57_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_11_gram59_run0 : Option (Grid 12) := box12132_11_gram59_run0Rows.map Grid.ofRows
private theorem box12132_11_gram59_run0_eq : (box12132_11_gram57_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_11_gram59_run0 := by decide +kernel

private theorem box12132_11_gram59_run : box12132_11_gram57_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_11_gram59_run0 :=
  box12132_11_gram59_run0_eq

def box12132_11_gram59 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_11_gram59_checked : box12132_11_gram59.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram59_run (by decide +kernel)

def box12132_11_gram57 : Tree 12 := .split 0 0x0 1 10 (57732647838023) box12132_11_gram58 box12132_11_gram59
private theorem box12132_11_gram57_checked : box12132_11_gram57.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram57_run box12132_11_gram57_left_eq box12132_11_gram57_right_eq box12132_11_gram58_checked box12132_11_gram59_checked

private theorem box12132_11_gram60_run : box12132_11_gram56_right.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram56_right :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram56_right

private def box12132_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram56_right 0 0 1 10 (57732647838023) false).map Grid.toRows)
private def box12132_11_gram60_left : Option (Grid 12) := box12132_11_gram60_leftRows.map Grid.ofRows
private theorem box12132_11_gram60_left_eq : splitChild? row12132Orientation.signs box12132_11_gram56_right 0 0 1 10 (57732647838023) false = box12132_11_gram60_left := by decide +kernel

private def box12132_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram56_right 0 0 1 10 (57732647838023) true).map Grid.toRows)
private def box12132_11_gram60_right : Option (Grid 12) := box12132_11_gram60_rightRows.map Grid.ofRows
private theorem box12132_11_gram60_right_eq : splitChild? row12132Orientation.signs box12132_11_gram56_right 0 0 1 10 (57732647838023) true = box12132_11_gram60_right := by decide +kernel

private def box12132_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram60_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251))).map Grid.toRows)
private def box12132_11_gram61_run0 : Option (Grid 12) := box12132_11_gram61_run0Rows.map Grid.ofRows
private theorem box12132_11_gram61_run0_eq : (box12132_11_gram60_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251)) = box12132_11_gram61_run0 := by decide +kernel

private theorem box12132_11_gram61_run : box12132_11_gram60_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251) = box12132_11_gram61_run0 :=
  box12132_11_gram61_run0_eq

def box12132_11_gram61 : Tree 12 := .close 5 0x321021a521a332a1a251
private theorem box12132_11_gram61_checked : box12132_11_gram61.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram61_run (by decide +kernel)

private def box12132_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram60_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_11_gram62_run0 : Option (Grid 12) := box12132_11_gram62_run0Rows.map Grid.ofRows
private theorem box12132_11_gram62_run0_eq : (box12132_11_gram60_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_11_gram62_run0 := by decide +kernel

private theorem box12132_11_gram62_run : box12132_11_gram60_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_11_gram62_run0 :=
  box12132_11_gram62_run0_eq

def box12132_11_gram62 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_11_gram62_checked : box12132_11_gram62.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram62_run (by decide +kernel)

def box12132_11_gram60 : Tree 12 := .split 0 0x0 1 10 (57732647838023) box12132_11_gram61 box12132_11_gram62
private theorem box12132_11_gram60_checked : box12132_11_gram60.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram60_run box12132_11_gram60_left_eq box12132_11_gram60_right_eq box12132_11_gram61_checked box12132_11_gram62_checked

def box12132_11_gram56 : Tree 12 := .split 0 0x0 3 10 (-71177256309251) box12132_11_gram57 box12132_11_gram60
private theorem box12132_11_gram56_checked : box12132_11_gram56.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram56_run box12132_11_gram56_left_eq box12132_11_gram56_right_eq box12132_11_gram57_checked box12132_11_gram60_checked

def box12132_11_gram48 : Tree 12 := .split 0 0x0 1 5 (67863063443883) box12132_11_gram49 box12132_11_gram56
private theorem box12132_11_gram48_checked : box12132_11_gram48.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram48_run box12132_11_gram48_left_eq box12132_11_gram48_right_eq box12132_11_gram49_checked box12132_11_gram56_checked

private def box12132_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram47_right.bind (run row12132Orientation.signs 7 0x7052759197a1a19491a4a19491a4))).map Grid.toRows)
private def box12132_11_gram63_run0 : Option (Grid 12) := box12132_11_gram63_run0Rows.map Grid.ofRows
private theorem box12132_11_gram63_run0_eq : (box12132_11_gram47_right.bind (run row12132Orientation.signs 7 0x7052759197a1a19491a4a19491a4)) = box12132_11_gram63_run0 := by decide +kernel

private theorem box12132_11_gram63_run : box12132_11_gram47_right.bind (run row12132Orientation.signs 7 0x7052759197a1a19491a4a19491a4) = box12132_11_gram63_run0 :=
  box12132_11_gram63_run0_eq

def box12132_11_gram63 : Tree 12 := .close 7 0x7052759197a1a19491a4a19491a4
private theorem box12132_11_gram63_checked : box12132_11_gram63.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram63_run (by decide +kernel)

def box12132_11_gram47 : Tree 12 := .split 0 0x0 1 10 (89969325270949) box12132_11_gram48 box12132_11_gram63
private theorem box12132_11_gram47_checked : box12132_11_gram47.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram47_run box12132_11_gram47_left_eq box12132_11_gram47_right_eq box12132_11_gram48_checked box12132_11_gram63_checked

def box12132_11_gram31 : Tree 12 := .split 0 0x0 3 10 (-116858542213403) box12132_11_gram32 box12132_11_gram47
private theorem box12132_11_gram31_checked : box12132_11_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram31_run box12132_11_gram31_left_eq box12132_11_gram31_right_eq box12132_11_gram32_checked box12132_11_gram47_checked

private def box12132_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram30_right.bind (run row12132Orientation.signs 3 0x213032102153))).map Grid.toRows)
private def box12132_11_gram64_run0 : Option (Grid 12) := box12132_11_gram64_run0Rows.map Grid.ofRows
private theorem box12132_11_gram64_run0_eq : (box12132_11_gram30_right.bind (run row12132Orientation.signs 3 0x213032102153)) = box12132_11_gram64_run0 := by decide +kernel

private theorem box12132_11_gram64_run : box12132_11_gram30_right.bind (run row12132Orientation.signs 3 0x213032102153) = box12132_11_gram64_run0 :=
  box12132_11_gram64_run0_eq

private def box12132_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram64_run0 0 0 3 10 (-116858542213403) false).map Grid.toRows)
private def box12132_11_gram64_left : Option (Grid 12) := box12132_11_gram64_leftRows.map Grid.ofRows
private theorem box12132_11_gram64_left_eq : splitChild? row12132Orientation.signs box12132_11_gram64_run0 0 0 3 10 (-116858542213403) false = box12132_11_gram64_left := by decide +kernel

private def box12132_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram64_run0 0 0 3 10 (-116858542213403) true).map Grid.toRows)
private def box12132_11_gram64_right : Option (Grid 12) := box12132_11_gram64_rightRows.map Grid.ofRows
private theorem box12132_11_gram64_right_eq : splitChild? row12132Orientation.signs box12132_11_gram64_run0 0 0 3 10 (-116858542213403) true = box12132_11_gram64_right := by decide +kernel

private theorem box12132_11_gram65_run : box12132_11_gram64_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram64_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram64_left

private def box12132_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram64_left 0 0 1 10 (80925531998499) false).map Grid.toRows)
private def box12132_11_gram65_left : Option (Grid 12) := box12132_11_gram65_leftRows.map Grid.ofRows
private theorem box12132_11_gram65_left_eq : splitChild? row12132Orientation.signs box12132_11_gram64_left 0 0 1 10 (80925531998499) false = box12132_11_gram65_left := by decide +kernel

private def box12132_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram64_left 0 0 1 10 (80925531998499) true).map Grid.toRows)
private def box12132_11_gram65_right : Option (Grid 12) := box12132_11_gram65_rightRows.map Grid.ofRows
private theorem box12132_11_gram65_right_eq : splitChild? row12132Orientation.signs box12132_11_gram64_left 0 0 1 10 (80925531998499) true = box12132_11_gram65_right := by decide +kernel

private theorem box12132_11_gram66_run : box12132_11_gram65_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram65_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram65_left

private def box12132_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram65_left 0 0 1 5 (161435097162432) false).map Grid.toRows)
private def box12132_11_gram66_left : Option (Grid 12) := box12132_11_gram66_leftRows.map Grid.ofRows
private theorem box12132_11_gram66_left_eq : splitChild? row12132Orientation.signs box12132_11_gram65_left 0 0 1 5 (161435097162432) false = box12132_11_gram66_left := by decide +kernel

private def box12132_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram65_left 0 0 1 5 (161435097162432) true).map Grid.toRows)
private def box12132_11_gram66_right : Option (Grid 12) := box12132_11_gram66_rightRows.map Grid.ofRows
private theorem box12132_11_gram66_right_eq : splitChild? row12132Orientation.signs box12132_11_gram65_left 0 0 1 5 (161435097162432) true = box12132_11_gram66_right := by decide +kernel

private def box12132_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram66_left.bind (run row12132Orientation.signs 20 0x97a1972191a4a15292a1a25172312130321021a592a491a4a15242a1a25142512130321021a5a251))).map Grid.toRows)
private def box12132_11_gram67_run0 : Option (Grid 12) := box12132_11_gram67_run0Rows.map Grid.ofRows
private theorem box12132_11_gram67_run0_eq : (box12132_11_gram66_left.bind (run row12132Orientation.signs 20 0x97a1972191a4a15292a1a25172312130321021a592a491a4a15242a1a25142512130321021a5a251)) = box12132_11_gram67_run0 := by decide +kernel

private theorem box12132_11_gram67_run : box12132_11_gram66_left.bind (run row12132Orientation.signs 20 0x97a1972191a4a15292a1a25172312130321021a592a491a4a15242a1a25142512130321021a5a251) = box12132_11_gram67_run0 :=
  box12132_11_gram67_run0_eq

def box12132_11_gram67 : Tree 12 := .close 20 0x97a1972191a4a15292a1a25172312130321021a592a491a4a15242a1a25142512130321021a5a251
private theorem box12132_11_gram67_checked : box12132_11_gram67.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram67_run (by decide +kernel)

private def box12132_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram66_right.bind (run row12132Orientation.signs 4 0x531053a775315031))).map Grid.toRows)
private def box12132_11_gram68_run0 : Option (Grid 12) := box12132_11_gram68_run0Rows.map Grid.ofRows
private theorem box12132_11_gram68_run0_eq : (box12132_11_gram66_right.bind (run row12132Orientation.signs 4 0x531053a775315031)) = box12132_11_gram68_run0 := by decide +kernel

private theorem box12132_11_gram68_run : box12132_11_gram66_right.bind (run row12132Orientation.signs 4 0x531053a775315031) = box12132_11_gram68_run0 :=
  box12132_11_gram68_run0_eq

def box12132_11_gram68 : Tree 12 := .close 4 0x531053a775315031
private theorem box12132_11_gram68_checked : box12132_11_gram68.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram68_run (by decide +kernel)

def box12132_11_gram66 : Tree 12 := .split 0 0x0 1 5 (161435097162432) box12132_11_gram67 box12132_11_gram68
private theorem box12132_11_gram66_checked : box12132_11_gram66.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram66_run box12132_11_gram66_left_eq box12132_11_gram66_right_eq box12132_11_gram67_checked box12132_11_gram68_checked

private def box12132_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram65_right.bind (run row12132Orientation.signs 9 0xa1b991a4ba94a194b1a3b49393a1a37191a4))).map Grid.toRows)
private def box12132_11_gram69_run0 : Option (Grid 12) := box12132_11_gram69_run0Rows.map Grid.ofRows
private theorem box12132_11_gram69_run0_eq : (box12132_11_gram65_right.bind (run row12132Orientation.signs 9 0xa1b991a4ba94a194b1a3b49393a1a37191a4)) = box12132_11_gram69_run0 := by decide +kernel

private theorem box12132_11_gram69_run : box12132_11_gram65_right.bind (run row12132Orientation.signs 9 0xa1b991a4ba94a194b1a3b49393a1a37191a4) = box12132_11_gram69_run0 :=
  box12132_11_gram69_run0_eq

def box12132_11_gram69 : Tree 12 := .close 9 0xa1b991a4ba94a194b1a3b49393a1a37191a4
private theorem box12132_11_gram69_checked : box12132_11_gram69.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram69_run (by decide +kernel)

def box12132_11_gram65 : Tree 12 := .split 0 0x0 1 10 (80925531998499) box12132_11_gram66 box12132_11_gram69
private theorem box12132_11_gram65_checked : box12132_11_gram65.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram65_run box12132_11_gram65_left_eq box12132_11_gram65_right_eq box12132_11_gram66_checked box12132_11_gram69_checked

private theorem box12132_11_gram70_run : box12132_11_gram64_right.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram64_right :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram64_right

private def box12132_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram64_right 0 0 1 10 (89969325270949) false).map Grid.toRows)
private def box12132_11_gram70_left : Option (Grid 12) := box12132_11_gram70_leftRows.map Grid.ofRows
private theorem box12132_11_gram70_left_eq : splitChild? row12132Orientation.signs box12132_11_gram64_right 0 0 1 10 (89969325270949) false = box12132_11_gram70_left := by decide +kernel

private def box12132_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram64_right 0 0 1 10 (89969325270949) true).map Grid.toRows)
private def box12132_11_gram70_right : Option (Grid 12) := box12132_11_gram70_rightRows.map Grid.ofRows
private theorem box12132_11_gram70_right_eq : splitChild? row12132Orientation.signs box12132_11_gram64_right 0 0 1 10 (89969325270949) true = box12132_11_gram70_right := by decide +kernel

private theorem box12132_11_gram71_run : box12132_11_gram70_left.bind (run row12132Orientation.signs 0 0x0) = box12132_11_gram70_left :=
  run_from_zero row12132Orientation.signs 0 box12132_11_gram70_left

private def box12132_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram70_left 0 0 1 5 (161435097162432) false).map Grid.toRows)
private def box12132_11_gram71_left : Option (Grid 12) := box12132_11_gram71_leftRows.map Grid.ofRows
private theorem box12132_11_gram71_left_eq : splitChild? row12132Orientation.signs box12132_11_gram70_left 0 0 1 5 (161435097162432) false = box12132_11_gram71_left := by decide +kernel

private def box12132_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_11_gram70_left 0 0 1 5 (161435097162432) true).map Grid.toRows)
private def box12132_11_gram71_right : Option (Grid 12) := box12132_11_gram71_rightRows.map Grid.ofRows
private theorem box12132_11_gram71_right_eq : splitChild? row12132Orientation.signs box12132_11_gram70_left 0 0 1 5 (161435097162432) true = box12132_11_gram71_right := by decide +kernel

private def box12132_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram71_left.bind (run row12132Orientation.signs 32 0x927696a297a172a197519231723193a791a475a3a13293a19751a32153212130321091a475a3a253a152a32153212130321092a521a5a253a25153212130321021a5a251))).map Grid.toRows)
private def box12132_11_gram72_run0 : Option (Grid 12) := box12132_11_gram72_run0Rows.map Grid.ofRows
private theorem box12132_11_gram72_run0_eq : (box12132_11_gram71_left.bind (run row12132Orientation.signs 32 0x927696a297a172a197519231723193a791a475a3a13293a19751a32153212130321091a475a3a253a152a32153212130321092a521a5a253a25153212130321021a5a251)) = box12132_11_gram72_run0 := by decide +kernel

private def box12132_11_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram72_run0.bind (run row12132Orientation.signs 2 0x927696a2))).map Grid.toRows)
private def box12132_11_gram72_run32 : Option (Grid 12) := box12132_11_gram72_run32Rows.map Grid.ofRows
private theorem box12132_11_gram72_run32_eq : (box12132_11_gram72_run0.bind (run row12132Orientation.signs 2 0x927696a2)) = box12132_11_gram72_run32 := by decide +kernel

private theorem box12132_11_gram72_run : box12132_11_gram71_left.bind (run row12132Orientation.signs 34 0x927696a297a172a197519231723193a791a475a3a13293a19751a32153212130321091a475a3a253a152a32153212130321092a521a5a253a25153212130321021a5a251) = box12132_11_gram72_run32 :=
  run_from_eq row12132Orientation.signs 32 2 0x927696a297a172a197519231723193a791a475a3a13293a19751a32153212130321091a475a3a253a152a32153212130321092a521a5a253a25153212130321021a5a251 box12132_11_gram72_run0_eq (box12132_11_gram72_run32_eq)

def box12132_11_gram72 : Tree 12 := .close 34 0x927696a297a172a197519231723193a791a475a3a13293a19751a32153212130321091a475a3a253a152a32153212130321092a521a5a253a25153212130321021a5a251
private theorem box12132_11_gram72_checked : box12132_11_gram72.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box12132_11_gram72_run (by decide +kernel)

private def box12132_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram71_right.bind (run row12132Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12132_11_gram73_run0 : Option (Grid 12) := box12132_11_gram73_run0Rows.map Grid.ofRows
private theorem box12132_11_gram73_run0_eq : (box12132_11_gram71_right.bind (run row12132Orientation.signs 2 0x31202153)) = box12132_11_gram73_run0 := by decide +kernel

private theorem box12132_11_gram73_run : box12132_11_gram71_right.bind (run row12132Orientation.signs 2 0x31202153) = box12132_11_gram73_run0 :=
  box12132_11_gram73_run0_eq

def box12132_11_gram73 : Tree 12 := .close 2 0x31202153
private theorem box12132_11_gram73_checked : box12132_11_gram73.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram73_run (by decide +kernel)

def box12132_11_gram71 : Tree 12 := .split 0 0x0 1 5 (161435097162432) box12132_11_gram72 box12132_11_gram73
private theorem box12132_11_gram71_checked : box12132_11_gram71.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box12132_11_gram71_run box12132_11_gram71_left_eq box12132_11_gram71_right_eq box12132_11_gram72_checked box12132_11_gram73_checked

private def box12132_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_11_gram70_right.bind (run row12132Orientation.signs 30 0x753275917291923121309210321093a721a597a193a192a19081a251903153212130321081a521a591a4a19451322130321021a591a4a19493a191a4))).map Grid.toRows)
private def box12132_11_gram74_run0 : Option (Grid 12) := box12132_11_gram74_run0Rows.map Grid.ofRows
private theorem box12132_11_gram74_run0_eq : (box12132_11_gram70_right.bind (run row12132Orientation.signs 30 0x753275917291923121309210321093a721a597a193a192a19081a251903153212130321081a521a591a4a19451322130321021a591a4a19493a191a4)) = box12132_11_gram74_run0 := by decide +kernel

private theorem box12132_11_gram74_run : box12132_11_gram70_right.bind (run row12132Orientation.signs 30 0x753275917291923121309210321093a721a597a193a192a19081a251903153212130321081a521a591a4a19451322130321021a591a4a19493a191a4) = box12132_11_gram74_run0 :=
  box12132_11_gram74_run0_eq

def box12132_11_gram74 : Tree 12 := .close 30 0x753275917291923121309210321093a721a597a193a192a19081a251903153212130321081a521a591a4a19451322130321021a591a4a19493a191a4
private theorem box12132_11_gram74_checked : box12132_11_gram74.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box12132_11_gram74_run (by decide +kernel)

def box12132_11_gram70 : Tree 12 := .split 0 0x0 1 10 (89969325270949) box12132_11_gram71 box12132_11_gram74
private theorem box12132_11_gram70_checked : box12132_11_gram70.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram64_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram70_run box12132_11_gram70_left_eq box12132_11_gram70_right_eq box12132_11_gram71_checked box12132_11_gram74_checked

def box12132_11_gram64 : Tree 12 := .split 3 0x213032102153 3 10 (-116858542213403) box12132_11_gram65 box12132_11_gram70
private theorem box12132_11_gram64_checked : box12132_11_gram64.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram64_run box12132_11_gram64_left_eq box12132_11_gram64_right_eq box12132_11_gram65_checked box12132_11_gram70_checked

def box12132_11_gram30 : Tree 12 := .split 0 0x0 1 5 (114649080303158) box12132_11_gram31 box12132_11_gram64
private theorem box12132_11_gram30_checked : box12132_11_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_11_gram30_run box12132_11_gram30_left_eq box12132_11_gram30_right_eq box12132_11_gram31_checked box12132_11_gram64_checked

def box12132_11_gram0 : Tree 12 := .split 9 0x21303210a1942130321021303210213051a4 1 5 (21077046584609) box12132_11_gram1 box12132_11_gram30
private theorem box12132_11_gram0_checked : box12132_11_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_11_start = true :=
  Tree.checkToFrom_split_eq box12132_11_gram0_run box12132_11_gram0_left_eq box12132_11_gram0_right_eq box12132_11_gram1_checked box12132_11_gram30_checked

def box12132_11 : CoherenceTree 12 := .box box12132_11_gram0

theorem box12132_11_checked : box12132_11.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12132_11_gram0)
    box12132_11_start_eq box12132_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
