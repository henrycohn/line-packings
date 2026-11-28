module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27660_2_start : Option (Grid 12) := box27660_2_startRows.map Grid.ofRows
private theorem box27660_2_start_eq : (some (angleStart row27660Pattern row27660Cuts (204526754952379, 204896190859312))) = box27660_2_start := by decide +kernel

private def box27660_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_start.bind (run row27660Orientation.signs 4 0xb398853150212150))).map Grid.toRows)
private def box27660_2_gram0_run0 : Option (Grid 12) := box27660_2_gram0_run0Rows.map Grid.ofRows
private theorem box27660_2_gram0_run0_eq : (box27660_2_start.bind (run row27660Orientation.signs 4 0xb398853150212150)) = box27660_2_gram0_run0 := by decide +kernel

private theorem box27660_2_gram0_run : box27660_2_start.bind (run row27660Orientation.signs 4 0xb398853150212150) = box27660_2_gram0_run0 :=
  box27660_2_gram0_run0_eq

private def box27660_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram0_run0 0 0 1 7 (-110324860391599) false).map Grid.toRows)
private def box27660_2_gram0_left : Option (Grid 12) := box27660_2_gram0_leftRows.map Grid.ofRows
private theorem box27660_2_gram0_left_eq : splitChild? row27660Orientation.signs box27660_2_gram0_run0 0 0 1 7 (-110324860391599) false = box27660_2_gram0_left := by decide +kernel

private def box27660_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram0_run0 0 0 1 7 (-110324860391599) true).map Grid.toRows)
private def box27660_2_gram0_right : Option (Grid 12) := box27660_2_gram0_rightRows.map Grid.ofRows
private theorem box27660_2_gram0_right_eq : splitChild? row27660Orientation.signs box27660_2_gram0_run0 0 0 1 7 (-110324860391599) true = box27660_2_gram0_right := by decide +kernel

private def box27660_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram0_left.bind (run row27660Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27660_2_gram1_run0 : Option (Grid 12) := box27660_2_gram1_run0Rows.map Grid.ofRows
private theorem box27660_2_gram1_run0_eq : (box27660_2_gram0_left.bind (run row27660Orientation.signs 1 0x9174)) = box27660_2_gram1_run0 := by decide +kernel

private theorem box27660_2_gram1_run : box27660_2_gram0_left.bind (run row27660Orientation.signs 1 0x9174) = box27660_2_gram1_run0 :=
  box27660_2_gram1_run0_eq

private def box27660_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram1_run0 0 0 3 4 (125560671960009) false).map Grid.toRows)
private def box27660_2_gram1_left : Option (Grid 12) := box27660_2_gram1_leftRows.map Grid.ofRows
private theorem box27660_2_gram1_left_eq : splitChild? row27660Orientation.signs box27660_2_gram1_run0 0 0 3 4 (125560671960009) false = box27660_2_gram1_left := by decide +kernel

private def box27660_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram1_run0 0 0 3 4 (125560671960009) true).map Grid.toRows)
private def box27660_2_gram1_right : Option (Grid 12) := box27660_2_gram1_rightRows.map Grid.ofRows
private theorem box27660_2_gram1_right_eq : splitChild? row27660Orientation.signs box27660_2_gram1_run0 0 0 3 4 (125560671960009) true = box27660_2_gram1_right := by decide +kernel

private def box27660_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram1_left.bind (run row27660Orientation.signs 16 0xb1757194b184b1938193b983b183b5439143438184905430b384819391438043))).map Grid.toRows)
private def box27660_2_gram2_run0 : Option (Grid 12) := box27660_2_gram2_run0Rows.map Grid.ofRows
private theorem box27660_2_gram2_run0_eq : (box27660_2_gram1_left.bind (run row27660Orientation.signs 16 0xb1757194b184b1938193b983b183b5439143438184905430b384819391438043)) = box27660_2_gram2_run0 := by decide +kernel

private theorem box27660_2_gram2_run : box27660_2_gram1_left.bind (run row27660Orientation.signs 16 0xb1757194b184b1938193b983b183b5439143438184905430b384819391438043) = box27660_2_gram2_run0 :=
  box27660_2_gram2_run0_eq

def box27660_2_gram2 : Tree 12 := .close 16 0xb1757194b184b1938193b983b183b5439143438184905430b384819391438043
private theorem box27660_2_gram2_checked : box27660_2_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27660_2_gram2_run (by decide +kernel)

private theorem box27660_2_gram3_run : box27660_2_gram1_right.bind (run row27660Orientation.signs 0 0x0) = box27660_2_gram1_right :=
  run_from_zero row27660Orientation.signs 0 box27660_2_gram1_right

private def box27660_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram1_right 0 0 1 7 (-157610525625456) false).map Grid.toRows)
private def box27660_2_gram3_left : Option (Grid 12) := box27660_2_gram3_leftRows.map Grid.ofRows
private theorem box27660_2_gram3_left_eq : splitChild? row27660Orientation.signs box27660_2_gram1_right 0 0 1 7 (-157610525625456) false = box27660_2_gram3_left := by decide +kernel

private def box27660_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram1_right 0 0 1 7 (-157610525625456) true).map Grid.toRows)
private def box27660_2_gram3_right : Option (Grid 12) := box27660_2_gram3_rightRows.map Grid.ofRows
private theorem box27660_2_gram3_right_eq : splitChild? row27660Orientation.signs box27660_2_gram1_right 0 0 1 7 (-157610525625456) true = box27660_2_gram3_right := by decide +kernel

private def box27660_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram3_left.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_2_gram4_run0 : Option (Grid 12) := box27660_2_gram4_run0Rows.map Grid.ofRows
private theorem box27660_2_gram4_run0_eq : (box27660_2_gram3_left.bind (run row27660Orientation.signs 1 0x5471)) = box27660_2_gram4_run0 := by decide +kernel

private theorem box27660_2_gram4_run : box27660_2_gram3_left.bind (run row27660Orientation.signs 1 0x5471) = box27660_2_gram4_run0 :=
  box27660_2_gram4_run0_eq

private def box27660_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram4_run0 0 0 3 4 (165228431409660) false).map Grid.toRows)
private def box27660_2_gram4_left : Option (Grid 12) := box27660_2_gram4_leftRows.map Grid.ofRows
private theorem box27660_2_gram4_left_eq : splitChild? row27660Orientation.signs box27660_2_gram4_run0 0 0 3 4 (165228431409660) false = box27660_2_gram4_left := by decide +kernel

private def box27660_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram4_run0 0 0 3 4 (165228431409660) true).map Grid.toRows)
private def box27660_2_gram4_right : Option (Grid 12) := box27660_2_gram4_rightRows.map Grid.ofRows
private theorem box27660_2_gram4_right_eq : splitChild? row27660Orientation.signs box27660_2_gram4_run0 0 0 3 4 (165228431409660) true = box27660_2_gram4_right := by decide +kernel

private def box27660_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram4_left.bind (run row27660Orientation.signs 16 0x80b780b4b084b05454718740b54071405410b074b07380437341704150414031))).map Grid.toRows)
private def box27660_2_gram5_run0 : Option (Grid 12) := box27660_2_gram5_run0Rows.map Grid.ofRows
private theorem box27660_2_gram5_run0_eq : (box27660_2_gram4_left.bind (run row27660Orientation.signs 16 0x80b780b4b084b05454718740b54071405410b074b07380437341704150414031)) = box27660_2_gram5_run0 := by decide +kernel

private theorem box27660_2_gram5_run : box27660_2_gram4_left.bind (run row27660Orientation.signs 16 0x80b780b4b084b05454718740b54071405410b074b07380437341704150414031) = box27660_2_gram5_run0 :=
  box27660_2_gram5_run0_eq

def box27660_2_gram5 : Tree 12 := .close 16 0x80b780b4b084b05454718740b54071405410b074b07380437341704150414031
private theorem box27660_2_gram5_checked : box27660_2_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27660_2_gram5_run (by decide +kernel)

private def box27660_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram4_right.bind (run row27660Orientation.signs 2 0x70414031))).map Grid.toRows)
private def box27660_2_gram6_run0 : Option (Grid 12) := box27660_2_gram6_run0Rows.map Grid.ofRows
private theorem box27660_2_gram6_run0_eq : (box27660_2_gram4_right.bind (run row27660Orientation.signs 2 0x70414031)) = box27660_2_gram6_run0 := by decide +kernel

private theorem box27660_2_gram6_run : box27660_2_gram4_right.bind (run row27660Orientation.signs 2 0x70414031) = box27660_2_gram6_run0 :=
  box27660_2_gram6_run0_eq

private def box27660_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram6_run0 0 0 1 7 (-181253358242384) false).map Grid.toRows)
private def box27660_2_gram6_left : Option (Grid 12) := box27660_2_gram6_leftRows.map Grid.ofRows
private theorem box27660_2_gram6_left_eq : splitChild? row27660Orientation.signs box27660_2_gram6_run0 0 0 1 7 (-181253358242384) false = box27660_2_gram6_left := by decide +kernel

private def box27660_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram6_run0 0 0 1 7 (-181253358242384) true).map Grid.toRows)
private def box27660_2_gram6_right : Option (Grid 12) := box27660_2_gram6_rightRows.map Grid.ofRows
private theorem box27660_2_gram6_right_eq : splitChild? row27660Orientation.signs box27660_2_gram6_run0 0 0 1 7 (-181253358242384) true = box27660_2_gram6_right := by decide +kernel

private def box27660_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram6_left.bind (run row27660Orientation.signs 1 0x7410))).map Grid.toRows)
private def box27660_2_gram7_run0 : Option (Grid 12) := box27660_2_gram7_run0Rows.map Grid.ofRows
private theorem box27660_2_gram7_run0_eq : (box27660_2_gram6_left.bind (run row27660Orientation.signs 1 0x7410)) = box27660_2_gram7_run0 := by decide +kernel

private theorem box27660_2_gram7_run : box27660_2_gram6_left.bind (run row27660Orientation.signs 1 0x7410) = box27660_2_gram7_run0 :=
  box27660_2_gram7_run0_eq

def box27660_2_gram7 : Tree 12 := .close 1 0x7410
private theorem box27660_2_gram7_checked : box27660_2_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27660_2_gram7_run (by decide +kernel)

private def box27660_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram6_right.bind (run row27660Orientation.signs 18 0xb084b054805480935473b073907350735481974073b885b7b574b3548793547187417341))).map Grid.toRows)
private def box27660_2_gram8_run0 : Option (Grid 12) := box27660_2_gram8_run0Rows.map Grid.ofRows
private theorem box27660_2_gram8_run0_eq : (box27660_2_gram6_right.bind (run row27660Orientation.signs 18 0xb084b054805480935473b073907350735481974073b885b7b574b3548793547187417341)) = box27660_2_gram8_run0 := by decide +kernel

private theorem box27660_2_gram8_run : box27660_2_gram6_right.bind (run row27660Orientation.signs 18 0xb084b054805480935473b073907350735481974073b885b7b574b3548793547187417341) = box27660_2_gram8_run0 :=
  box27660_2_gram8_run0_eq

def box27660_2_gram8 : Tree 12 := .close 18 0xb084b054805480935473b073907350735481974073b885b7b574b3548793547187417341
private theorem box27660_2_gram8_checked : box27660_2_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27660_2_gram8_run (by decide +kernel)

def box27660_2_gram6 : Tree 12 := .split 2 0x70414031 1 7 (-181253358242384) box27660_2_gram7 box27660_2_gram8
private theorem box27660_2_gram6_checked : box27660_2_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27660_2_gram6_run box27660_2_gram6_left_eq box27660_2_gram6_right_eq box27660_2_gram7_checked box27660_2_gram8_checked

def box27660_2_gram4 : Tree 12 := .split 1 0x5471 3 4 (165228431409660) box27660_2_gram5 box27660_2_gram6
private theorem box27660_2_gram4_checked : box27660_2_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box27660_2_gram4_run box27660_2_gram4_left_eq box27660_2_gram4_right_eq box27660_2_gram5_checked box27660_2_gram6_checked

private def box27660_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram3_right.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_2_gram9_run0 : Option (Grid 12) := box27660_2_gram9_run0Rows.map Grid.ofRows
private theorem box27660_2_gram9_run0_eq : (box27660_2_gram3_right.bind (run row27660Orientation.signs 1 0x5471)) = box27660_2_gram9_run0 := by decide +kernel

private theorem box27660_2_gram9_run : box27660_2_gram3_right.bind (run row27660Orientation.signs 1 0x5471) = box27660_2_gram9_run0 :=
  box27660_2_gram9_run0_eq

private def box27660_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram9_run0 0 0 3 4 (165228431409660) false).map Grid.toRows)
private def box27660_2_gram9_left : Option (Grid 12) := box27660_2_gram9_leftRows.map Grid.ofRows
private theorem box27660_2_gram9_left_eq : splitChild? row27660Orientation.signs box27660_2_gram9_run0 0 0 3 4 (165228431409660) false = box27660_2_gram9_left := by decide +kernel

private def box27660_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram9_run0 0 0 3 4 (165228431409660) true).map Grid.toRows)
private def box27660_2_gram9_right : Option (Grid 12) := box27660_2_gram9_rightRows.map Grid.ofRows
private theorem box27660_2_gram9_right_eq : splitChild? row27660Orientation.signs box27660_2_gram9_run0 0 0 3 4 (165228431409660) true = box27660_2_gram9_right := by decide +kernel

private def box27660_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram9_left.bind (run row27660Orientation.signs 14 0x503153b7b384b543b398b940b0748493b07373415341704150414031))).map Grid.toRows)
private def box27660_2_gram10_run0 : Option (Grid 12) := box27660_2_gram10_run0Rows.map Grid.ofRows
private theorem box27660_2_gram10_run0_eq : (box27660_2_gram9_left.bind (run row27660Orientation.signs 14 0x503153b7b384b543b398b940b0748493b07373415341704150414031)) = box27660_2_gram10_run0 := by decide +kernel

private theorem box27660_2_gram10_run : box27660_2_gram9_left.bind (run row27660Orientation.signs 14 0x503153b7b384b543b398b940b0748493b07373415341704150414031) = box27660_2_gram10_run0 :=
  box27660_2_gram10_run0_eq

def box27660_2_gram10 : Tree 12 := .close 14 0x503153b7b384b543b398b940b0748493b07373415341704150414031
private theorem box27660_2_gram10_checked : box27660_2_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box27660_2_gram10_run (by decide +kernel)

private def box27660_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram9_right.bind (run row27660Orientation.signs 3 0x321084934031))).map Grid.toRows)
private def box27660_2_gram11_run0 : Option (Grid 12) := box27660_2_gram11_run0Rows.map Grid.ofRows
private theorem box27660_2_gram11_run0_eq : (box27660_2_gram9_right.bind (run row27660Orientation.signs 3 0x321084934031)) = box27660_2_gram11_run0 := by decide +kernel

private theorem box27660_2_gram11_run : box27660_2_gram9_right.bind (run row27660Orientation.signs 3 0x321084934031) = box27660_2_gram11_run0 :=
  box27660_2_gram11_run0_eq

private def box27660_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram11_run0 0 0 1 7 (-133967693008528) false).map Grid.toRows)
private def box27660_2_gram11_left : Option (Grid 12) := box27660_2_gram11_leftRows.map Grid.ofRows
private theorem box27660_2_gram11_left_eq : splitChild? row27660Orientation.signs box27660_2_gram11_run0 0 0 1 7 (-133967693008528) false = box27660_2_gram11_left := by decide +kernel

private def box27660_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram11_run0 0 0 1 7 (-133967693008528) true).map Grid.toRows)
private def box27660_2_gram11_right : Option (Grid 12) := box27660_2_gram11_rightRows.map Grid.ofRows
private theorem box27660_2_gram11_right_eq : splitChild? row27660Orientation.signs box27660_2_gram11_run0 0 0 1 7 (-133967693008528) true = box27660_2_gram11_right := by decide +kernel

private def box27660_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram11_left.bind (run row27660Orientation.signs 11 0x73b8b3758793534173b8b574b3548793547187417341))).map Grid.toRows)
private def box27660_2_gram12_run0 : Option (Grid 12) := box27660_2_gram12_run0Rows.map Grid.ofRows
private theorem box27660_2_gram12_run0_eq : (box27660_2_gram11_left.bind (run row27660Orientation.signs 11 0x73b8b3758793534173b8b574b3548793547187417341)) = box27660_2_gram12_run0 := by decide +kernel

private theorem box27660_2_gram12_run : box27660_2_gram11_left.bind (run row27660Orientation.signs 11 0x73b8b3758793534173b8b574b3548793547187417341) = box27660_2_gram12_run0 :=
  box27660_2_gram12_run0_eq

def box27660_2_gram12 : Tree 12 := .close 11 0x73b8b3758793534173b8b574b3548793547187417341
private theorem box27660_2_gram12_checked : box27660_2_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box27660_2_gram12_run (by decide +kernel)

private def box27660_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram11_right.bind (run row27660Orientation.signs 19 0x73b8b375b53273b8b398b375b983b532b3983250b940b05453415041b0745471874173417041))).map Grid.toRows)
private def box27660_2_gram13_run0 : Option (Grid 12) := box27660_2_gram13_run0Rows.map Grid.ofRows
private theorem box27660_2_gram13_run0_eq : (box27660_2_gram11_right.bind (run row27660Orientation.signs 19 0x73b8b375b53273b8b398b375b983b532b3983250b940b05453415041b0745471874173417041)) = box27660_2_gram13_run0 := by decide +kernel

private theorem box27660_2_gram13_run : box27660_2_gram11_right.bind (run row27660Orientation.signs 19 0x73b8b375b53273b8b398b375b983b532b3983250b940b05453415041b0745471874173417041) = box27660_2_gram13_run0 :=
  box27660_2_gram13_run0_eq

def box27660_2_gram13 : Tree 12 := .close 19 0x73b8b375b53273b8b398b375b983b532b3983250b940b05453415041b0745471874173417041
private theorem box27660_2_gram13_checked : box27660_2_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box27660_2_gram13_run (by decide +kernel)

def box27660_2_gram11 : Tree 12 := .split 3 0x321084934031 1 7 (-133967693008528) box27660_2_gram12 box27660_2_gram13
private theorem box27660_2_gram11_checked : box27660_2_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box27660_2_gram11_run box27660_2_gram11_left_eq box27660_2_gram11_right_eq box27660_2_gram12_checked box27660_2_gram13_checked

def box27660_2_gram9 : Tree 12 := .split 1 0x5471 3 4 (165228431409660) box27660_2_gram10 box27660_2_gram11
private theorem box27660_2_gram9_checked : box27660_2_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box27660_2_gram9_run box27660_2_gram9_left_eq box27660_2_gram9_right_eq box27660_2_gram10_checked box27660_2_gram11_checked

def box27660_2_gram3 : Tree 12 := .split 0 0x0 1 7 (-157610525625456) box27660_2_gram4 box27660_2_gram9
private theorem box27660_2_gram3_checked : box27660_2_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_2_gram3_run box27660_2_gram3_left_eq box27660_2_gram3_right_eq box27660_2_gram4_checked box27660_2_gram9_checked

def box27660_2_gram1 : Tree 12 := .split 1 0x9174 3 4 (125560671960009) box27660_2_gram2 box27660_2_gram3
private theorem box27660_2_gram1_checked : box27660_2_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_2_gram1_run box27660_2_gram1_left_eq box27660_2_gram1_right_eq box27660_2_gram2_checked box27660_2_gram3_checked

private theorem box27660_2_gram14_run : box27660_2_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_2_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_2_gram0_right

private def box27660_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram0_right 0 0 3 4 (125560671960009) false).map Grid.toRows)
private def box27660_2_gram14_left : Option (Grid 12) := box27660_2_gram14_leftRows.map Grid.ofRows
private theorem box27660_2_gram14_left_eq : splitChild? row27660Orientation.signs box27660_2_gram0_right 0 0 3 4 (125560671960009) false = box27660_2_gram14_left := by decide +kernel

private def box27660_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram0_right 0 0 3 4 (125560671960009) true).map Grid.toRows)
private def box27660_2_gram14_right : Option (Grid 12) := box27660_2_gram14_rightRows.map Grid.ofRows
private theorem box27660_2_gram14_right_eq : splitChild? row27660Orientation.signs box27660_2_gram0_right 0 0 3 4 (125560671960009) true = box27660_2_gram14_right := by decide +kernel

private def box27660_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram14_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143))).map Grid.toRows)
private def box27660_2_gram15_run0 : Option (Grid 12) := box27660_2_gram15_run0Rows.map Grid.ofRows
private theorem box27660_2_gram15_run0_eq : (box27660_2_gram14_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143)) = box27660_2_gram15_run0 := by decide +kernel

private theorem box27660_2_gram15_run : box27660_2_gram14_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143) = box27660_2_gram15_run0 :=
  box27660_2_gram15_run0_eq

def box27660_2_gram15 : Tree 12 := .close 9 0xb17571b4b184b193b983b183b543b3849143
private theorem box27660_2_gram15_checked : box27660_2_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27660_2_gram15_run (by decide +kernel)

private theorem box27660_2_gram16_run : box27660_2_gram14_right.bind (run row27660Orientation.signs 0 0x0) = box27660_2_gram14_right :=
  run_from_zero row27660Orientation.signs 0 box27660_2_gram14_right

private def box27660_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram14_right 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27660_2_gram16_left : Option (Grid 12) := box27660_2_gram16_leftRows.map Grid.ofRows
private theorem box27660_2_gram16_left_eq : splitChild? row27660Orientation.signs box27660_2_gram14_right 0 0 1 7 (-63039195157743) false = box27660_2_gram16_left := by decide +kernel

private def box27660_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram14_right 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27660_2_gram16_right : Option (Grid 12) := box27660_2_gram16_rightRows.map Grid.ofRows
private theorem box27660_2_gram16_right_eq : splitChild? row27660Orientation.signs box27660_2_gram14_right 0 0 1 7 (-63039195157743) true = box27660_2_gram16_right := by decide +kernel

private theorem box27660_2_gram17_run : box27660_2_gram16_left.bind (run row27660Orientation.signs 0 0x0) = box27660_2_gram16_left :=
  run_from_zero row27660Orientation.signs 0 box27660_2_gram16_left

private def box27660_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram16_left 0 0 3 4 (165228431409660) false).map Grid.toRows)
private def box27660_2_gram17_left : Option (Grid 12) := box27660_2_gram17_leftRows.map Grid.ofRows
private theorem box27660_2_gram17_left_eq : splitChild? row27660Orientation.signs box27660_2_gram16_left 0 0 3 4 (165228431409660) false = box27660_2_gram17_left := by decide +kernel

private def box27660_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram16_left 0 0 3 4 (165228431409660) true).map Grid.toRows)
private def box27660_2_gram17_right : Option (Grid 12) := box27660_2_gram17_rightRows.map Grid.ofRows
private theorem box27660_2_gram17_right_eq : splitChild? row27660Orientation.signs box27660_2_gram16_left 0 0 3 4 (165228431409660) true = box27660_2_gram17_right := by decide +kernel

private def box27660_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram17_left.bind (run row27660Orientation.signs 7 0x321081939140b074849391434031))).map Grid.toRows)
private def box27660_2_gram18_run0 : Option (Grid 12) := box27660_2_gram18_run0Rows.map Grid.ofRows
private theorem box27660_2_gram18_run0_eq : (box27660_2_gram17_left.bind (run row27660Orientation.signs 7 0x321081939140b074849391434031)) = box27660_2_gram18_run0 := by decide +kernel

private theorem box27660_2_gram18_run : box27660_2_gram17_left.bind (run row27660Orientation.signs 7 0x321081939140b074849391434031) = box27660_2_gram18_run0 :=
  box27660_2_gram18_run0_eq

private def box27660_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram18_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27660_2_gram18_left : Option (Grid 12) := box27660_2_gram18_leftRows.map Grid.ofRows
private theorem box27660_2_gram18_left_eq : splitChild? row27660Orientation.signs box27660_2_gram18_run0 0 0 1 7 (-86682027774671) false = box27660_2_gram18_left := by decide +kernel

private def box27660_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram18_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27660_2_gram18_right : Option (Grid 12) := box27660_2_gram18_rightRows.map Grid.ofRows
private theorem box27660_2_gram18_right_eq : splitChild? row27660Orientation.signs box27660_2_gram18_run0 0 0 1 7 (-86682027774671) true = box27660_2_gram18_right := by decide +kernel

private def box27660_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram18_left.bind (run row27660Orientation.signs 11 0xb375b384b543b532b3985341b940b073547173417041))).map Grid.toRows)
private def box27660_2_gram19_run0 : Option (Grid 12) := box27660_2_gram19_run0Rows.map Grid.ofRows
private theorem box27660_2_gram19_run0_eq : (box27660_2_gram18_left.bind (run row27660Orientation.signs 11 0xb375b384b543b532b3985341b940b073547173417041)) = box27660_2_gram19_run0 := by decide +kernel

private theorem box27660_2_gram19_run : box27660_2_gram18_left.bind (run row27660Orientation.signs 11 0xb375b384b543b532b3985341b940b073547173417041) = box27660_2_gram19_run0 :=
  box27660_2_gram19_run0_eq

def box27660_2_gram19 : Tree 12 := .close 11 0xb375b384b543b532b3985341b940b073547173417041
private theorem box27660_2_gram19_checked : box27660_2_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box27660_2_gram19_run (by decide +kernel)

private def box27660_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram18_right.bind (run row27660Orientation.signs 12 0x80b780b4b094b983b381b0717031b184b174874173417041))).map Grid.toRows)
private def box27660_2_gram20_run0 : Option (Grid 12) := box27660_2_gram20_run0Rows.map Grid.ofRows
private theorem box27660_2_gram20_run0_eq : (box27660_2_gram18_right.bind (run row27660Orientation.signs 12 0x80b780b4b094b983b381b0717031b184b174874173417041)) = box27660_2_gram20_run0 := by decide +kernel

private theorem box27660_2_gram20_run : box27660_2_gram18_right.bind (run row27660Orientation.signs 12 0x80b780b4b094b983b381b0717031b184b174874173417041) = box27660_2_gram20_run0 :=
  box27660_2_gram20_run0_eq

def box27660_2_gram20 : Tree 12 := .close 12 0x80b780b4b094b983b381b0717031b184b174874173417041
private theorem box27660_2_gram20_checked : box27660_2_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box27660_2_gram20_run (by decide +kernel)

def box27660_2_gram18 : Tree 12 := .split 7 0x321081939140b074849391434031 1 7 (-86682027774671) box27660_2_gram19 box27660_2_gram20
private theorem box27660_2_gram18_checked : box27660_2_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box27660_2_gram18_run box27660_2_gram18_left_eq box27660_2_gram18_right_eq box27660_2_gram19_checked box27660_2_gram20_checked

private def box27660_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram17_right.bind (run row27660Orientation.signs 4 0x8493734180414031))).map Grid.toRows)
private def box27660_2_gram21_run0 : Option (Grid 12) := box27660_2_gram21_run0Rows.map Grid.ofRows
private theorem box27660_2_gram21_run0_eq : (box27660_2_gram17_right.bind (run row27660Orientation.signs 4 0x8493734180414031)) = box27660_2_gram21_run0 := by decide +kernel

private theorem box27660_2_gram21_run : box27660_2_gram17_right.bind (run row27660Orientation.signs 4 0x8493734180414031) = box27660_2_gram21_run0 :=
  box27660_2_gram21_run0_eq

private def box27660_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram21_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27660_2_gram21_left : Option (Grid 12) := box27660_2_gram21_leftRows.map Grid.ofRows
private theorem box27660_2_gram21_left_eq : splitChild? row27660Orientation.signs box27660_2_gram21_run0 0 0 1 7 (-86682027774671) false = box27660_2_gram21_left := by decide +kernel

private def box27660_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_2_gram21_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27660_2_gram21_right : Option (Grid 12) := box27660_2_gram21_rightRows.map Grid.ofRows
private theorem box27660_2_gram21_right_eq : splitChild? row27660Orientation.signs box27660_2_gram21_run0 0 0 1 7 (-86682027774671) true = box27660_2_gram21_right := by decide +kernel

private def box27660_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram21_left.bind (run row27660Orientation.signs 25 0x80b4b094b983b073b372703173b8b398b983b381b271b398b184b1753250b940b540b05453415041b0745471874173417041))).map Grid.toRows)
private def box27660_2_gram22_run0 : Option (Grid 12) := box27660_2_gram22_run0Rows.map Grid.ofRows
private theorem box27660_2_gram22_run0_eq : (box27660_2_gram21_left.bind (run row27660Orientation.signs 25 0x80b4b094b983b073b372703173b8b398b983b381b271b398b184b1753250b940b540b05453415041b0745471874173417041)) = box27660_2_gram22_run0 := by decide +kernel

private theorem box27660_2_gram22_run : box27660_2_gram21_left.bind (run row27660Orientation.signs 25 0x80b4b094b983b073b372703173b8b398b983b381b271b398b184b1753250b940b540b05453415041b0745471874173417041) = box27660_2_gram22_run0 :=
  box27660_2_gram22_run0_eq

def box27660_2_gram22 : Tree 12 := .close 25 0x80b4b094b983b073b372703173b8b398b983b381b271b398b184b1753250b940b540b05453415041b0745471874173417041
private theorem box27660_2_gram22_checked : box27660_2_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box27660_2_gram22_run (by decide +kernel)

private def box27660_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram21_right.bind (run row27660Orientation.signs 17 0xb431b130b398b394b094b983b381b940b130b398b983b381b071b184b17470417031))).map Grid.toRows)
private def box27660_2_gram23_run0 : Option (Grid 12) := box27660_2_gram23_run0Rows.map Grid.ofRows
private theorem box27660_2_gram23_run0_eq : (box27660_2_gram21_right.bind (run row27660Orientation.signs 17 0xb431b130b398b394b094b983b381b940b130b398b983b381b071b184b17470417031)) = box27660_2_gram23_run0 := by decide +kernel

private theorem box27660_2_gram23_run : box27660_2_gram21_right.bind (run row27660Orientation.signs 17 0xb431b130b398b394b094b983b381b940b130b398b983b381b071b184b17470417031) = box27660_2_gram23_run0 :=
  box27660_2_gram23_run0_eq

def box27660_2_gram23 : Tree 12 := .close 17 0xb431b130b398b394b094b983b381b940b130b398b983b381b071b184b17470417031
private theorem box27660_2_gram23_checked : box27660_2_gram23.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box27660_2_gram23_run (by decide +kernel)

def box27660_2_gram21 : Tree 12 := .split 4 0x8493734180414031 1 7 (-86682027774671) box27660_2_gram22 box27660_2_gram23
private theorem box27660_2_gram21_checked : box27660_2_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box27660_2_gram21_run box27660_2_gram21_left_eq box27660_2_gram21_right_eq box27660_2_gram22_checked box27660_2_gram23_checked

def box27660_2_gram17 : Tree 12 := .split 0 0x0 3 4 (165228431409660) box27660_2_gram18 box27660_2_gram21
private theorem box27660_2_gram17_checked : box27660_2_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box27660_2_gram17_run box27660_2_gram17_left_eq box27660_2_gram17_right_eq box27660_2_gram18_checked box27660_2_gram21_checked

private def box27660_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_2_gram16_right.bind (run row27660Orientation.signs 32 0xb5878754b593b983958387b1b341b940b130b39885b7b375b094b593b983b571b0718741854173419540b3987154b983b3815471b1849574b174715454717351))).map Grid.toRows)
private def box27660_2_gram24_run0 : Option (Grid 12) := box27660_2_gram24_run0Rows.map Grid.ofRows
private theorem box27660_2_gram24_run0_eq : (box27660_2_gram16_right.bind (run row27660Orientation.signs 32 0xb5878754b593b983958387b1b341b940b130b39885b7b375b094b593b983b571b0718741854173419540b3987154b983b3815471b1849574b174715454717351)) = box27660_2_gram24_run0 := by decide +kernel

private theorem box27660_2_gram24_run : box27660_2_gram16_right.bind (run row27660Orientation.signs 32 0xb5878754b593b983958387b1b341b940b130b39885b7b375b094b593b983b571b0718741854173419540b3987154b983b3815471b1849574b174715454717351) = box27660_2_gram24_run0 :=
  box27660_2_gram24_run0_eq

def box27660_2_gram24 : Tree 12 := .close 32 0xb5878754b593b983958387b1b341b940b130b39885b7b375b094b593b983b571b0718741854173419540b3987154b983b3815471b1849574b174715454717351
private theorem box27660_2_gram24_checked : box27660_2_gram24.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27660_2_gram24_run (by decide +kernel)

def box27660_2_gram16 : Tree 12 := .split 0 0x0 1 7 (-63039195157743) box27660_2_gram17 box27660_2_gram24
private theorem box27660_2_gram16_checked : box27660_2_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box27660_2_gram16_run box27660_2_gram16_left_eq box27660_2_gram16_right_eq box27660_2_gram17_checked box27660_2_gram24_checked

def box27660_2_gram14 : Tree 12 := .split 0 0x0 3 4 (125560671960009) box27660_2_gram15 box27660_2_gram16
private theorem box27660_2_gram14_checked : box27660_2_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_2_gram14_run box27660_2_gram14_left_eq box27660_2_gram14_right_eq box27660_2_gram15_checked box27660_2_gram16_checked

def box27660_2_gram0 : Tree 12 := .split 4 0xb398853150212150 1 7 (-110324860391599) box27660_2_gram1 box27660_2_gram14
private theorem box27660_2_gram0_checked : box27660_2_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_2_start = true :=
  Tree.checkToFrom_split_eq box27660_2_gram0_run box27660_2_gram0_left_eq box27660_2_gram0_right_eq box27660_2_gram1_checked box27660_2_gram14_checked

def box27660_2 : CoherenceTree 12 := .box box27660_2_gram0

theorem box27660_2_checked : box27660_2.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27660_2_gram0)
    box27660_2_start_eq box27660_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
