module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27660_1_start : Option (Grid 12) := box27660_1_startRows.map Grid.ofRows
private theorem box27660_1_start_eq : (some (angleStart row27660Pattern row27660Cuts (204157319045446, 204526754952379))) = box27660_1_start := by decide +kernel

private def box27660_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_start.bind (run row27660Orientation.signs 2 0x5021b398))).map Grid.toRows)
private def box27660_1_gram0_run0 : Option (Grid 12) := box27660_1_gram0_run0Rows.map Grid.ofRows
private theorem box27660_1_gram0_run0_eq : (box27660_1_start.bind (run row27660Orientation.signs 2 0x5021b398)) = box27660_1_gram0_run0 := by decide +kernel

private theorem box27660_1_gram0_run : box27660_1_start.bind (run row27660Orientation.signs 2 0x5021b398) = box27660_1_gram0_run0 :=
  box27660_1_gram0_run0_eq

private def box27660_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram0_run0 0 0 1 7 (-109603744591010) false).map Grid.toRows)
private def box27660_1_gram0_left : Option (Grid 12) := box27660_1_gram0_leftRows.map Grid.ofRows
private theorem box27660_1_gram0_left_eq : splitChild? row27660Orientation.signs box27660_1_gram0_run0 0 0 1 7 (-109603744591010) false = box27660_1_gram0_left := by decide +kernel

private def box27660_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram0_run0 0 0 1 7 (-109603744591010) true).map Grid.toRows)
private def box27660_1_gram0_right : Option (Grid 12) := box27660_1_gram0_rightRows.map Grid.ofRows
private theorem box27660_1_gram0_right_eq : splitChild? row27660Orientation.signs box27660_1_gram0_run0 0 0 1 7 (-109603744591010) true = box27660_1_gram0_right := by decide +kernel

private def box27660_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram0_left.bind (run row27660Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27660_1_gram1_run0 : Option (Grid 12) := box27660_1_gram1_run0Rows.map Grid.ofRows
private theorem box27660_1_gram1_run0_eq : (box27660_1_gram0_left.bind (run row27660Orientation.signs 1 0x9174)) = box27660_1_gram1_run0 := by decide +kernel

private theorem box27660_1_gram1_run : box27660_1_gram0_left.bind (run row27660Orientation.signs 1 0x9174) = box27660_1_gram1_run0 :=
  box27660_1_gram1_run0_eq

private def box27660_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram1_run0 0 0 3 4 (124929373640300) false).map Grid.toRows)
private def box27660_1_gram1_left : Option (Grid 12) := box27660_1_gram1_leftRows.map Grid.ofRows
private theorem box27660_1_gram1_left_eq : splitChild? row27660Orientation.signs box27660_1_gram1_run0 0 0 3 4 (124929373640300) false = box27660_1_gram1_left := by decide +kernel

private def box27660_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram1_run0 0 0 3 4 (124929373640300) true).map Grid.toRows)
private def box27660_1_gram1_right : Option (Grid 12) := box27660_1_gram1_rightRows.map Grid.ofRows
private theorem box27660_1_gram1_right_eq : splitChild? row27660Orientation.signs box27660_1_gram1_run0 0 0 3 4 (124929373640300) true = box27660_1_gram1_right := by decide +kernel

private def box27660_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram1_left.bind (run row27660Orientation.signs 13 0xb1757194b184b183b5439143438184905430b384819391438043))).map Grid.toRows)
private def box27660_1_gram2_run0 : Option (Grid 12) := box27660_1_gram2_run0Rows.map Grid.ofRows
private theorem box27660_1_gram2_run0_eq : (box27660_1_gram1_left.bind (run row27660Orientation.signs 13 0xb1757194b184b183b5439143438184905430b384819391438043)) = box27660_1_gram2_run0 := by decide +kernel

private theorem box27660_1_gram2_run : box27660_1_gram1_left.bind (run row27660Orientation.signs 13 0xb1757194b184b183b5439143438184905430b384819391438043) = box27660_1_gram2_run0 :=
  box27660_1_gram2_run0_eq

def box27660_1_gram2 : Tree 12 := .close 13 0xb1757194b184b183b5439143438184905430b384819391438043
private theorem box27660_1_gram2_checked : box27660_1_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27660_1_gram2_run (by decide +kernel)

private theorem box27660_1_gram3_run : box27660_1_gram1_right.bind (run row27660Orientation.signs 0 0x0) = box27660_1_gram1_right :=
  run_from_zero row27660Orientation.signs 0 box27660_1_gram1_right

private def box27660_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram1_right 0 0 1 7 (-157065249771695) false).map Grid.toRows)
private def box27660_1_gram3_left : Option (Grid 12) := box27660_1_gram3_leftRows.map Grid.ofRows
private theorem box27660_1_gram3_left_eq : splitChild? row27660Orientation.signs box27660_1_gram1_right 0 0 1 7 (-157065249771695) false = box27660_1_gram3_left := by decide +kernel

private def box27660_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram1_right 0 0 1 7 (-157065249771695) true).map Grid.toRows)
private def box27660_1_gram3_right : Option (Grid 12) := box27660_1_gram3_rightRows.map Grid.ofRows
private theorem box27660_1_gram3_right_eq : splitChild? row27660Orientation.signs box27660_1_gram1_right 0 0 1 7 (-157065249771695) true = box27660_1_gram3_right := by decide +kernel

private def box27660_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram3_left.bind (run row27660Orientation.signs 3 0x502121755471))).map Grid.toRows)
private def box27660_1_gram4_run0 : Option (Grid 12) := box27660_1_gram4_run0Rows.map Grid.ofRows
private theorem box27660_1_gram4_run0_eq : (box27660_1_gram3_left.bind (run row27660Orientation.signs 3 0x502121755471)) = box27660_1_gram4_run0 := by decide +kernel

private theorem box27660_1_gram4_run : box27660_1_gram3_left.bind (run row27660Orientation.signs 3 0x502121755471) = box27660_1_gram4_run0 :=
  box27660_1_gram4_run0_eq

private def box27660_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram4_run0 0 0 3 4 (164728064296339) false).map Grid.toRows)
private def box27660_1_gram4_left : Option (Grid 12) := box27660_1_gram4_leftRows.map Grid.ofRows
private theorem box27660_1_gram4_left_eq : splitChild? row27660Orientation.signs box27660_1_gram4_run0 0 0 3 4 (164728064296339) false = box27660_1_gram4_left := by decide +kernel

private def box27660_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram4_run0 0 0 3 4 (164728064296339) true).map Grid.toRows)
private def box27660_1_gram4_right : Option (Grid 12) := box27660_1_gram4_rightRows.map Grid.ofRows
private theorem box27660_1_gram4_right_eq : splitChild? row27660Orientation.signs box27660_1_gram4_run0 0 0 3 4 (164728064296339) true = box27660_1_gram4_right := by decide +kernel

private def box27660_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram4_left.bind (run row27660Orientation.signs 16 0x80b780b4b084b05454718741b54071405410b074b07380437341704150414031))).map Grid.toRows)
private def box27660_1_gram5_run0 : Option (Grid 12) := box27660_1_gram5_run0Rows.map Grid.ofRows
private theorem box27660_1_gram5_run0_eq : (box27660_1_gram4_left.bind (run row27660Orientation.signs 16 0x80b780b4b084b05454718741b54071405410b074b07380437341704150414031)) = box27660_1_gram5_run0 := by decide +kernel

private theorem box27660_1_gram5_run : box27660_1_gram4_left.bind (run row27660Orientation.signs 16 0x80b780b4b084b05454718741b54071405410b074b07380437341704150414031) = box27660_1_gram5_run0 :=
  box27660_1_gram5_run0_eq

def box27660_1_gram5 : Tree 12 := .close 16 0x80b780b4b084b05454718741b54071405410b074b07380437341704150414031
private theorem box27660_1_gram5_checked : box27660_1_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27660_1_gram5_run (by decide +kernel)

private def box27660_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram4_right.bind (run row27660Orientation.signs 6 0x321021979740849370414031))).map Grid.toRows)
private def box27660_1_gram6_run0 : Option (Grid 12) := box27660_1_gram6_run0Rows.map Grid.ofRows
private theorem box27660_1_gram6_run0_eq : (box27660_1_gram4_right.bind (run row27660Orientation.signs 6 0x321021979740849370414031)) = box27660_1_gram6_run0 := by decide +kernel

private theorem box27660_1_gram6_run : box27660_1_gram4_right.bind (run row27660Orientation.signs 6 0x321021979740849370414031) = box27660_1_gram6_run0 :=
  box27660_1_gram6_run0_eq

private def box27660_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram6_run0 0 0 1 7 (-180796002362037) false).map Grid.toRows)
private def box27660_1_gram6_left : Option (Grid 12) := box27660_1_gram6_leftRows.map Grid.ofRows
private theorem box27660_1_gram6_left_eq : splitChild? row27660Orientation.signs box27660_1_gram6_run0 0 0 1 7 (-180796002362037) false = box27660_1_gram6_left := by decide +kernel

private def box27660_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram6_run0 0 0 1 7 (-180796002362037) true).map Grid.toRows)
private def box27660_1_gram6_right : Option (Grid 12) := box27660_1_gram6_rightRows.map Grid.ofRows
private theorem box27660_1_gram6_right_eq : splitChild? row27660Orientation.signs box27660_1_gram6_run0 0 0 1 7 (-180796002362037) true = box27660_1_gram6_right := by decide +kernel

private def box27660_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram6_left.bind (run row27660Orientation.signs 16 0x40b880b4b054809390735073b0725471b0718071507187417341704173212170))).map Grid.toRows)
private def box27660_1_gram7_run0 : Option (Grid 12) := box27660_1_gram7_run0Rows.map Grid.ofRows
private theorem box27660_1_gram7_run0_eq : (box27660_1_gram6_left.bind (run row27660Orientation.signs 16 0x40b880b4b054809390735073b0725471b0718071507187417341704173212170)) = box27660_1_gram7_run0 := by decide +kernel

private theorem box27660_1_gram7_run : box27660_1_gram6_left.bind (run row27660Orientation.signs 16 0x40b880b4b054809390735073b0725471b0718071507187417341704173212170) = box27660_1_gram7_run0 :=
  box27660_1_gram7_run0_eq

def box27660_1_gram7 : Tree 12 := .close 16 0x40b880b4b054809390735073b0725471b0718071507187417341704173212170
private theorem box27660_1_gram7_checked : box27660_1_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27660_1_gram7_run (by decide +kernel)

private def box27660_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram6_right.bind (run row27660Orientation.signs 13 0xb084b05480548093b073907373b885b7b574b354547187417341))).map Grid.toRows)
private def box27660_1_gram8_run0 : Option (Grid 12) := box27660_1_gram8_run0Rows.map Grid.ofRows
private theorem box27660_1_gram8_run0_eq : (box27660_1_gram6_right.bind (run row27660Orientation.signs 13 0xb084b05480548093b073907373b885b7b574b354547187417341)) = box27660_1_gram8_run0 := by decide +kernel

private theorem box27660_1_gram8_run : box27660_1_gram6_right.bind (run row27660Orientation.signs 13 0xb084b05480548093b073907373b885b7b574b354547187417341) = box27660_1_gram8_run0 :=
  box27660_1_gram8_run0_eq

def box27660_1_gram8 : Tree 12 := .close 13 0xb084b05480548093b073907373b885b7b574b354547187417341
private theorem box27660_1_gram8_checked : box27660_1_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27660_1_gram8_run (by decide +kernel)

def box27660_1_gram6 : Tree 12 := .split 6 0x321021979740849370414031 1 7 (-180796002362037) box27660_1_gram7 box27660_1_gram8
private theorem box27660_1_gram6_checked : box27660_1_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27660_1_gram6_run box27660_1_gram6_left_eq box27660_1_gram6_right_eq box27660_1_gram7_checked box27660_1_gram8_checked

def box27660_1_gram4 : Tree 12 := .split 3 0x502121755471 3 4 (164728064296339) box27660_1_gram5 box27660_1_gram6
private theorem box27660_1_gram4_checked : box27660_1_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box27660_1_gram4_run box27660_1_gram4_left_eq box27660_1_gram4_right_eq box27660_1_gram5_checked box27660_1_gram6_checked

private def box27660_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram3_right.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_1_gram9_run0 : Option (Grid 12) := box27660_1_gram9_run0Rows.map Grid.ofRows
private theorem box27660_1_gram9_run0_eq : (box27660_1_gram3_right.bind (run row27660Orientation.signs 1 0x5471)) = box27660_1_gram9_run0 := by decide +kernel

private theorem box27660_1_gram9_run : box27660_1_gram3_right.bind (run row27660Orientation.signs 1 0x5471) = box27660_1_gram9_run0 :=
  box27660_1_gram9_run0_eq

private def box27660_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram9_run0 0 0 3 4 (164728064296339) false).map Grid.toRows)
private def box27660_1_gram9_left : Option (Grid 12) := box27660_1_gram9_leftRows.map Grid.ofRows
private theorem box27660_1_gram9_left_eq : splitChild? row27660Orientation.signs box27660_1_gram9_run0 0 0 3 4 (164728064296339) false = box27660_1_gram9_left := by decide +kernel

private def box27660_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram9_run0 0 0 3 4 (164728064296339) true).map Grid.toRows)
private def box27660_1_gram9_right : Option (Grid 12) := box27660_1_gram9_rightRows.map Grid.ofRows
private theorem box27660_1_gram9_right_eq : splitChild? row27660Orientation.signs box27660_1_gram9_run0 0 0 3 4 (164728064296339) true = box27660_1_gram9_right := by decide +kernel

private def box27660_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram9_left.bind (run row27660Orientation.signs 12 0xb375b384b543b398b940b0748493b0737341534170414031))).map Grid.toRows)
private def box27660_1_gram10_run0 : Option (Grid 12) := box27660_1_gram10_run0Rows.map Grid.ofRows
private theorem box27660_1_gram10_run0_eq : (box27660_1_gram9_left.bind (run row27660Orientation.signs 12 0xb375b384b543b398b940b0748493b0737341534170414031)) = box27660_1_gram10_run0 := by decide +kernel

private theorem box27660_1_gram10_run : box27660_1_gram9_left.bind (run row27660Orientation.signs 12 0xb375b384b543b398b940b0748493b0737341534170414031) = box27660_1_gram10_run0 :=
  box27660_1_gram10_run0_eq

def box27660_1_gram10 : Tree 12 := .close 12 0xb375b384b543b398b940b0748493b0737341534170414031
private theorem box27660_1_gram10_checked : box27660_1_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box27660_1_gram10_run (by decide +kernel)

private def box27660_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram9_right.bind (run row27660Orientation.signs 2 0x32104031))).map Grid.toRows)
private def box27660_1_gram11_run0 : Option (Grid 12) := box27660_1_gram11_run0Rows.map Grid.ofRows
private theorem box27660_1_gram11_run0_eq : (box27660_1_gram9_right.bind (run row27660Orientation.signs 2 0x32104031)) = box27660_1_gram11_run0 := by decide +kernel

private theorem box27660_1_gram11_run : box27660_1_gram9_right.bind (run row27660Orientation.signs 2 0x32104031) = box27660_1_gram11_run0 :=
  box27660_1_gram11_run0_eq

private def box27660_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram11_run0 0 0 1 7 (-133334497181353) false).map Grid.toRows)
private def box27660_1_gram11_left : Option (Grid 12) := box27660_1_gram11_leftRows.map Grid.ofRows
private theorem box27660_1_gram11_left_eq : splitChild? row27660Orientation.signs box27660_1_gram11_run0 0 0 1 7 (-133334497181353) false = box27660_1_gram11_left := by decide +kernel

private def box27660_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram11_run0 0 0 1 7 (-133334497181353) true).map Grid.toRows)
private def box27660_1_gram11_right : Option (Grid 12) := box27660_1_gram11_rightRows.map Grid.ofRows
private theorem box27660_1_gram11_right_eq : splitChild? row27660Orientation.signs box27660_1_gram11_run0 0 0 1 7 (-133334497181353) true = box27660_1_gram11_right := by decide +kernel

private def box27660_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram11_left.bind (run row27660Orientation.signs 7 0x73b8b3545341b574547187417341))).map Grid.toRows)
private def box27660_1_gram12_run0 : Option (Grid 12) := box27660_1_gram12_run0Rows.map Grid.ofRows
private theorem box27660_1_gram12_run0_eq : (box27660_1_gram11_left.bind (run row27660Orientation.signs 7 0x73b8b3545341b574547187417341)) = box27660_1_gram12_run0 := by decide +kernel

private theorem box27660_1_gram12_run : box27660_1_gram11_left.bind (run row27660Orientation.signs 7 0x73b8b3545341b574547187417341) = box27660_1_gram12_run0 :=
  box27660_1_gram12_run0_eq

def box27660_1_gram12 : Tree 12 := .close 7 0x73b8b3545341b574547187417341
private theorem box27660_1_gram12_checked : box27660_1_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box27660_1_gram12_run (by decide +kernel)

private def box27660_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram11_right.bind (run row27660Orientation.signs 14 0x73b8b375b532b3983250b940b05453415041b0745471874173417041))).map Grid.toRows)
private def box27660_1_gram13_run0 : Option (Grid 12) := box27660_1_gram13_run0Rows.map Grid.ofRows
private theorem box27660_1_gram13_run0_eq : (box27660_1_gram11_right.bind (run row27660Orientation.signs 14 0x73b8b375b532b3983250b940b05453415041b0745471874173417041)) = box27660_1_gram13_run0 := by decide +kernel

private theorem box27660_1_gram13_run : box27660_1_gram11_right.bind (run row27660Orientation.signs 14 0x73b8b375b532b3983250b940b05453415041b0745471874173417041) = box27660_1_gram13_run0 :=
  box27660_1_gram13_run0_eq

def box27660_1_gram13 : Tree 12 := .close 14 0x73b8b375b532b3983250b940b05453415041b0745471874173417041
private theorem box27660_1_gram13_checked : box27660_1_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box27660_1_gram13_run (by decide +kernel)

def box27660_1_gram11 : Tree 12 := .split 2 0x32104031 1 7 (-133334497181353) box27660_1_gram12 box27660_1_gram13
private theorem box27660_1_gram11_checked : box27660_1_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box27660_1_gram11_run box27660_1_gram11_left_eq box27660_1_gram11_right_eq box27660_1_gram12_checked box27660_1_gram13_checked

def box27660_1_gram9 : Tree 12 := .split 1 0x5471 3 4 (164728064296339) box27660_1_gram10 box27660_1_gram11
private theorem box27660_1_gram9_checked : box27660_1_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box27660_1_gram9_run box27660_1_gram9_left_eq box27660_1_gram9_right_eq box27660_1_gram10_checked box27660_1_gram11_checked

def box27660_1_gram3 : Tree 12 := .split 0 0x0 1 7 (-157065249771695) box27660_1_gram4 box27660_1_gram9
private theorem box27660_1_gram3_checked : box27660_1_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_1_gram3_run box27660_1_gram3_left_eq box27660_1_gram3_right_eq box27660_1_gram4_checked box27660_1_gram9_checked

def box27660_1_gram1 : Tree 12 := .split 1 0x9174 3 4 (124929373640300) box27660_1_gram2 box27660_1_gram3
private theorem box27660_1_gram1_checked : box27660_1_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_1_gram1_run box27660_1_gram1_left_eq box27660_1_gram1_right_eq box27660_1_gram2_checked box27660_1_gram3_checked

private theorem box27660_1_gram14_run : box27660_1_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_1_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_1_gram0_right

private def box27660_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram0_right 0 0 3 4 (124929373640300) false).map Grid.toRows)
private def box27660_1_gram14_left : Option (Grid 12) := box27660_1_gram14_leftRows.map Grid.ofRows
private theorem box27660_1_gram14_left_eq : splitChild? row27660Orientation.signs box27660_1_gram0_right 0 0 3 4 (124929373640300) false = box27660_1_gram14_left := by decide +kernel

private def box27660_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram0_right 0 0 3 4 (124929373640300) true).map Grid.toRows)
private def box27660_1_gram14_right : Option (Grid 12) := box27660_1_gram14_rightRows.map Grid.ofRows
private theorem box27660_1_gram14_right_eq : splitChild? row27660Orientation.signs box27660_1_gram0_right 0 0 3 4 (124929373640300) true = box27660_1_gram14_right := by decide +kernel

private def box27660_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram14_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143))).map Grid.toRows)
private def box27660_1_gram15_run0 : Option (Grid 12) := box27660_1_gram15_run0Rows.map Grid.ofRows
private theorem box27660_1_gram15_run0_eq : (box27660_1_gram14_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143)) = box27660_1_gram15_run0 := by decide +kernel

private theorem box27660_1_gram15_run : box27660_1_gram14_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143) = box27660_1_gram15_run0 :=
  box27660_1_gram15_run0_eq

def box27660_1_gram15 : Tree 12 := .close 9 0xb17571b4b184b193b983b183b543b3849143
private theorem box27660_1_gram15_checked : box27660_1_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27660_1_gram15_run (by decide +kernel)

private theorem box27660_1_gram16_run : box27660_1_gram14_right.bind (run row27660Orientation.signs 0 0x0) = box27660_1_gram14_right :=
  run_from_zero row27660Orientation.signs 0 box27660_1_gram14_right

private def box27660_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram14_right 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27660_1_gram16_left : Option (Grid 12) := box27660_1_gram16_leftRows.map Grid.ofRows
private theorem box27660_1_gram16_left_eq : splitChild? row27660Orientation.signs box27660_1_gram14_right 0 0 1 7 (-62142239410325) false = box27660_1_gram16_left := by decide +kernel

private def box27660_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram14_right 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27660_1_gram16_right : Option (Grid 12) := box27660_1_gram16_rightRows.map Grid.ofRows
private theorem box27660_1_gram16_right_eq : splitChild? row27660Orientation.signs box27660_1_gram14_right 0 0 1 7 (-62142239410325) true = box27660_1_gram16_right := by decide +kernel

private def box27660_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram16_left.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_1_gram17_run0 : Option (Grid 12) := box27660_1_gram17_run0Rows.map Grid.ofRows
private theorem box27660_1_gram17_run0_eq : (box27660_1_gram16_left.bind (run row27660Orientation.signs 1 0x5471)) = box27660_1_gram17_run0 := by decide +kernel

private theorem box27660_1_gram17_run : box27660_1_gram16_left.bind (run row27660Orientation.signs 1 0x5471) = box27660_1_gram17_run0 :=
  box27660_1_gram17_run0_eq

private def box27660_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram17_run0 0 0 3 4 (164728064296339) false).map Grid.toRows)
private def box27660_1_gram17_left : Option (Grid 12) := box27660_1_gram17_leftRows.map Grid.ofRows
private theorem box27660_1_gram17_left_eq : splitChild? row27660Orientation.signs box27660_1_gram17_run0 0 0 3 4 (164728064296339) false = box27660_1_gram17_left := by decide +kernel

private def box27660_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram17_run0 0 0 3 4 (164728064296339) true).map Grid.toRows)
private def box27660_1_gram17_right : Option (Grid 12) := box27660_1_gram17_rightRows.map Grid.ofRows
private theorem box27660_1_gram17_right_eq : splitChild? row27660Orientation.signs box27660_1_gram17_run0 0 0 3 4 (164728064296339) true = box27660_1_gram17_right := by decide +kernel

private def box27660_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram17_left.bind (run row27660Orientation.signs 13 0x52b3b273321073b4b3842150b398b940b0748493734153414031))).map Grid.toRows)
private def box27660_1_gram18_run0 : Option (Grid 12) := box27660_1_gram18_run0Rows.map Grid.ofRows
private theorem box27660_1_gram18_run0_eq : (box27660_1_gram17_left.bind (run row27660Orientation.signs 13 0x52b3b273321073b4b3842150b398b940b0748493734153414031)) = box27660_1_gram18_run0 := by decide +kernel

private theorem box27660_1_gram18_run : box27660_1_gram17_left.bind (run row27660Orientation.signs 13 0x52b3b273321073b4b3842150b398b940b0748493734153414031) = box27660_1_gram18_run0 :=
  box27660_1_gram18_run0_eq

def box27660_1_gram18 : Tree 12 := .close 13 0x52b3b273321073b4b3842150b398b940b0748493734153414031
private theorem box27660_1_gram18_checked : box27660_1_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box27660_1_gram18_run (by decide +kernel)

private def box27660_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram17_right.bind (run row27660Orientation.signs 3 0x918473414031))).map Grid.toRows)
private def box27660_1_gram19_run0 : Option (Grid 12) := box27660_1_gram19_run0Rows.map Grid.ofRows
private theorem box27660_1_gram19_run0_eq : (box27660_1_gram17_right.bind (run row27660Orientation.signs 3 0x918473414031)) = box27660_1_gram19_run0 := by decide +kernel

private theorem box27660_1_gram19_run : box27660_1_gram17_right.bind (run row27660Orientation.signs 3 0x918473414031) = box27660_1_gram19_run0 :=
  box27660_1_gram19_run0_eq

private def box27660_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram19_run0 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27660_1_gram19_left : Option (Grid 12) := box27660_1_gram19_leftRows.map Grid.ofRows
private theorem box27660_1_gram19_left_eq : splitChild? row27660Orientation.signs box27660_1_gram19_run0 0 0 1 7 (-85872992000668) false = box27660_1_gram19_left := by decide +kernel

private def box27660_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_1_gram19_run0 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27660_1_gram19_right : Option (Grid 12) := box27660_1_gram19_rightRows.map Grid.ofRows
private theorem box27660_1_gram19_right_eq : splitChild? row27660Orientation.signs box27660_1_gram19_run0 0 0 1 7 (-85872992000668) true = box27660_1_gram19_right := by decide +kernel

private def box27660_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram19_left.bind (run row27660Orientation.signs 14 0x73b8b375b532b3983250b940b05453415041b0745471874173417041))).map Grid.toRows)
private def box27660_1_gram20_run0 : Option (Grid 12) := box27660_1_gram20_run0Rows.map Grid.ofRows
private theorem box27660_1_gram20_run0_eq : (box27660_1_gram19_left.bind (run row27660Orientation.signs 14 0x73b8b375b532b3983250b940b05453415041b0745471874173417041)) = box27660_1_gram20_run0 := by decide +kernel

private theorem box27660_1_gram20_run : box27660_1_gram19_left.bind (run row27660Orientation.signs 14 0x73b8b375b532b3983250b940b05453415041b0745471874173417041) = box27660_1_gram20_run0 :=
  box27660_1_gram20_run0_eq

def box27660_1_gram20 : Tree 12 := .close 14 0x73b8b375b532b3983250b940b05453415041b0745471874173417041
private theorem box27660_1_gram20_checked : box27660_1_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27660_1_gram20_run (by decide +kernel)

private def box27660_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram19_right.bind (run row27660Orientation.signs 21 0xb193b983b372b23132502150b13073b8b398b094b983b3815041b940b184b174b0745471874170417031))).map Grid.toRows)
private def box27660_1_gram21_run0 : Option (Grid 12) := box27660_1_gram21_run0Rows.map Grid.ofRows
private theorem box27660_1_gram21_run0_eq : (box27660_1_gram19_right.bind (run row27660Orientation.signs 21 0xb193b983b372b23132502150b13073b8b398b094b983b3815041b940b184b174b0745471874170417031)) = box27660_1_gram21_run0 := by decide +kernel

private theorem box27660_1_gram21_run : box27660_1_gram19_right.bind (run row27660Orientation.signs 21 0xb193b983b372b23132502150b13073b8b398b094b983b3815041b940b184b174b0745471874170417031) = box27660_1_gram21_run0 :=
  box27660_1_gram21_run0_eq

def box27660_1_gram21 : Tree 12 := .close 21 0xb193b983b372b23132502150b13073b8b398b094b983b3815041b940b184b174b0745471874170417031
private theorem box27660_1_gram21_checked : box27660_1_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box27660_1_gram21_run (by decide +kernel)

def box27660_1_gram19 : Tree 12 := .split 3 0x918473414031 1 7 (-85872992000668) box27660_1_gram20 box27660_1_gram21
private theorem box27660_1_gram19_checked : box27660_1_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box27660_1_gram19_run box27660_1_gram19_left_eq box27660_1_gram19_right_eq box27660_1_gram20_checked box27660_1_gram21_checked

def box27660_1_gram17 : Tree 12 := .split 1 0x5471 3 4 (164728064296339) box27660_1_gram18 box27660_1_gram19
private theorem box27660_1_gram17_checked : box27660_1_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box27660_1_gram17_run box27660_1_gram17_left_eq box27660_1_gram17_right_eq box27660_1_gram18_checked box27660_1_gram19_checked

private def box27660_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_1_gram16_right.bind (run row27660Orientation.signs 21 0x704373b143b1b341b13073b8b398b394b094b983b0718741b3987154b983b3815471b184b17471545471))).map Grid.toRows)
private def box27660_1_gram22_run0 : Option (Grid 12) := box27660_1_gram22_run0Rows.map Grid.ofRows
private theorem box27660_1_gram22_run0_eq : (box27660_1_gram16_right.bind (run row27660Orientation.signs 21 0x704373b143b1b341b13073b8b398b394b094b983b0718741b3987154b983b3815471b184b17471545471)) = box27660_1_gram22_run0 := by decide +kernel

private theorem box27660_1_gram22_run : box27660_1_gram16_right.bind (run row27660Orientation.signs 21 0x704373b143b1b341b13073b8b398b394b094b983b0718741b3987154b983b3815471b184b17471545471) = box27660_1_gram22_run0 :=
  box27660_1_gram22_run0_eq

def box27660_1_gram22 : Tree 12 := .close 21 0x704373b143b1b341b13073b8b398b394b094b983b0718741b3987154b983b3815471b184b17471545471
private theorem box27660_1_gram22_checked : box27660_1_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27660_1_gram22_run (by decide +kernel)

def box27660_1_gram16 : Tree 12 := .split 0 0x0 1 7 (-62142239410325) box27660_1_gram17 box27660_1_gram22
private theorem box27660_1_gram16_checked : box27660_1_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box27660_1_gram16_run box27660_1_gram16_left_eq box27660_1_gram16_right_eq box27660_1_gram17_checked box27660_1_gram22_checked

def box27660_1_gram14 : Tree 12 := .split 0 0x0 3 4 (124929373640300) box27660_1_gram15 box27660_1_gram16
private theorem box27660_1_gram14_checked : box27660_1_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_1_gram14_run box27660_1_gram14_left_eq box27660_1_gram14_right_eq box27660_1_gram15_checked box27660_1_gram16_checked

def box27660_1_gram0 : Tree 12 := .split 2 0x5021b398 1 7 (-109603744591010) box27660_1_gram1 box27660_1_gram14
private theorem box27660_1_gram0_checked : box27660_1_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_1_start = true :=
  Tree.checkToFrom_split_eq box27660_1_gram0_run box27660_1_gram0_left_eq box27660_1_gram0_right_eq box27660_1_gram1_checked box27660_1_gram14_checked

def box27660_1 : CoherenceTree 12 := .box box27660_1_gram0

theorem box27660_1_checked : box27660_1.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27660_1_gram0)
    box27660_1_start_eq box27660_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
