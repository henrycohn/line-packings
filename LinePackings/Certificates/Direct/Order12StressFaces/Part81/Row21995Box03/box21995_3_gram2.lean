module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.Bounds

/-! # Gram checks for row 21995 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_3_gram2_run : box21995_3_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram1_left

private def box21995_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram1_left 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box21995_3_gram2_left : Option (Grid 12) := box21995_3_gram2_leftRows.map Grid.ofRows
private theorem box21995_3_gram2_left_eq : splitChild? row21995Orientation.signs box21995_3_gram1_left 0 0 0 5 (162140989275806) false = box21995_3_gram2_left := by decide +kernel

private def box21995_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram1_left 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box21995_3_gram2_right : Option (Grid 12) := box21995_3_gram2_rightRows.map Grid.ofRows
private theorem box21995_3_gram2_right_eq : splitChild? row21995Orientation.signs box21995_3_gram1_left 0 0 0 5 (162140989275806) true = box21995_3_gram2_right := by decide +kernel

private def box21995_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram2_left.bind (run row21995Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box21995_3_gram3_run0 : Option (Grid 12) := box21995_3_gram3_run0Rows.map Grid.ofRows
private theorem box21995_3_gram3_run0_eq : (box21995_3_gram2_left.bind (run row21995Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150)) = box21995_3_gram3_run0 := by decide +kernel

private theorem box21995_3_gram3_run : box21995_3_gram2_left.bind (run row21995Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150) = box21995_3_gram3_run0 :=
  box21995_3_gram3_run0_eq

def box21995_3_gram3 : Tree 12 := .close 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150
private theorem box21995_3_gram3_checked : box21995_3_gram3.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram3_run (by decide +kernel)

private theorem box21995_3_gram4_run : box21995_3_gram2_right.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram2_right :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram2_right

private def box21995_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram2_right 0 0 1 11 (40382935357842) false).map Grid.toRows)
private def box21995_3_gram4_left : Option (Grid 12) := box21995_3_gram4_leftRows.map Grid.ofRows
private theorem box21995_3_gram4_left_eq : splitChild? row21995Orientation.signs box21995_3_gram2_right 0 0 1 11 (40382935357842) false = box21995_3_gram4_left := by decide +kernel

private def box21995_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram2_right 0 0 1 11 (40382935357842) true).map Grid.toRows)
private def box21995_3_gram4_right : Option (Grid 12) := box21995_3_gram4_rightRows.map Grid.ofRows
private theorem box21995_3_gram4_right_eq : splitChild? row21995Orientation.signs box21995_3_gram2_right 0 0 1 11 (40382935357842) true = box21995_3_gram4_right := by decide +kernel

private def box21995_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram4_left.bind (run row21995Orientation.signs 32 0xb094b481b061b690b6a984a761a474b1b4a1b781845194a0a6908475a1b471a485b174b1b4a154a1b081a051a5418031a1b8a8b7a1b581b554b1b781b751b051))).map Grid.toRows)
private def box21995_3_gram5_run0 : Option (Grid 12) := box21995_3_gram5_run0Rows.map Grid.ofRows
private theorem box21995_3_gram5_run0_eq : (box21995_3_gram4_left.bind (run row21995Orientation.signs 32 0xb094b481b061b690b6a984a761a474b1b4a1b781845194a0a6908475a1b471a485b174b1b4a154a1b081a051a5418031a1b8a8b7a1b581b554b1b781b751b051)) = box21995_3_gram5_run0 := by decide +kernel

private theorem box21995_3_gram5_run : box21995_3_gram4_left.bind (run row21995Orientation.signs 32 0xb094b481b061b690b6a984a761a474b1b4a1b781845194a0a6908475a1b471a485b174b1b4a154a1b081a051a5418031a1b8a8b7a1b581b554b1b781b751b051) = box21995_3_gram5_run0 :=
  box21995_3_gram5_run0_eq

def box21995_3_gram5 : Tree 12 := .close 32 0xb094b481b061b690b6a984a761a474b1b4a1b781845194a0a6908475a1b471a485b174b1b4a154a1b081a051a5418031a1b8a8b7a1b581b554b1b781b751b051
private theorem box21995_3_gram5_checked : box21995_3_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram5_run (by decide +kernel)

private theorem box21995_3_gram6_run : box21995_3_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram4_right

private def box21995_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram4_right 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box21995_3_gram6_left : Option (Grid 12) := box21995_3_gram6_leftRows.map Grid.ofRows
private theorem box21995_3_gram6_left_eq : splitChild? row21995Orientation.signs box21995_3_gram4_right 0 0 0 5 (183703308021025) false = box21995_3_gram6_left := by decide +kernel

private def box21995_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram4_right 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box21995_3_gram6_right : Option (Grid 12) := box21995_3_gram6_rightRows.map Grid.ofRows
private theorem box21995_3_gram6_right_eq : splitChild? row21995Orientation.signs box21995_3_gram4_right 0 0 0 5 (183703308021025) true = box21995_3_gram6_right := by decide +kernel

private def box21995_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram6_left.bind (run row21995Orientation.signs 11 0xb1a4a1b8a8b7b781b751b490718571537532b0515310))).map Grid.toRows)
private def box21995_3_gram7_run0 : Option (Grid 12) := box21995_3_gram7_run0Rows.map Grid.ofRows
private theorem box21995_3_gram7_run0_eq : (box21995_3_gram6_left.bind (run row21995Orientation.signs 11 0xb1a4a1b8a8b7b781b751b490718571537532b0515310)) = box21995_3_gram7_run0 := by decide +kernel

private theorem box21995_3_gram7_run : box21995_3_gram6_left.bind (run row21995Orientation.signs 11 0xb1a4a1b8a8b7b781b751b490718571537532b0515310) = box21995_3_gram7_run0 :=
  box21995_3_gram7_run0_eq

def box21995_3_gram7 : Tree 12 := .close 11 0xb1a4a1b8a8b7b781b751b490718571537532b0515310
private theorem box21995_3_gram7_checked : box21995_3_gram7.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram7_run (by decide +kernel)

private def box21995_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram6_right.bind (run row21995Orientation.signs 3 0x715373855310))).map Grid.toRows)
private def box21995_3_gram8_run0 : Option (Grid 12) := box21995_3_gram8_run0Rows.map Grid.ofRows
private theorem box21995_3_gram8_run0_eq : (box21995_3_gram6_right.bind (run row21995Orientation.signs 3 0x715373855310)) = box21995_3_gram8_run0 := by decide +kernel

private theorem box21995_3_gram8_run : box21995_3_gram6_right.bind (run row21995Orientation.signs 3 0x715373855310) = box21995_3_gram8_run0 :=
  box21995_3_gram8_run0_eq

private def box21995_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram8_run0 0 0 1 11 (52160270458442) false).map Grid.toRows)
private def box21995_3_gram8_left : Option (Grid 12) := box21995_3_gram8_leftRows.map Grid.ofRows
private theorem box21995_3_gram8_left_eq : splitChild? row21995Orientation.signs box21995_3_gram8_run0 0 0 1 11 (52160270458442) false = box21995_3_gram8_left := by decide +kernel

private def box21995_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram8_run0 0 0 1 11 (52160270458442) true).map Grid.toRows)
private def box21995_3_gram8_right : Option (Grid 12) := box21995_3_gram8_rightRows.map Grid.ofRows
private theorem box21995_3_gram8_right_eq : splitChild? row21995Orientation.signs box21995_3_gram8_run0 0 0 1 11 (52160270458442) true = box21995_3_gram8_right := by decide +kernel

private def box21995_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram8_left.bind (run row21995Orientation.signs 7 0xb1a4b490a1b8a8b7b781b751b051))).map Grid.toRows)
private def box21995_3_gram9_run0 : Option (Grid 12) := box21995_3_gram9_run0Rows.map Grid.ofRows
private theorem box21995_3_gram9_run0_eq : (box21995_3_gram8_left.bind (run row21995Orientation.signs 7 0xb1a4b490a1b8a8b7b781b751b051)) = box21995_3_gram9_run0 := by decide +kernel

private theorem box21995_3_gram9_run : box21995_3_gram8_left.bind (run row21995Orientation.signs 7 0xb1a4b490a1b8a8b7b781b751b051) = box21995_3_gram9_run0 :=
  box21995_3_gram9_run0_eq

def box21995_3_gram9 : Tree 12 := .close 7 0xb1a4b490a1b8a8b7b781b751b051
private theorem box21995_3_gram9_checked : box21995_3_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram9_run (by decide +kernel)

private def box21995_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram8_right.bind (run row21995Orientation.signs 9 0xb1a4b460a1b8a8b7b781b690b720b251b051))).map Grid.toRows)
private def box21995_3_gram10_run0 : Option (Grid 12) := box21995_3_gram10_run0Rows.map Grid.ofRows
private theorem box21995_3_gram10_run0_eq : (box21995_3_gram8_right.bind (run row21995Orientation.signs 9 0xb1a4b460a1b8a8b7b781b690b720b251b051)) = box21995_3_gram10_run0 := by decide +kernel

private theorem box21995_3_gram10_run : box21995_3_gram8_right.bind (run row21995Orientation.signs 9 0xb1a4b460a1b8a8b7b781b690b720b251b051) = box21995_3_gram10_run0 :=
  box21995_3_gram10_run0_eq

def box21995_3_gram10 : Tree 12 := .close 9 0xb1a4b460a1b8a8b7b781b690b720b251b051
private theorem box21995_3_gram10_checked : box21995_3_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram10_run (by decide +kernel)

def box21995_3_gram8 : Tree 12 := .split 3 0x715373855310 1 11 (52160270458442) box21995_3_gram9 box21995_3_gram10
private theorem box21995_3_gram8_checked : box21995_3_gram8.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram8_run box21995_3_gram8_left_eq box21995_3_gram8_right_eq box21995_3_gram9_checked box21995_3_gram10_checked

def box21995_3_gram6 : Tree 12 := .split 0 0x0 0 5 (183703308021025) box21995_3_gram7 box21995_3_gram8
private theorem box21995_3_gram6_checked : box21995_3_gram6.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram6_run box21995_3_gram6_left_eq box21995_3_gram6_right_eq box21995_3_gram7_checked box21995_3_gram8_checked

def box21995_3_gram4 : Tree 12 := .split 0 0x0 1 11 (40382935357842) box21995_3_gram5 box21995_3_gram6
private theorem box21995_3_gram4_checked : box21995_3_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram4_run box21995_3_gram4_left_eq box21995_3_gram4_right_eq box21995_3_gram5_checked box21995_3_gram6_checked

def box21995_3_gram2 : Tree 12 := .split 0 0x0 0 5 (162140989275806) box21995_3_gram3 box21995_3_gram4
theorem box21995_3_gram2_checked : box21995_3_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram2_run box21995_3_gram2_left_eq box21995_3_gram2_right_eq box21995_3_gram3_checked box21995_3_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
