module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20986 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20986_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20986Pattern row20986Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box20986_4_start : Option (Grid 12) := box20986_4_startRows.map Grid.ofRows
private theorem box20986_4_start_eq : (some (angleStart row20986Pattern row20986Cuts (207851678114774, 208221114021707))) = box20986_4_start := by decide +kernel

private def box20986_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_start.bind (run row20986Orientation.signs 22 0x80438230b0838453804354818453548154105471502121303210b4758475b273425321533260634021306310))).map Grid.toRows)
private def box20986_4_gram0_run0 : Option (Grid 12) := box20986_4_gram0_run0Rows.map Grid.ofRows
private theorem box20986_4_gram0_run0_eq : (box20986_4_start.bind (run row20986Orientation.signs 22 0x80438230b0838453804354818453548154105471502121303210b4758475b273425321533260634021306310)) = box20986_4_gram0_run0 := by decide +kernel

private theorem box20986_4_gram0_run : box20986_4_start.bind (run row20986Orientation.signs 22 0x80438230b0838453804354818453548154105471502121303210b4758475b273425321533260634021306310) = box20986_4_gram0_run0 :=
  box20986_4_gram0_run0_eq

private def box20986_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram0_run0 0 0 0 11 (98202541611773) false).map Grid.toRows)
private def box20986_4_gram0_left : Option (Grid 12) := box20986_4_gram0_leftRows.map Grid.ofRows
private theorem box20986_4_gram0_left_eq : splitChild? row20986Orientation.signs box20986_4_gram0_run0 0 0 0 11 (98202541611773) false = box20986_4_gram0_left := by decide +kernel

private def box20986_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram0_run0 0 0 0 11 (98202541611773) true).map Grid.toRows)
private def box20986_4_gram0_right : Option (Grid 12) := box20986_4_gram0_rightRows.map Grid.ofRows
private theorem box20986_4_gram0_right_eq : splitChild? row20986Orientation.signs box20986_4_gram0_run0 0 0 0 11 (98202541611773) true = box20986_4_gram0_right := by decide +kernel

private def box20986_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram0_left.bind (run row20986Orientation.signs 11 0x502173647054b573215376427032502121303210a0b8))).map Grid.toRows)
private def box20986_4_gram1_run0 : Option (Grid 12) := box20986_4_gram1_run0Rows.map Grid.ofRows
private theorem box20986_4_gram1_run0_eq : (box20986_4_gram0_left.bind (run row20986Orientation.signs 11 0x502173647054b573215376427032502121303210a0b8)) = box20986_4_gram1_run0 := by decide +kernel

private theorem box20986_4_gram1_run : box20986_4_gram0_left.bind (run row20986Orientation.signs 11 0x502173647054b573215376427032502121303210a0b8) = box20986_4_gram1_run0 :=
  box20986_4_gram1_run0_eq

private def box20986_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram1_run0 0 0 0 11 (43193255406806) false).map Grid.toRows)
private def box20986_4_gram1_left : Option (Grid 12) := box20986_4_gram1_leftRows.map Grid.ofRows
private theorem box20986_4_gram1_left_eq : splitChild? row20986Orientation.signs box20986_4_gram1_run0 0 0 0 11 (43193255406806) false = box20986_4_gram1_left := by decide +kernel

private def box20986_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram1_run0 0 0 0 11 (43193255406806) true).map Grid.toRows)
private def box20986_4_gram1_right : Option (Grid 12) := box20986_4_gram1_rightRows.map Grid.ofRows
private theorem box20986_4_gram1_right_eq : splitChild? row20986Orientation.signs box20986_4_gram1_run0 0 0 0 11 (43193255406806) true = box20986_4_gram1_right := by decide +kernel

private def box20986_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram1_left.bind (run row20986Orientation.signs 5 0xb395b593b540b340b430))).map Grid.toRows)
private def box20986_4_gram2_run0 : Option (Grid 12) := box20986_4_gram2_run0Rows.map Grid.ofRows
private theorem box20986_4_gram2_run0_eq : (box20986_4_gram1_left.bind (run row20986Orientation.signs 5 0xb395b593b540b340b430)) = box20986_4_gram2_run0 := by decide +kernel

private theorem box20986_4_gram2_run : box20986_4_gram1_left.bind (run row20986Orientation.signs 5 0xb395b593b540b340b430) = box20986_4_gram2_run0 :=
  box20986_4_gram2_run0_eq

def box20986_4_gram2 : Tree 12 := .close 5 0xb395b593b540b340b430
private theorem box20986_4_gram2_checked : box20986_4_gram2.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box20986_4_gram2_run (by decide +kernel)

private theorem box20986_4_gram3_run : box20986_4_gram1_right.bind (run row20986Orientation.signs 0 0x0) = box20986_4_gram1_right :=
  run_from_zero row20986Orientation.signs 0 box20986_4_gram1_right

private def box20986_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram1_right 0 0 0 7 (83605278481436) false).map Grid.toRows)
private def box20986_4_gram3_left : Option (Grid 12) := box20986_4_gram3_leftRows.map Grid.ofRows
private theorem box20986_4_gram3_left_eq : splitChild? row20986Orientation.signs box20986_4_gram1_right 0 0 0 7 (83605278481436) false = box20986_4_gram3_left := by decide +kernel

private def box20986_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram1_right 0 0 0 7 (83605278481436) true).map Grid.toRows)
private def box20986_4_gram3_right : Option (Grid 12) := box20986_4_gram3_rightRows.map Grid.ofRows
private theorem box20986_4_gram3_right_eq : splitChild? row20986Orientation.signs box20986_4_gram1_right 0 0 0 7 (83605278481436) true = box20986_4_gram3_right := by decide +kernel

private def box20986_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_4_gram4_run0 : Option (Grid 12) := box20986_4_gram4_run0Rows.map Grid.ofRows
private theorem box20986_4_gram4_run0_eq : (box20986_4_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_4_gram4_run0 := by decide +kernel

private theorem box20986_4_gram4_run : box20986_4_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_4_gram4_run0 :=
  box20986_4_gram4_run0_eq

def box20986_4_gram4 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_4_gram4_checked : box20986_4_gram4.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box20986_4_gram4_run (by decide +kernel)

private def box20986_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram3_right.bind (run row20986Orientation.signs 7 0xa5b9a083b573a3b8b672b370b270))).map Grid.toRows)
private def box20986_4_gram5_run0 : Option (Grid 12) := box20986_4_gram5_run0Rows.map Grid.ofRows
private theorem box20986_4_gram5_run0_eq : (box20986_4_gram3_right.bind (run row20986Orientation.signs 7 0xa5b9a083b573a3b8b672b370b270)) = box20986_4_gram5_run0 := by decide +kernel

private theorem box20986_4_gram5_run : box20986_4_gram3_right.bind (run row20986Orientation.signs 7 0xa5b9a083b573a3b8b672b370b270) = box20986_4_gram5_run0 :=
  box20986_4_gram5_run0_eq

private def box20986_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram5_run0 0 0 0 11 (70697898509289) false).map Grid.toRows)
private def box20986_4_gram5_left : Option (Grid 12) := box20986_4_gram5_leftRows.map Grid.ofRows
private theorem box20986_4_gram5_left_eq : splitChild? row20986Orientation.signs box20986_4_gram5_run0 0 0 0 11 (70697898509289) false = box20986_4_gram5_left := by decide +kernel

private def box20986_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram5_run0 0 0 0 11 (70697898509289) true).map Grid.toRows)
private def box20986_4_gram5_right : Option (Grid 12) := box20986_4_gram5_rightRows.map Grid.ofRows
private theorem box20986_4_gram5_right_eq : splitChild? row20986Orientation.signs box20986_4_gram5_run0 0 0 0 11 (70697898509289) true = box20986_4_gram5_right := by decide +kernel

private def box20986_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram5_left.bind (run row20986Orientation.signs 8 0xb0a6a064a0b3a4b0a3b0b370b640b430))).map Grid.toRows)
private def box20986_4_gram6_run0 : Option (Grid 12) := box20986_4_gram6_run0Rows.map Grid.ofRows
private theorem box20986_4_gram6_run0_eq : (box20986_4_gram5_left.bind (run row20986Orientation.signs 8 0xb0a6a064a0b3a4b0a3b0b370b640b430)) = box20986_4_gram6_run0 := by decide +kernel

private theorem box20986_4_gram6_run : box20986_4_gram5_left.bind (run row20986Orientation.signs 8 0xb0a6a064a0b3a4b0a3b0b370b640b430) = box20986_4_gram6_run0 :=
  box20986_4_gram6_run0_eq

def box20986_4_gram6 : Tree 12 := .close 8 0xb0a6a064a0b3a4b0a3b0b370b640b430
private theorem box20986_4_gram6_checked : box20986_4_gram6.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box20986_4_gram6_run (by decide +kernel)

private def box20986_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram5_right.bind (run row20986Orientation.signs 21 0xb0a6a064a0b3607276b0a4b0b6a0b670b640b485b385a0b3b593a083a3b0b5a9a583a083a3b0b340b430))).map Grid.toRows)
private def box20986_4_gram7_run0 : Option (Grid 12) := box20986_4_gram7_run0Rows.map Grid.ofRows
private theorem box20986_4_gram7_run0_eq : (box20986_4_gram5_right.bind (run row20986Orientation.signs 21 0xb0a6a064a0b3607276b0a4b0b6a0b670b640b485b385a0b3b593a083a3b0b5a9a583a083a3b0b340b430)) = box20986_4_gram7_run0 := by decide +kernel

private theorem box20986_4_gram7_run : box20986_4_gram5_right.bind (run row20986Orientation.signs 21 0xb0a6a064a0b3607276b0a4b0b6a0b670b640b485b385a0b3b593a083a3b0b5a9a583a083a3b0b340b430) = box20986_4_gram7_run0 :=
  box20986_4_gram7_run0_eq

def box20986_4_gram7 : Tree 12 := .close 21 0xb0a6a064a0b3607276b0a4b0b6a0b670b640b485b385a0b3b593a083a3b0b5a9a583a083a3b0b340b430
private theorem box20986_4_gram7_checked : box20986_4_gram7.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box20986_4_gram7_run (by decide +kernel)

def box20986_4_gram5 : Tree 12 := .split 7 0xa5b9a083b573a3b8b672b370b270 0 11 (70697898509289) box20986_4_gram6 box20986_4_gram7
private theorem box20986_4_gram5_checked : box20986_4_gram5.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box20986_4_gram5_run box20986_4_gram5_left_eq box20986_4_gram5_right_eq box20986_4_gram6_checked box20986_4_gram7_checked

def box20986_4_gram3 : Tree 12 := .split 0 0x0 0 7 (83605278481436) box20986_4_gram4 box20986_4_gram5
private theorem box20986_4_gram3_checked : box20986_4_gram3.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box20986_4_gram3_run box20986_4_gram3_left_eq box20986_4_gram3_right_eq box20986_4_gram4_checked box20986_4_gram5_checked

def box20986_4_gram1 : Tree 12 := .split 11 0x502173647054b573215376427032502121303210a0b8 0 11 (43193255406806) box20986_4_gram2 box20986_4_gram3
private theorem box20986_4_gram1_checked : box20986_4_gram1.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box20986_4_gram1_run box20986_4_gram1_left_eq box20986_4_gram1_right_eq box20986_4_gram2_checked box20986_4_gram3_checked

private def box20986_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram0_right.bind (run row20986Orientation.signs 17 0x70325021213032107364705482532153764232102153502121303210215321303210))).map Grid.toRows)
private def box20986_4_gram8_run0 : Option (Grid 12) := box20986_4_gram8_run0Rows.map Grid.ofRows
private theorem box20986_4_gram8_run0_eq : (box20986_4_gram0_right.bind (run row20986Orientation.signs 17 0x70325021213032107364705482532153764232102153502121303210215321303210)) = box20986_4_gram8_run0 := by decide +kernel

private theorem box20986_4_gram8_run : box20986_4_gram0_right.bind (run row20986Orientation.signs 17 0x70325021213032107364705482532153764232102153502121303210215321303210) = box20986_4_gram8_run0 :=
  box20986_4_gram8_run0_eq

private def box20986_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram8_run0 0 0 0 11 (153211827816740) false).map Grid.toRows)
private def box20986_4_gram8_left : Option (Grid 12) := box20986_4_gram8_leftRows.map Grid.ofRows
private theorem box20986_4_gram8_left_eq : splitChild? row20986Orientation.signs box20986_4_gram8_run0 0 0 0 11 (153211827816740) false = box20986_4_gram8_left := by decide +kernel

private def box20986_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram8_run0 0 0 0 11 (153211827816740) true).map Grid.toRows)
private def box20986_4_gram8_right : Option (Grid 12) := box20986_4_gram8_rightRows.map Grid.ofRows
private theorem box20986_4_gram8_right_eq : splitChild? row20986Orientation.signs box20986_4_gram8_run0 0 0 0 11 (153211827816740) true = box20986_4_gram8_right := by decide +kernel

private theorem box20986_4_gram9_run : box20986_4_gram8_left.bind (run row20986Orientation.signs 0 0x0) = box20986_4_gram8_left :=
  run_from_zero row20986Orientation.signs 0 box20986_4_gram8_left

private def box20986_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram8_left 0 0 0 7 (83605278481436) false).map Grid.toRows)
private def box20986_4_gram9_left : Option (Grid 12) := box20986_4_gram9_leftRows.map Grid.ofRows
private theorem box20986_4_gram9_left_eq : splitChild? row20986Orientation.signs box20986_4_gram8_left 0 0 0 7 (83605278481436) false = box20986_4_gram9_left := by decide +kernel

private def box20986_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram8_left 0 0 0 7 (83605278481436) true).map Grid.toRows)
private def box20986_4_gram9_right : Option (Grid 12) := box20986_4_gram9_rightRows.map Grid.ofRows
private theorem box20986_4_gram9_right_eq : splitChild? row20986Orientation.signs box20986_4_gram8_left 0 0 0 7 (83605278481436) true = box20986_4_gram9_right := by decide +kernel

private def box20986_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram9_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_4_gram10_run0 : Option (Grid 12) := box20986_4_gram10_run0Rows.map Grid.ofRows
private theorem box20986_4_gram10_run0_eq : (box20986_4_gram9_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_4_gram10_run0 := by decide +kernel

private theorem box20986_4_gram10_run : box20986_4_gram9_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_4_gram10_run0 :=
  box20986_4_gram10_run0_eq

def box20986_4_gram10 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_4_gram10_checked : box20986_4_gram10.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box20986_4_gram10_run (by decide +kernel)

private def box20986_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram9_right.bind (run row20986Orientation.signs 4 0x9753875373647640))).map Grid.toRows)
private def box20986_4_gram11_run0 : Option (Grid 12) := box20986_4_gram11_run0Rows.map Grid.ofRows
private theorem box20986_4_gram11_run0_eq : (box20986_4_gram9_right.bind (run row20986Orientation.signs 4 0x9753875373647640)) = box20986_4_gram11_run0 := by decide +kernel

private theorem box20986_4_gram11_run : box20986_4_gram9_right.bind (run row20986Orientation.signs 4 0x9753875373647640) = box20986_4_gram11_run0 :=
  box20986_4_gram11_run0_eq

private def box20986_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram11_run0 0 0 0 11 (125707184714256) false).map Grid.toRows)
private def box20986_4_gram11_left : Option (Grid 12) := box20986_4_gram11_leftRows.map Grid.ofRows
private theorem box20986_4_gram11_left_eq : splitChild? row20986Orientation.signs box20986_4_gram11_run0 0 0 0 11 (125707184714256) false = box20986_4_gram11_left := by decide +kernel

private def box20986_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram11_run0 0 0 0 11 (125707184714256) true).map Grid.toRows)
private def box20986_4_gram11_right : Option (Grid 12) := box20986_4_gram11_rightRows.map Grid.ofRows
private theorem box20986_4_gram11_right_eq : splitChild? row20986Orientation.signs box20986_4_gram11_run0 0 0 0 11 (125707184714256) true = box20986_4_gram11_right := by decide +kernel

private def box20986_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram11_left.bind (run row20986Orientation.signs 2 0x97b8b672))).map Grid.toRows)
private def box20986_4_gram12_run0 : Option (Grid 12) := box20986_4_gram12_run0Rows.map Grid.ofRows
private theorem box20986_4_gram12_run0_eq : (box20986_4_gram11_left.bind (run row20986Orientation.signs 2 0x97b8b672)) = box20986_4_gram12_run0 := by decide +kernel

private theorem box20986_4_gram12_run : box20986_4_gram11_left.bind (run row20986Orientation.signs 2 0x97b8b672) = box20986_4_gram12_run0 :=
  box20986_4_gram12_run0_eq

private def box20986_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram12_run0 0 0 0 7 (106798180221677) false).map Grid.toRows)
private def box20986_4_gram12_left : Option (Grid 12) := box20986_4_gram12_leftRows.map Grid.ofRows
private theorem box20986_4_gram12_left_eq : splitChild? row20986Orientation.signs box20986_4_gram12_run0 0 0 0 7 (106798180221677) false = box20986_4_gram12_left := by decide +kernel

private def box20986_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram12_run0 0 0 0 7 (106798180221677) true).map Grid.toRows)
private def box20986_4_gram12_right : Option (Grid 12) := box20986_4_gram12_rightRows.map Grid.ofRows
private theorem box20986_4_gram12_right_eq : splitChild? row20986Orientation.signs box20986_4_gram12_run0 0 0 0 7 (106798180221677) true = box20986_4_gram12_right := by decide +kernel

private def box20986_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram12_left.bind (run row20986Orientation.signs 12 0x98b787b5b593b5739753875353717541b370734071407130))).map Grid.toRows)
private def box20986_4_gram13_run0 : Option (Grid 12) := box20986_4_gram13_run0Rows.map Grid.ofRows
private theorem box20986_4_gram13_run0_eq : (box20986_4_gram12_left.bind (run row20986Orientation.signs 12 0x98b787b5b593b5739753875353717541b370734071407130)) = box20986_4_gram13_run0 := by decide +kernel

private theorem box20986_4_gram13_run : box20986_4_gram12_left.bind (run row20986Orientation.signs 12 0x98b787b5b593b5739753875353717541b370734071407130) = box20986_4_gram13_run0 :=
  box20986_4_gram13_run0_eq

def box20986_4_gram13 : Tree 12 := .close 12 0x98b787b5b593b5739753875353717541b370734071407130
private theorem box20986_4_gram13_checked : box20986_4_gram13.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box20986_4_gram13_run (by decide +kernel)

private def box20986_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram12_right.bind (run row20986Orientation.signs 28 0xa0b6a08380738072b6708270b64087b997b8a3b887b5b485b385b593b573975387538253b38260727532703282b032b0b370b27076407320))).map Grid.toRows)
private def box20986_4_gram14_run0 : Option (Grid 12) := box20986_4_gram14_run0Rows.map Grid.ofRows
private theorem box20986_4_gram14_run0_eq : (box20986_4_gram12_right.bind (run row20986Orientation.signs 28 0xa0b6a08380738072b6708270b64087b997b8a3b887b5b485b385b593b573975387538253b38260727532703282b032b0b370b27076407320)) = box20986_4_gram14_run0 := by decide +kernel

private theorem box20986_4_gram14_run : box20986_4_gram12_right.bind (run row20986Orientation.signs 28 0xa0b6a08380738072b6708270b64087b997b8a3b887b5b485b385b593b573975387538253b38260727532703282b032b0b370b27076407320) = box20986_4_gram14_run0 :=
  box20986_4_gram14_run0_eq

def box20986_4_gram14 : Tree 12 := .close 28 0xa0b6a08380738072b6708270b64087b997b8a3b887b5b485b385b593b573975387538253b38260727532703282b032b0b370b27076407320
private theorem box20986_4_gram14_checked : box20986_4_gram14.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box20986_4_gram14_run (by decide +kernel)

def box20986_4_gram12 : Tree 12 := .split 2 0x97b8b672 0 7 (106798180221677) box20986_4_gram13 box20986_4_gram14
private theorem box20986_4_gram12_checked : box20986_4_gram12.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box20986_4_gram12_run box20986_4_gram12_left_eq box20986_4_gram12_right_eq box20986_4_gram13_checked box20986_4_gram14_checked

private def box20986_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram11_right.bind (run row20986Orientation.signs 9 0x97b887b997b887b997b887b997b8b340b130))).map Grid.toRows)
private def box20986_4_gram15_run0 : Option (Grid 12) := box20986_4_gram15_run0Rows.map Grid.ofRows
private theorem box20986_4_gram15_run0_eq : (box20986_4_gram11_right.bind (run row20986Orientation.signs 9 0x97b887b997b887b997b887b997b8b340b130)) = box20986_4_gram15_run0 := by decide +kernel

private theorem box20986_4_gram15_run : box20986_4_gram11_right.bind (run row20986Orientation.signs 9 0x97b887b997b887b997b887b997b8b340b130) = box20986_4_gram15_run0 :=
  box20986_4_gram15_run0_eq

private def box20986_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram15_run0 0 0 0 7 (106798180221677) false).map Grid.toRows)
private def box20986_4_gram15_left : Option (Grid 12) := box20986_4_gram15_leftRows.map Grid.ofRows
private theorem box20986_4_gram15_left_eq : splitChild? row20986Orientation.signs box20986_4_gram15_run0 0 0 0 7 (106798180221677) false = box20986_4_gram15_left := by decide +kernel

private def box20986_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram15_run0 0 0 0 7 (106798180221677) true).map Grid.toRows)
private def box20986_4_gram15_right : Option (Grid 12) := box20986_4_gram15_rightRows.map Grid.ofRows
private theorem box20986_4_gram15_right_eq : splitChild? row20986Orientation.signs box20986_4_gram15_run0 0 0 0 7 (106798180221677) true = box20986_4_gram15_right := by decide +kernel

private def box20986_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram15_left.bind (run row20986Orientation.signs 8 0xb593b583b5735371b370734071407130))).map Grid.toRows)
private def box20986_4_gram16_run0 : Option (Grid 12) := box20986_4_gram16_run0Rows.map Grid.ofRows
private theorem box20986_4_gram16_run0_eq : (box20986_4_gram15_left.bind (run row20986Orientation.signs 8 0xb593b583b5735371b370734071407130)) = box20986_4_gram16_run0 := by decide +kernel

private theorem box20986_4_gram16_run : box20986_4_gram15_left.bind (run row20986Orientation.signs 8 0xb593b583b5735371b370734071407130) = box20986_4_gram16_run0 :=
  box20986_4_gram16_run0_eq

def box20986_4_gram16 : Tree 12 := .close 8 0xb593b583b5735371b370734071407130
private theorem box20986_4_gram16_checked : box20986_4_gram16.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box20986_4_gram16_run (by decide +kernel)

private def box20986_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram15_right.bind (run row20986Orientation.signs 23 0xb1a6a1b5a1b3b6726140b230b130b320a5b9a1b9a3b8b385b593b5739173b38282b0b370b2703270764071407320))).map Grid.toRows)
private def box20986_4_gram17_run0 : Option (Grid 12) := box20986_4_gram17_run0Rows.map Grid.ofRows
private theorem box20986_4_gram17_run0_eq : (box20986_4_gram15_right.bind (run row20986Orientation.signs 23 0xb1a6a1b5a1b3b6726140b230b130b320a5b9a1b9a3b8b385b593b5739173b38282b0b370b2703270764071407320)) = box20986_4_gram17_run0 := by decide +kernel

private theorem box20986_4_gram17_run : box20986_4_gram15_right.bind (run row20986Orientation.signs 23 0xb1a6a1b5a1b3b6726140b230b130b320a5b9a1b9a3b8b385b593b5739173b38282b0b370b2703270764071407320) = box20986_4_gram17_run0 :=
  box20986_4_gram17_run0_eq

def box20986_4_gram17 : Tree 12 := .close 23 0xb1a6a1b5a1b3b6726140b230b130b320a5b9a1b9a3b8b385b593b5739173b38282b0b370b2703270764071407320
private theorem box20986_4_gram17_checked : box20986_4_gram17.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box20986_4_gram17_run (by decide +kernel)

def box20986_4_gram15 : Tree 12 := .split 9 0x97b887b997b887b997b887b997b8b340b130 0 7 (106798180221677) box20986_4_gram16 box20986_4_gram17
private theorem box20986_4_gram15_checked : box20986_4_gram15.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box20986_4_gram15_run box20986_4_gram15_left_eq box20986_4_gram15_right_eq box20986_4_gram16_checked box20986_4_gram17_checked

def box20986_4_gram11 : Tree 12 := .split 4 0x9753875373647640 0 11 (125707184714256) box20986_4_gram12 box20986_4_gram15
private theorem box20986_4_gram11_checked : box20986_4_gram11.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box20986_4_gram11_run box20986_4_gram11_left_eq box20986_4_gram11_right_eq box20986_4_gram12_checked box20986_4_gram15_checked

def box20986_4_gram9 : Tree 12 := .split 0 0x0 0 7 (83605278481436) box20986_4_gram10 box20986_4_gram11
private theorem box20986_4_gram9_checked : box20986_4_gram9.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box20986_4_gram9_run box20986_4_gram9_left_eq box20986_4_gram9_right_eq box20986_4_gram10_checked box20986_4_gram11_checked

private theorem box20986_4_gram18_run : box20986_4_gram8_right.bind (run row20986Orientation.signs 0 0x0) = box20986_4_gram8_right :=
  run_from_zero row20986Orientation.signs 0 box20986_4_gram8_right

private def box20986_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram8_right 0 0 0 7 (85752446375867) false).map Grid.toRows)
private def box20986_4_gram18_left : Option (Grid 12) := box20986_4_gram18_leftRows.map Grid.ofRows
private theorem box20986_4_gram18_left_eq : splitChild? row20986Orientation.signs box20986_4_gram8_right 0 0 0 7 (85752446375867) false = box20986_4_gram18_left := by decide +kernel

private def box20986_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram8_right 0 0 0 7 (85752446375867) true).map Grid.toRows)
private def box20986_4_gram18_right : Option (Grid 12) := box20986_4_gram18_rightRows.map Grid.ofRows
private theorem box20986_4_gram18_right_eq : splitChild? row20986Orientation.signs box20986_4_gram8_right 0 0 0 7 (85752446375867) true = box20986_4_gram18_right := by decide +kernel

private def box20986_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram18_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_4_gram19_run0 : Option (Grid 12) := box20986_4_gram19_run0Rows.map Grid.ofRows
private theorem box20986_4_gram19_run0_eq : (box20986_4_gram18_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_4_gram19_run0 := by decide +kernel

private theorem box20986_4_gram19_run : box20986_4_gram18_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_4_gram19_run0 :=
  box20986_4_gram19_run0_eq

def box20986_4_gram19 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_4_gram19_checked : box20986_4_gram19.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box20986_4_gram19_run (by decide +kernel)

private def box20986_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram18_right.bind (run row20986Orientation.signs 14 0xb38787b997b887b997b887b997b887b997b887b99753875373647640))).map Grid.toRows)
private def box20986_4_gram20_run0 : Option (Grid 12) := box20986_4_gram20_run0Rows.map Grid.ofRows
private theorem box20986_4_gram20_run0_eq : (box20986_4_gram18_right.bind (run row20986Orientation.signs 14 0xb38787b997b887b997b887b997b887b997b887b99753875373647640)) = box20986_4_gram20_run0 := by decide +kernel

private theorem box20986_4_gram20_run : box20986_4_gram18_right.bind (run row20986Orientation.signs 14 0xb38787b997b887b997b887b997b887b997b887b99753875373647640) = box20986_4_gram20_run0 :=
  box20986_4_gram20_run0_eq

private def box20986_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram20_run0 0 0 0 11 (180716470919223) false).map Grid.toRows)
private def box20986_4_gram20_left : Option (Grid 12) := box20986_4_gram20_leftRows.map Grid.ofRows
private theorem box20986_4_gram20_left_eq : splitChild? row20986Orientation.signs box20986_4_gram20_run0 0 0 0 11 (180716470919223) false = box20986_4_gram20_left := by decide +kernel

private def box20986_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram20_run0 0 0 0 11 (180716470919223) true).map Grid.toRows)
private def box20986_4_gram20_right : Option (Grid 12) := box20986_4_gram20_rightRows.map Grid.ofRows
private theorem box20986_4_gram20_right_eq : splitChild? row20986Orientation.signs box20986_4_gram20_run0 0 0 0 11 (180716470919223) true = box20986_4_gram20_right := by decide +kernel

private def box20986_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram20_left.bind (run row20986Orientation.signs 3 0x87b997b8b370))).map Grid.toRows)
private def box20986_4_gram21_run0 : Option (Grid 12) := box20986_4_gram21_run0Rows.map Grid.ofRows
private theorem box20986_4_gram21_run0_eq : (box20986_4_gram20_left.bind (run row20986Orientation.signs 3 0x87b997b8b370)) = box20986_4_gram21_run0 := by decide +kernel

private theorem box20986_4_gram21_run : box20986_4_gram20_left.bind (run row20986Orientation.signs 3 0x87b997b8b370) = box20986_4_gram21_run0 :=
  box20986_4_gram21_run0_eq

private def box20986_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram21_run0 0 0 0 7 (107871764168892) false).map Grid.toRows)
private def box20986_4_gram21_left : Option (Grid 12) := box20986_4_gram21_leftRows.map Grid.ofRows
private theorem box20986_4_gram21_left_eq : splitChild? row20986Orientation.signs box20986_4_gram21_run0 0 0 0 7 (107871764168892) false = box20986_4_gram21_left := by decide +kernel

private def box20986_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_4_gram21_run0 0 0 0 7 (107871764168892) true).map Grid.toRows)
private def box20986_4_gram21_right : Option (Grid 12) := box20986_4_gram21_rightRows.map Grid.ofRows
private theorem box20986_4_gram21_right_eq : splitChild? row20986Orientation.signs box20986_4_gram21_run0 0 0 0 7 (107871764168892) true = box20986_4_gram21_right := by decide +kernel

private def box20986_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram21_left.bind (run row20986Orientation.signs 8 0xb583b5715371b37073407140b1307130))).map Grid.toRows)
private def box20986_4_gram22_run0 : Option (Grid 12) := box20986_4_gram22_run0Rows.map Grid.ofRows
private theorem box20986_4_gram22_run0_eq : (box20986_4_gram21_left.bind (run row20986Orientation.signs 8 0xb583b5715371b37073407140b1307130)) = box20986_4_gram22_run0 := by decide +kernel

private theorem box20986_4_gram22_run : box20986_4_gram21_left.bind (run row20986Orientation.signs 8 0xb583b5715371b37073407140b1307130) = box20986_4_gram22_run0 :=
  box20986_4_gram22_run0_eq

def box20986_4_gram22 : Tree 12 := .close 8 0xb583b5715371b37073407140b1307130
private theorem box20986_4_gram22_checked : box20986_4_gram22.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box20986_4_gram22_run (by decide +kernel)

private def box20986_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram21_right.bind (run row20986Orientation.signs 26 0xb083b0738073b382703282b1b370b270827032708230b1302130b32087b997b873b880b79753875375327032b370b27032707320))).map Grid.toRows)
private def box20986_4_gram23_run0 : Option (Grid 12) := box20986_4_gram23_run0Rows.map Grid.ofRows
private theorem box20986_4_gram23_run0_eq : (box20986_4_gram21_right.bind (run row20986Orientation.signs 26 0xb083b0738073b382703282b1b370b270827032708230b1302130b32087b997b873b880b79753875375327032b370b27032707320)) = box20986_4_gram23_run0 := by decide +kernel

private theorem box20986_4_gram23_run : box20986_4_gram21_right.bind (run row20986Orientation.signs 26 0xb083b0738073b382703282b1b370b270827032708230b1302130b32087b997b873b880b79753875375327032b370b27032707320) = box20986_4_gram23_run0 :=
  box20986_4_gram23_run0_eq

def box20986_4_gram23 : Tree 12 := .close 26 0xb083b0738073b382703282b1b370b270827032708230b1302130b32087b997b873b880b79753875375327032b370b27032707320
private theorem box20986_4_gram23_checked : box20986_4_gram23.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box20986_4_gram23_run (by decide +kernel)

def box20986_4_gram21 : Tree 12 := .split 3 0x87b997b8b370 0 7 (107871764168892) box20986_4_gram22 box20986_4_gram23
private theorem box20986_4_gram21_checked : box20986_4_gram21.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box20986_4_gram21_run box20986_4_gram21_left_eq box20986_4_gram21_right_eq box20986_4_gram22_checked box20986_4_gram23_checked

private def box20986_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_4_gram20_right.bind (run row20986Orientation.signs 6 0xb073b385b593b532b370b230))).map Grid.toRows)
private def box20986_4_gram24_run0 : Option (Grid 12) := box20986_4_gram24_run0Rows.map Grid.ofRows
private theorem box20986_4_gram24_run0_eq : (box20986_4_gram20_right.bind (run row20986Orientation.signs 6 0xb073b385b593b532b370b230)) = box20986_4_gram24_run0 := by decide +kernel

private theorem box20986_4_gram24_run : box20986_4_gram20_right.bind (run row20986Orientation.signs 6 0xb073b385b593b532b370b230) = box20986_4_gram24_run0 :=
  box20986_4_gram24_run0_eq

def box20986_4_gram24 : Tree 12 := .close 6 0xb073b385b593b532b370b230
private theorem box20986_4_gram24_checked : box20986_4_gram24.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box20986_4_gram24_run (by decide +kernel)

def box20986_4_gram20 : Tree 12 := .split 14 0xb38787b997b887b997b887b997b887b997b887b99753875373647640 0 11 (180716470919223) box20986_4_gram21 box20986_4_gram24
private theorem box20986_4_gram20_checked : box20986_4_gram20.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box20986_4_gram20_run box20986_4_gram20_left_eq box20986_4_gram20_right_eq box20986_4_gram21_checked box20986_4_gram24_checked

def box20986_4_gram18 : Tree 12 := .split 0 0x0 0 7 (85752446375867) box20986_4_gram19 box20986_4_gram20
private theorem box20986_4_gram18_checked : box20986_4_gram18.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box20986_4_gram18_run box20986_4_gram18_left_eq box20986_4_gram18_right_eq box20986_4_gram19_checked box20986_4_gram20_checked

def box20986_4_gram8 : Tree 12 := .split 17 0x70325021213032107364705482532153764232102153502121303210215321303210 0 11 (153211827816740) box20986_4_gram9 box20986_4_gram18
private theorem box20986_4_gram8_checked : box20986_4_gram8.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box20986_4_gram8_run box20986_4_gram8_left_eq box20986_4_gram8_right_eq box20986_4_gram9_checked box20986_4_gram18_checked

def box20986_4_gram0 : Tree 12 := .split 22 0x80438230b0838453804354818453548154105471502121303210b4758475b273425321533260634021306310 0 11 (98202541611773) box20986_4_gram1 box20986_4_gram8
private theorem box20986_4_gram0_checked : box20986_4_gram0.checkToFrom row20986Orientation.signs (fun _ => false) box20986_4_start = true :=
  Tree.checkToFrom_split_eq box20986_4_gram0_run box20986_4_gram0_left_eq box20986_4_gram0_right_eq box20986_4_gram1_checked box20986_4_gram8_checked

def box20986_4 : CoherenceTree 12 := .box box20986_4_gram0

theorem box20986_4_checked : box20986_4.withAngles row20986Pattern row20986Orientation.signs row20986Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20986Pattern) (s := row20986Orientation.signs) (cuts := row20986Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box20986_4_gram0)
    box20986_4_start_eq box20986_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
