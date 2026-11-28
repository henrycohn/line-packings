module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box14695_15_start : Option (Grid 12) := box14695_15_startRows.map Grid.ofRows
private theorem box14695_15_start_eq : (some (angleStart row14695Pattern row14695Cuts (209329421742506, 209698857649439))) = box14695_15_start := by decide +kernel

private def box14695_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_start.bind (run row14695Orientation.signs 11 0xa584a397a09784a54031a798a6974253438132607230))).map Grid.toRows)
private def box14695_15_gram0_run0 : Option (Grid 12) := box14695_15_gram0_run0Rows.map Grid.ofRows
private theorem box14695_15_gram0_run0_eq : (box14695_15_start.bind (run row14695Orientation.signs 11 0xa584a397a09784a54031a798a6974253438132607230)) = box14695_15_gram0_run0 := by decide +kernel

private theorem box14695_15_gram0_run : box14695_15_start.bind (run row14695Orientation.signs 11 0xa584a397a09784a54031a798a6974253438132607230) = box14695_15_gram0_run0 :=
  box14695_15_gram0_run0_eq

private def box14695_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram0_run0 0 0 2 9 (-119787614801521) false).map Grid.toRows)
private def box14695_15_gram0_left : Option (Grid 12) := box14695_15_gram0_leftRows.map Grid.ofRows
private theorem box14695_15_gram0_left_eq : splitChild? row14695Orientation.signs box14695_15_gram0_run0 0 0 2 9 (-119787614801521) false = box14695_15_gram0_left := by decide +kernel

private def box14695_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram0_run0 0 0 2 9 (-119787614801521) true).map Grid.toRows)
private def box14695_15_gram0_right : Option (Grid 12) := box14695_15_gram0_rightRows.map Grid.ofRows
private theorem box14695_15_gram0_right_eq : splitChild? row14695Orientation.signs box14695_15_gram0_run0 0 0 2 9 (-119787614801521) true = box14695_15_gram0_right := by decide +kernel

private def box14695_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290))).map Grid.toRows)
private def box14695_15_gram1_run0 : Option (Grid 12) := box14695_15_gram1_run0Rows.map Grid.ofRows
private theorem box14695_15_gram1_run0_eq : (box14695_15_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290)) = box14695_15_gram1_run0 := by decide +kernel

private theorem box14695_15_gram1_run : box14695_15_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290) = box14695_15_gram1_run0 :=
  box14695_15_gram1_run0_eq

private def box14695_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram1_run0 0 0 2 3 (76310898188153) false).map Grid.toRows)
private def box14695_15_gram1_left : Option (Grid 12) := box14695_15_gram1_leftRows.map Grid.ofRows
private theorem box14695_15_gram1_left_eq : splitChild? row14695Orientation.signs box14695_15_gram1_run0 0 0 2 3 (76310898188153) false = box14695_15_gram1_left := by decide +kernel

private def box14695_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram1_run0 0 0 2 3 (76310898188153) true).map Grid.toRows)
private def box14695_15_gram1_right : Option (Grid 12) := box14695_15_gram1_rightRows.map Grid.ofRows
private theorem box14695_15_gram1_right_eq : splitChild? row14695Orientation.signs box14695_15_gram1_run0 0 0 2 3 (76310898188153) true = box14695_15_gram1_right := by decide +kernel

private def box14695_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram1_left.bind (run row14695Orientation.signs 1 0x8273))).map Grid.toRows)
private def box14695_15_gram2_run0 : Option (Grid 12) := box14695_15_gram2_run0Rows.map Grid.ofRows
private theorem box14695_15_gram2_run0_eq : (box14695_15_gram1_left.bind (run row14695Orientation.signs 1 0x8273)) = box14695_15_gram2_run0 := by decide +kernel

private theorem box14695_15_gram2_run : box14695_15_gram1_left.bind (run row14695Orientation.signs 1 0x8273) = box14695_15_gram2_run0 :=
  box14695_15_gram2_run0_eq

private def box14695_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram2_run0 0 0 2 9 (-164743236225480) false).map Grid.toRows)
private def box14695_15_gram2_left : Option (Grid 12) := box14695_15_gram2_leftRows.map Grid.ofRows
private theorem box14695_15_gram2_left_eq : splitChild? row14695Orientation.signs box14695_15_gram2_run0 0 0 2 9 (-164743236225480) false = box14695_15_gram2_left := by decide +kernel

private def box14695_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram2_run0 0 0 2 9 (-164743236225480) true).map Grid.toRows)
private def box14695_15_gram2_right : Option (Grid 12) := box14695_15_gram2_rightRows.map Grid.ofRows
private theorem box14695_15_gram2_right_eq : splitChild? row14695Orientation.signs box14695_15_gram2_run0 0 0 2 9 (-164743236225480) true = box14695_15_gram2_right := by decide +kernel

private def box14695_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram2_left.bind (run row14695Orientation.signs 1 0x9120))).map Grid.toRows)
private def box14695_15_gram3_run0 : Option (Grid 12) := box14695_15_gram3_run0Rows.map Grid.ofRows
private theorem box14695_15_gram3_run0_eq : (box14695_15_gram2_left.bind (run row14695Orientation.signs 1 0x9120)) = box14695_15_gram3_run0 := by decide +kernel

private theorem box14695_15_gram3_run : box14695_15_gram2_left.bind (run row14695Orientation.signs 1 0x9120) = box14695_15_gram3_run0 :=
  box14695_15_gram3_run0_eq

def box14695_15_gram3 : Tree 12 := .close 1 0x9120
private theorem box14695_15_gram3_checked : box14695_15_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box14695_15_gram3_run (by decide +kernel)

private def box14695_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram2_right.bind (run row14695Orientation.signs 3 0xa193a392a296))).map Grid.toRows)
private def box14695_15_gram4_run0 : Option (Grid 12) := box14695_15_gram4_run0Rows.map Grid.ofRows
private theorem box14695_15_gram4_run0_eq : (box14695_15_gram2_right.bind (run row14695Orientation.signs 3 0xa193a392a296)) = box14695_15_gram4_run0 := by decide +kernel

private theorem box14695_15_gram4_run : box14695_15_gram2_right.bind (run row14695Orientation.signs 3 0xa193a392a296) = box14695_15_gram4_run0 :=
  box14695_15_gram4_run0_eq

private def box14695_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram4_run0 0 0 2 3 (53093635070877) false).map Grid.toRows)
private def box14695_15_gram4_left : Option (Grid 12) := box14695_15_gram4_leftRows.map Grid.ofRows
private theorem box14695_15_gram4_left_eq : splitChild? row14695Orientation.signs box14695_15_gram4_run0 0 0 2 3 (53093635070877) false = box14695_15_gram4_left := by decide +kernel

private def box14695_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram4_run0 0 0 2 3 (53093635070877) true).map Grid.toRows)
private def box14695_15_gram4_right : Option (Grid 12) := box14695_15_gram4_rightRows.map Grid.ofRows
private theorem box14695_15_gram4_right_eq : splitChild? row14695Orientation.signs box14695_15_gram4_run0 0 0 2 3 (53093635070877) true = box14695_15_gram4_right := by decide +kernel

private def box14695_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram4_left.bind (run row14695Orientation.signs 12 0xa632a281a081a397a296a793a392a632a132a28182732130))).map Grid.toRows)
private def box14695_15_gram5_run0 : Option (Grid 12) := box14695_15_gram5_run0Rows.map Grid.ofRows
private theorem box14695_15_gram5_run0_eq : (box14695_15_gram4_left.bind (run row14695Orientation.signs 12 0xa632a281a081a397a296a793a392a632a132a28182732130)) = box14695_15_gram5_run0 := by decide +kernel

private theorem box14695_15_gram5_run : box14695_15_gram4_left.bind (run row14695Orientation.signs 12 0xa632a281a081a397a296a793a392a632a132a28182732130) = box14695_15_gram5_run0 :=
  box14695_15_gram5_run0_eq

private def box14695_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram5_run0 0 0 2 9 (-142265425513501) false).map Grid.toRows)
private def box14695_15_gram5_left : Option (Grid 12) := box14695_15_gram5_leftRows.map Grid.ofRows
private theorem box14695_15_gram5_left_eq : splitChild? row14695Orientation.signs box14695_15_gram5_run0 0 0 2 9 (-142265425513501) false = box14695_15_gram5_left := by decide +kernel

private def box14695_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram5_run0 0 0 2 9 (-142265425513501) true).map Grid.toRows)
private def box14695_15_gram5_right : Option (Grid 12) := box14695_15_gram5_rightRows.map Grid.ofRows
private theorem box14695_15_gram5_right_eq : splitChild? row14695Orientation.signs box14695_15_gram5_run0 0 0 2 9 (-142265425513501) true = box14695_15_gram5_right := by decide +kernel

private def box14695_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram5_left.bind (run row14695Orientation.signs 14 0xa362a632a231a32163a921a8a397a296a7938293a193a692a392a290))).map Grid.toRows)
private def box14695_15_gram6_run0 : Option (Grid 12) := box14695_15_gram6_run0Rows.map Grid.ofRows
private theorem box14695_15_gram6_run0_eq : (box14695_15_gram5_left.bind (run row14695Orientation.signs 14 0xa362a632a231a32163a921a8a397a296a7938293a193a692a392a290)) = box14695_15_gram6_run0 := by decide +kernel

private theorem box14695_15_gram6_run : box14695_15_gram5_left.bind (run row14695Orientation.signs 14 0xa362a632a231a32163a921a8a397a296a7938293a193a692a392a290) = box14695_15_gram6_run0 :=
  box14695_15_gram6_run0_eq

def box14695_15_gram6 : Tree 12 := .close 14 0xa362a632a231a32163a921a8a397a296a7938293a193a692a392a290
private theorem box14695_15_gram6_checked : box14695_15_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box14695_15_gram6_run (by decide +kernel)

private def box14695_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram5_right.bind (run row14695Orientation.signs 19 0x218551a482a3a532a1325132a231a32121a8a132a23182a0a890a397a793a392a092a132a296))).map Grid.toRows)
private def box14695_15_gram7_run0 : Option (Grid 12) := box14695_15_gram7_run0Rows.map Grid.ofRows
private theorem box14695_15_gram7_run0_eq : (box14695_15_gram5_right.bind (run row14695Orientation.signs 19 0x218551a482a3a532a1325132a231a32121a8a132a23182a0a890a397a793a392a092a132a296)) = box14695_15_gram7_run0 := by decide +kernel

private theorem box14695_15_gram7_run : box14695_15_gram5_right.bind (run row14695Orientation.signs 19 0x218551a482a3a532a1325132a231a32121a8a132a23182a0a890a397a793a392a092a132a296) = box14695_15_gram7_run0 :=
  box14695_15_gram7_run0_eq

def box14695_15_gram7 : Tree 12 := .close 19 0x218551a482a3a532a1325132a231a32121a8a132a23182a0a890a397a793a392a092a132a296
private theorem box14695_15_gram7_checked : box14695_15_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box14695_15_gram7_run (by decide +kernel)

def box14695_15_gram5 : Tree 12 := .split 12 0xa632a281a081a397a296a793a392a632a132a28182732130 2 9 (-142265425513501) box14695_15_gram6 box14695_15_gram7
private theorem box14695_15_gram5_checked : box14695_15_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box14695_15_gram5_run box14695_15_gram5_left_eq box14695_15_gram5_right_eq box14695_15_gram6_checked box14695_15_gram7_checked

private def box14695_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram4_right.bind (run row14695Orientation.signs 2 0xa8212130))).map Grid.toRows)
private def box14695_15_gram8_run0 : Option (Grid 12) := box14695_15_gram8_run0Rows.map Grid.ofRows
private theorem box14695_15_gram8_run0_eq : (box14695_15_gram4_right.bind (run row14695Orientation.signs 2 0xa8212130)) = box14695_15_gram8_run0 := by decide +kernel

private theorem box14695_15_gram8_run : box14695_15_gram4_right.bind (run row14695Orientation.signs 2 0xa8212130) = box14695_15_gram8_run0 :=
  box14695_15_gram8_run0_eq

def box14695_15_gram8 : Tree 12 := .close 2 0xa8212130
private theorem box14695_15_gram8_checked : box14695_15_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box14695_15_gram8_run (by decide +kernel)

def box14695_15_gram4 : Tree 12 := .split 3 0xa193a392a296 2 3 (53093635070877) box14695_15_gram5 box14695_15_gram8
private theorem box14695_15_gram4_checked : box14695_15_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_15_gram4_run box14695_15_gram4_left_eq box14695_15_gram4_right_eq box14695_15_gram5_checked box14695_15_gram8_checked

def box14695_15_gram2 : Tree 12 := .split 1 0x8273 2 9 (-164743236225480) box14695_15_gram3 box14695_15_gram4
private theorem box14695_15_gram2_checked : box14695_15_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_15_gram2_run box14695_15_gram2_left_eq box14695_15_gram2_right_eq box14695_15_gram3_checked box14695_15_gram4_checked

private def box14695_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram1_right.bind (run row14695Orientation.signs 11 0xa95353a2a392a3529532a28132419231823121304320))).map Grid.toRows)
private def box14695_15_gram9_run0 : Option (Grid 12) := box14695_15_gram9_run0Rows.map Grid.ofRows
private theorem box14695_15_gram9_run0_eq : (box14695_15_gram1_right.bind (run row14695Orientation.signs 11 0xa95353a2a392a3529532a28132419231823121304320)) = box14695_15_gram9_run0 := by decide +kernel

private theorem box14695_15_gram9_run : box14695_15_gram1_right.bind (run row14695Orientation.signs 11 0xa95353a2a392a3529532a28132419231823121304320) = box14695_15_gram9_run0 :=
  box14695_15_gram9_run0_eq

def box14695_15_gram9 : Tree 12 := .close 11 0xa95353a2a392a3529532a28132419231823121304320
private theorem box14695_15_gram9_checked : box14695_15_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_15_gram9_run (by decide +kernel)

def box14695_15_gram1 : Tree 12 := .split 4 0xa297a29672933290 2 3 (76310898188153) box14695_15_gram2 box14695_15_gram9
private theorem box14695_15_gram1_checked : box14695_15_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_15_gram1_run box14695_15_gram1_left_eq box14695_15_gram1_right_eq box14695_15_gram2_checked box14695_15_gram9_checked

private theorem box14695_15_gram10_run : box14695_15_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_15_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_15_gram0_right

private def box14695_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram0_right 0 0 2 3 (82942610052858) false).map Grid.toRows)
private def box14695_15_gram10_left : Option (Grid 12) := box14695_15_gram10_leftRows.map Grid.ofRows
private theorem box14695_15_gram10_left_eq : splitChild? row14695Orientation.signs box14695_15_gram0_right 0 0 2 3 (82942610052858) false = box14695_15_gram10_left := by decide +kernel

private def box14695_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram0_right 0 0 2 3 (82942610052858) true).map Grid.toRows)
private def box14695_15_gram10_right : Option (Grid 12) := box14695_15_gram10_rightRows.map Grid.ofRows
private theorem box14695_15_gram10_right_eq : splitChild? row14695Orientation.signs box14695_15_gram0_right 0 0 2 3 (82942610052858) true = box14695_15_gram10_right := by decide +kernel

private def box14695_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram10_left.bind (run row14695Orientation.signs 1 0x2130))).map Grid.toRows)
private def box14695_15_gram11_run0 : Option (Grid 12) := box14695_15_gram11_run0Rows.map Grid.ofRows
private theorem box14695_15_gram11_run0_eq : (box14695_15_gram10_left.bind (run row14695Orientation.signs 1 0x2130)) = box14695_15_gram11_run0 := by decide +kernel

private theorem box14695_15_gram11_run : box14695_15_gram10_left.bind (run row14695Orientation.signs 1 0x2130) = box14695_15_gram11_run0 :=
  box14695_15_gram11_run0_eq

private def box14695_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram11_run0 0 0 2 9 (-74831993377562) false).map Grid.toRows)
private def box14695_15_gram11_left : Option (Grid 12) := box14695_15_gram11_leftRows.map Grid.ofRows
private theorem box14695_15_gram11_left_eq : splitChild? row14695Orientation.signs box14695_15_gram11_run0 0 0 2 9 (-74831993377562) false = box14695_15_gram11_left := by decide +kernel

private def box14695_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram11_run0 0 0 2 9 (-74831993377562) true).map Grid.toRows)
private def box14695_15_gram11_right : Option (Grid 12) := box14695_15_gram11_rightRows.map Grid.ofRows
private theorem box14695_15_gram11_right_eq : splitChild? row14695Orientation.signs box14695_15_gram11_run0 0 0 2 9 (-74831993377562) true = box14695_15_gram11_right := by decide +kernel

private def box14695_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram11_left.bind (run row14695Orientation.signs 4 0xa180a092a297a296))).map Grid.toRows)
private def box14695_15_gram12_run0 : Option (Grid 12) := box14695_15_gram12_run0Rows.map Grid.ofRows
private theorem box14695_15_gram12_run0_eq : (box14695_15_gram11_left.bind (run row14695Orientation.signs 4 0xa180a092a297a296)) = box14695_15_gram12_run0 := by decide +kernel

private theorem box14695_15_gram12_run : box14695_15_gram11_left.bind (run row14695Orientation.signs 4 0xa180a092a297a296) = box14695_15_gram12_run0 :=
  box14695_15_gram12_run0_eq

private def box14695_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram12_run0 0 0 2 3 (56409491003230) false).map Grid.toRows)
private def box14695_15_gram12_left : Option (Grid 12) := box14695_15_gram12_leftRows.map Grid.ofRows
private theorem box14695_15_gram12_left_eq : splitChild? row14695Orientation.signs box14695_15_gram12_run0 0 0 2 3 (56409491003230) false = box14695_15_gram12_left := by decide +kernel

private def box14695_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram12_run0 0 0 2 3 (56409491003230) true).map Grid.toRows)
private def box14695_15_gram12_right : Option (Grid 12) := box14695_15_gram12_rightRows.map Grid.ofRows
private theorem box14695_15_gram12_right_eq : splitChild? row14695Orientation.signs box14695_15_gram12_run0 0 0 2 3 (56409491003230) true = box14695_15_gram12_right := by decide +kernel

private def box14695_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram12_left.bind (run row14695Orientation.signs 9 0x827380737032729361207298829360322130))).map Grid.toRows)
private def box14695_15_gram13_run0 : Option (Grid 12) := box14695_15_gram13_run0Rows.map Grid.ofRows
private theorem box14695_15_gram13_run0_eq : (box14695_15_gram12_left.bind (run row14695Orientation.signs 9 0x827380737032729361207298829360322130)) = box14695_15_gram13_run0 := by decide +kernel

private theorem box14695_15_gram13_run : box14695_15_gram12_left.bind (run row14695Orientation.signs 9 0x827380737032729361207298829360322130) = box14695_15_gram13_run0 :=
  box14695_15_gram13_run0_eq

private def box14695_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram13_run0 0 0 2 9 (-97309804089542) false).map Grid.toRows)
private def box14695_15_gram13_left : Option (Grid 12) := box14695_15_gram13_leftRows.map Grid.ofRows
private theorem box14695_15_gram13_left_eq : splitChild? row14695Orientation.signs box14695_15_gram13_run0 0 0 2 9 (-97309804089542) false = box14695_15_gram13_left := by decide +kernel

private def box14695_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram13_run0 0 0 2 9 (-97309804089542) true).map Grid.toRows)
private def box14695_15_gram13_right : Option (Grid 12) := box14695_15_gram13_rightRows.map Grid.ofRows
private theorem box14695_15_gram13_right_eq : splitChild? row14695Orientation.signs box14695_15_gram13_run0 0 0 2 9 (-97309804089542) true = box14695_15_gram13_right := by decide +kernel

private def box14695_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram13_left.bind (run row14695Orientation.signs 32 0xa392a132a28121a8a296a392a132a681a28161a9a296a681a132613261a921a8a296a392a632a281a231a290a132a081a397a792a392a1326180a297a296a19381938692a3929132))).map Grid.toRows)
private def box14695_15_gram14_run0 : Option (Grid 12) := box14695_15_gram14_run0Rows.map Grid.ofRows
private theorem box14695_15_gram14_run0_eq : (box14695_15_gram13_left.bind (run row14695Orientation.signs 32 0xa392a132a28121a8a296a392a132a681a28161a9a296a681a132613261a921a8a296a392a632a281a231a290a132a081a397a792a392a1326180a297a296a19381938692a3929132)) = box14695_15_gram14_run0 := by decide +kernel

private def box14695_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram14_run0.bind (run row14695Orientation.signs 4 0xa392a132a28121a8))).map Grid.toRows)
private def box14695_15_gram14_run32 : Option (Grid 12) := box14695_15_gram14_run32Rows.map Grid.ofRows
private theorem box14695_15_gram14_run32_eq : (box14695_15_gram14_run0.bind (run row14695Orientation.signs 4 0xa392a132a28121a8)) = box14695_15_gram14_run32 := by decide +kernel

private theorem box14695_15_gram14_run : box14695_15_gram13_left.bind (run row14695Orientation.signs 36 0xa392a132a28121a8a296a392a132a681a28161a9a296a681a132613261a921a8a296a392a632a281a231a290a132a081a397a792a392a1326180a297a296a19381938692a3929132) = box14695_15_gram14_run32 :=
  run_from_eq row14695Orientation.signs 32 4 0xa392a132a28121a8a296a392a132a681a28161a9a296a681a132613261a921a8a296a392a632a281a231a290a132a081a397a792a392a1326180a297a296a19381938692a3929132 box14695_15_gram14_run0_eq (box14695_15_gram14_run32_eq)

private def box14695_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram14_run32 0 0 2 3 (43142931478416) false).map Grid.toRows)
private def box14695_15_gram14_left : Option (Grid 12) := box14695_15_gram14_leftRows.map Grid.ofRows
private theorem box14695_15_gram14_left_eq : splitChild? row14695Orientation.signs box14695_15_gram14_run32 0 0 2 3 (43142931478416) false = box14695_15_gram14_left := by decide +kernel

private def box14695_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_15_gram14_run32 0 0 2 3 (43142931478416) true).map Grid.toRows)
private def box14695_15_gram14_right : Option (Grid 12) := box14695_15_gram14_rightRows.map Grid.ofRows
private theorem box14695_15_gram14_right_eq : splitChild? row14695Orientation.signs box14695_15_gram14_run32 0 0 2 3 (43142931478416) true = box14695_15_gram14_right := by decide +kernel

private def box14695_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram14_left.bind (run row14695Orientation.signs 7 0x218551a482a3a532a132a3212130))).map Grid.toRows)
private def box14695_15_gram15_run0 : Option (Grid 12) := box14695_15_gram15_run0Rows.map Grid.ofRows
private theorem box14695_15_gram15_run0_eq : (box14695_15_gram14_left.bind (run row14695Orientation.signs 7 0x218551a482a3a532a132a3212130)) = box14695_15_gram15_run0 := by decide +kernel

private theorem box14695_15_gram15_run : box14695_15_gram14_left.bind (run row14695Orientation.signs 7 0x218551a482a3a532a132a3212130) = box14695_15_gram15_run0 :=
  box14695_15_gram15_run0_eq

def box14695_15_gram15 : Tree 12 := .close 7 0x218551a482a3a532a132a3212130
private theorem box14695_15_gram15_checked : box14695_15_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box14695_15_gram15_run (by decide +kernel)

private def box14695_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram14_right.bind (run row14695Orientation.signs 2 0xa3212130))).map Grid.toRows)
private def box14695_15_gram16_run0 : Option (Grid 12) := box14695_15_gram16_run0Rows.map Grid.ofRows
private theorem box14695_15_gram16_run0_eq : (box14695_15_gram14_right.bind (run row14695Orientation.signs 2 0xa3212130)) = box14695_15_gram16_run0 := by decide +kernel

private theorem box14695_15_gram16_run : box14695_15_gram14_right.bind (run row14695Orientation.signs 2 0xa3212130) = box14695_15_gram16_run0 :=
  box14695_15_gram16_run0_eq

def box14695_15_gram16 : Tree 12 := .close 2 0xa3212130
private theorem box14695_15_gram16_checked : box14695_15_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box14695_15_gram16_run (by decide +kernel)

def box14695_15_gram14 : Tree 12 := .split 36 0xa392a132a28121a8a296a392a132a681a28161a9a296a681a132613261a921a8a296a392a632a281a231a290a132a081a397a792a392a1326180a297a296a19381938692a3929132 2 3 (43142931478416) box14695_15_gram15 box14695_15_gram16
private theorem box14695_15_gram14_checked : box14695_15_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box14695_15_gram14_run box14695_15_gram14_left_eq box14695_15_gram14_right_eq box14695_15_gram15_checked box14695_15_gram16_checked

private def box14695_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram13_right.bind (run row14695Orientation.signs 32 0x42a3a2534253a3929271a3214321213032102197a29642a3729371934253a2439172a132a391a681923143212130321061a9a297219742858293729381937193a17291326132213032102197a29672937193a79286929132))).map Grid.toRows)
private def box14695_15_gram17_run0 : Option (Grid 12) := box14695_15_gram17_run0Rows.map Grid.ofRows
private theorem box14695_15_gram17_run0_eq : (box14695_15_gram13_right.bind (run row14695Orientation.signs 32 0x42a3a2534253a3929271a3214321213032102197a29642a3729371934253a2439172a132a391a681923143212130321061a9a297219742858293729381937193a17291326132213032102197a29672937193a79286929132)) = box14695_15_gram17_run0 := by decide +kernel

private def box14695_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram17_run0.bind (run row14695Orientation.signs 12 0x42a3a2534253a3929271a3214321213032102197a29642a3))).map Grid.toRows)
private def box14695_15_gram17_run32 : Option (Grid 12) := box14695_15_gram17_run32Rows.map Grid.ofRows
private theorem box14695_15_gram17_run32_eq : (box14695_15_gram17_run0.bind (run row14695Orientation.signs 12 0x42a3a2534253a3929271a3214321213032102197a29642a3)) = box14695_15_gram17_run32 := by decide +kernel

private theorem box14695_15_gram17_run : box14695_15_gram13_right.bind (run row14695Orientation.signs 44 0x42a3a2534253a3929271a3214321213032102197a29642a3729371934253a2439172a132a391a681923143212130321061a9a297219742858293729381937193a17291326132213032102197a29672937193a79286929132) = box14695_15_gram17_run32 :=
  run_from_eq row14695Orientation.signs 32 12 0x42a3a2534253a3929271a3214321213032102197a29642a3729371934253a2439172a132a391a681923143212130321061a9a297219742858293729381937193a17291326132213032102197a29672937193a79286929132 box14695_15_gram17_run0_eq (box14695_15_gram17_run32_eq)

def box14695_15_gram17 : Tree 12 := .close 44 0x42a3a2534253a3929271a3214321213032102197a29642a3729371934253a2439172a132a391a681923143212130321061a9a297219742858293729381937193a17291326132213032102197a29672937193a79286929132
private theorem box14695_15_gram17_checked : box14695_15_gram17.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_15_gram17_run (by decide +kernel)

def box14695_15_gram13 : Tree 12 := .split 9 0x827380737032729361207298829360322130 2 9 (-97309804089542) box14695_15_gram14 box14695_15_gram17
private theorem box14695_15_gram13_checked : box14695_15_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_15_gram13_run box14695_15_gram13_left_eq box14695_15_gram13_right_eq box14695_15_gram14_checked box14695_15_gram17_checked

private def box14695_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram12_right.bind (run row14695Orientation.signs 6 0xa152a5325132a28182312130))).map Grid.toRows)
private def box14695_15_gram18_run0 : Option (Grid 12) := box14695_15_gram18_run0Rows.map Grid.ofRows
private theorem box14695_15_gram18_run0_eq : (box14695_15_gram12_right.bind (run row14695Orientation.signs 6 0xa152a5325132a28182312130)) = box14695_15_gram18_run0 := by decide +kernel

private theorem box14695_15_gram18_run : box14695_15_gram12_right.bind (run row14695Orientation.signs 6 0xa152a5325132a28182312130) = box14695_15_gram18_run0 :=
  box14695_15_gram18_run0_eq

def box14695_15_gram18 : Tree 12 := .close 6 0xa152a5325132a28182312130
private theorem box14695_15_gram18_checked : box14695_15_gram18.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_15_gram18_run (by decide +kernel)

def box14695_15_gram12 : Tree 12 := .split 4 0xa180a092a297a296 2 3 (56409491003230) box14695_15_gram13 box14695_15_gram18
private theorem box14695_15_gram12_checked : box14695_15_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box14695_15_gram12_run box14695_15_gram12_left_eq box14695_15_gram12_right_eq box14695_15_gram13_checked box14695_15_gram18_checked

private def box14695_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram11_right.bind (run row14695Orientation.signs 10 0x3210329721977293213032107298719321939132))).map Grid.toRows)
private def box14695_15_gram19_run0 : Option (Grid 12) := box14695_15_gram19_run0Rows.map Grid.ofRows
private theorem box14695_15_gram19_run0_eq : (box14695_15_gram11_right.bind (run row14695Orientation.signs 10 0x3210329721977293213032107298719321939132)) = box14695_15_gram19_run0 := by decide +kernel

private theorem box14695_15_gram19_run : box14695_15_gram11_right.bind (run row14695Orientation.signs 10 0x3210329721977293213032107298719321939132) = box14695_15_gram19_run0 :=
  box14695_15_gram19_run0_eq

def box14695_15_gram19 : Tree 12 := .close 10 0x3210329721977293213032107298719321939132
private theorem box14695_15_gram19_checked : box14695_15_gram19.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box14695_15_gram19_run (by decide +kernel)

def box14695_15_gram11 : Tree 12 := .split 1 0x2130 2 9 (-74831993377562) box14695_15_gram12 box14695_15_gram19
private theorem box14695_15_gram11_checked : box14695_15_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box14695_15_gram11_run box14695_15_gram11_left_eq box14695_15_gram11_right_eq box14695_15_gram12_checked box14695_15_gram19_checked

private def box14695_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_15_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320))).map Grid.toRows)
private def box14695_15_gram20_run0 : Option (Grid 12) := box14695_15_gram20_run0Rows.map Grid.ofRows
private theorem box14695_15_gram20_run0_eq : (box14695_15_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320)) = box14695_15_gram20_run0 := by decide +kernel

private theorem box14695_15_gram20_run : box14695_15_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320) = box14695_15_gram20_run0 :=
  box14695_15_gram20_run0_eq

def box14695_15_gram20 : Tree 12 := .close 3 0x324121304320
private theorem box14695_15_gram20_checked : box14695_15_gram20.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box14695_15_gram20_run (by decide +kernel)

def box14695_15_gram10 : Tree 12 := .split 0 0x0 2 3 (82942610052858) box14695_15_gram11 box14695_15_gram20
private theorem box14695_15_gram10_checked : box14695_15_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_15_gram10_run box14695_15_gram10_left_eq box14695_15_gram10_right_eq box14695_15_gram11_checked box14695_15_gram20_checked

def box14695_15_gram0 : Tree 12 := .split 11 0xa584a397a09784a54031a798a6974253438132607230 2 9 (-119787614801521) box14695_15_gram1 box14695_15_gram10
private theorem box14695_15_gram0_checked : box14695_15_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_15_start = true :=
  Tree.checkToFrom_split_eq box14695_15_gram0_run box14695_15_gram0_left_eq box14695_15_gram0_right_eq box14695_15_gram1_checked box14695_15_gram10_checked

def box14695_15 : CoherenceTree 12 := .box box14695_15_gram0

theorem box14695_15_checked : box14695_15.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box14695_15_gram0)
    box14695_15_start_eq box14695_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
