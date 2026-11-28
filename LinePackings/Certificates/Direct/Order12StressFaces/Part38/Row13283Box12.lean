module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box13283_12_start : Option (Grid 12) := box13283_12_startRows.map Grid.ofRows
private theorem box13283_12_start_eq : (some (angleStart row13283Pattern row13283Cuts (208221114021707, 208590549928640))) = box13283_12_start := by decide +kernel

private def box13283_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_start.bind (run row13283Orientation.signs 11 0x21303210506260522130321021303210213064b94285))).map Grid.toRows)
private def box13283_12_gram0_run0 : Option (Grid 12) := box13283_12_gram0_run0Rows.map Grid.ofRows
private theorem box13283_12_gram0_run0_eq : (box13283_12_start.bind (run row13283Orientation.signs 11 0x21303210506260522130321021303210213064b94285)) = box13283_12_gram0_run0 := by decide +kernel

private theorem box13283_12_gram0_run : box13283_12_start.bind (run row13283Orientation.signs 11 0x21303210506260522130321021303210213064b94285) = box13283_12_gram0_run0 :=
  box13283_12_gram0_run0_eq

private def box13283_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram0_run0 0 0 4 5 (117589355706549) false).map Grid.toRows)
private def box13283_12_gram0_left : Option (Grid 12) := box13283_12_gram0_leftRows.map Grid.ofRows
private theorem box13283_12_gram0_left_eq : splitChild? row13283Orientation.signs box13283_12_gram0_run0 0 0 4 5 (117589355706549) false = box13283_12_gram0_left := by decide +kernel

private def box13283_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram0_run0 0 0 4 5 (117589355706549) true).map Grid.toRows)
private def box13283_12_gram0_right : Option (Grid 12) := box13283_12_gram0_rightRows.map Grid.ofRows
private theorem box13283_12_gram0_right_eq : splitChild? row13283Orientation.signs box13283_12_gram0_run0 0 0 4 5 (117589355706549) true = box13283_12_gram0_right := by decide +kernel

private theorem box13283_12_gram1_run : box13283_12_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_12_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_12_gram0_left

private def box13283_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram0_left 0 0 4 6 (-115134239152676) false).map Grid.toRows)
private def box13283_12_gram1_left : Option (Grid 12) := box13283_12_gram1_leftRows.map Grid.ofRows
private theorem box13283_12_gram1_left_eq : splitChild? row13283Orientation.signs box13283_12_gram0_left 0 0 4 6 (-115134239152676) false = box13283_12_gram1_left := by decide +kernel

private def box13283_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram0_left 0 0 4 6 (-115134239152676) true).map Grid.toRows)
private def box13283_12_gram1_right : Option (Grid 12) := box13283_12_gram1_rightRows.map Grid.ofRows
private theorem box13283_12_gram1_right_eq : splitChild? row13283Orientation.signs box13283_12_gram0_left 0 0 4 6 (-115134239152676) true = box13283_12_gram1_right := by decide +kernel

private def box13283_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_12_gram2_run0 : Option (Grid 12) := box13283_12_gram2_run0Rows.map Grid.ofRows
private theorem box13283_12_gram2_run0_eq : (box13283_12_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_12_gram2_run0 := by decide +kernel

private theorem box13283_12_gram2_run : box13283_12_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_12_gram2_run0 :=
  box13283_12_gram2_run0_eq

private def box13283_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram2_run0 0 0 4 5 (72088758595503) false).map Grid.toRows)
private def box13283_12_gram2_left : Option (Grid 12) := box13283_12_gram2_leftRows.map Grid.ofRows
private theorem box13283_12_gram2_left_eq : splitChild? row13283Orientation.signs box13283_12_gram2_run0 0 0 4 5 (72088758595503) false = box13283_12_gram2_left := by decide +kernel

private def box13283_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram2_run0 0 0 4 5 (72088758595503) true).map Grid.toRows)
private def box13283_12_gram2_right : Option (Grid 12) := box13283_12_gram2_rightRows.map Grid.ofRows
private theorem box13283_12_gram2_right_eq : splitChild? row13283Orientation.signs box13283_12_gram2_run0 0 0 4 5 (72088758595503) true = box13283_12_gram2_right := by decide +kernel

private theorem box13283_12_gram3_run : box13283_12_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_12_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_12_gram2_left

private def box13283_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram2_left 0 0 4 6 (-159407277986785) false).map Grid.toRows)
private def box13283_12_gram3_left : Option (Grid 12) := box13283_12_gram3_leftRows.map Grid.ofRows
private theorem box13283_12_gram3_left_eq : splitChild? row13283Orientation.signs box13283_12_gram2_left 0 0 4 6 (-159407277986785) false = box13283_12_gram3_left := by decide +kernel

private def box13283_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram2_left 0 0 4 6 (-159407277986785) true).map Grid.toRows)
private def box13283_12_gram3_right : Option (Grid 12) := box13283_12_gram3_rightRows.map Grid.ofRows
private theorem box13283_12_gram3_right_eq : splitChild? row13283Orientation.signs box13283_12_gram2_left 0 0 4 6 (-159407277986785) true = box13283_12_gram3_right := by decide +kernel

private def box13283_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram3_left.bind (run row13283Orientation.signs 24 0x321032988265869421948492934242802130428582658694328484924371403191ba43a7b1a774b64265ba64a9648654))).map Grid.toRows)
private def box13283_12_gram4_run0 : Option (Grid 12) := box13283_12_gram4_run0Rows.map Grid.ofRows
private theorem box13283_12_gram4_run0_eq : (box13283_12_gram3_left.bind (run row13283Orientation.signs 24 0x321032988265869421948492934242802130428582658694328484924371403191ba43a7b1a774b64265ba64a9648654)) = box13283_12_gram4_run0 := by decide +kernel

private theorem box13283_12_gram4_run : box13283_12_gram3_left.bind (run row13283Orientation.signs 24 0x321032988265869421948492934242802130428582658694328484924371403191ba43a7b1a774b64265ba64a9648654) = box13283_12_gram4_run0 :=
  box13283_12_gram4_run0_eq

def box13283_12_gram4 : Tree 12 := .close 24 0x321032988265869421948492934242802130428582658694328484924371403191ba43a7b1a774b64265ba64a9648654
private theorem box13283_12_gram4_checked : box13283_12_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_12_gram4_run (by decide +kernel)

private theorem box13283_12_gram5_run : box13283_12_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_12_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_12_gram3_right

private def box13283_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram3_right 0 0 4 5 (49338460039980) false).map Grid.toRows)
private def box13283_12_gram5_left : Option (Grid 12) := box13283_12_gram5_leftRows.map Grid.ofRows
private theorem box13283_12_gram5_left_eq : splitChild? row13283Orientation.signs box13283_12_gram3_right 0 0 4 5 (49338460039980) false = box13283_12_gram5_left := by decide +kernel

private def box13283_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram3_right 0 0 4 5 (49338460039980) true).map Grid.toRows)
private def box13283_12_gram5_right : Option (Grid 12) := box13283_12_gram5_rightRows.map Grid.ofRows
private theorem box13283_12_gram5_right_eq : splitChild? row13283Orientation.signs box13283_12_gram3_right 0 0 4 5 (49338460039980) true = box13283_12_gram5_right := by decide +kernel

private theorem box13283_12_gram6_run : box13283_12_gram5_left.bind (run row13283Orientation.signs 0 0x0) = box13283_12_gram5_left :=
  run_from_zero row13283Orientation.signs 0 box13283_12_gram5_left

private def box13283_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram5_left 0 0 4 6 (-137270758569731) false).map Grid.toRows)
private def box13283_12_gram6_left : Option (Grid 12) := box13283_12_gram6_leftRows.map Grid.ofRows
private theorem box13283_12_gram6_left_eq : splitChild? row13283Orientation.signs box13283_12_gram5_left 0 0 4 6 (-137270758569731) false = box13283_12_gram6_left := by decide +kernel

private def box13283_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram5_left 0 0 4 6 (-137270758569731) true).map Grid.toRows)
private def box13283_12_gram6_right : Option (Grid 12) := box13283_12_gram6_rightRows.map Grid.ofRows
private theorem box13283_12_gram6_right_eq : splitChild? row13283Orientation.signs box13283_12_gram5_left 0 0 4 6 (-137270758569731) true = box13283_12_gram6_right := by decide +kernel

private def box13283_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram6_left.bind (run row13283Orientation.signs 30 0x10434382408284324310321042a621a682658694a2948492408240314280431061b461948492408291bab1a742a6ba968496a2964265ba94a9648654))).map Grid.toRows)
private def box13283_12_gram7_run0 : Option (Grid 12) := box13283_12_gram7_run0Rows.map Grid.ofRows
private theorem box13283_12_gram7_run0_eq : (box13283_12_gram6_left.bind (run row13283Orientation.signs 30 0x10434382408284324310321042a621a682658694a2948492408240314280431061b461948492408291bab1a742a6ba968496a2964265ba94a9648654)) = box13283_12_gram7_run0 := by decide +kernel

private theorem box13283_12_gram7_run : box13283_12_gram6_left.bind (run row13283Orientation.signs 30 0x10434382408284324310321042a621a682658694a2948492408240314280431061b461948492408291bab1a742a6ba968496a2964265ba94a9648654) = box13283_12_gram7_run0 :=
  box13283_12_gram7_run0_eq

def box13283_12_gram7 : Tree 12 := .close 30 0x10434382408284324310321042a621a682658694a2948492408240314280431061b461948492408291bab1a742a6ba968496a2964265ba94a9648654
private theorem box13283_12_gram7_checked : box13283_12_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_12_gram7_run (by decide +kernel)

private def box13283_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram6_right.bind (run row13283Orientation.signs 1 0x8496))).map Grid.toRows)
private def box13283_12_gram8_run0 : Option (Grid 12) := box13283_12_gram8_run0Rows.map Grid.ofRows
private theorem box13283_12_gram8_run0_eq : (box13283_12_gram6_right.bind (run row13283Orientation.signs 1 0x8496)) = box13283_12_gram8_run0 := by decide +kernel

private theorem box13283_12_gram8_run : box13283_12_gram6_right.bind (run row13283Orientation.signs 1 0x8496) = box13283_12_gram8_run0 :=
  box13283_12_gram8_run0_eq

private def box13283_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram8_run0 0 0 4 5 (37963310762219) false).map Grid.toRows)
private def box13283_12_gram8_left : Option (Grid 12) := box13283_12_gram8_leftRows.map Grid.ofRows
private theorem box13283_12_gram8_left_eq : splitChild? row13283Orientation.signs box13283_12_gram8_run0 0 0 4 5 (37963310762219) false = box13283_12_gram8_left := by decide +kernel

private def box13283_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram8_run0 0 0 4 5 (37963310762219) true).map Grid.toRows)
private def box13283_12_gram8_right : Option (Grid 12) := box13283_12_gram8_rightRows.map Grid.ofRows
private theorem box13283_12_gram8_right_eq : splitChild? row13283Orientation.signs box13283_12_gram8_run0 0 0 4 5 (37963310762219) true = box13283_12_gram8_right := by decide +kernel

private def box13283_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram8_left.bind (run row13283Orientation.signs 8 0x80658694865460525042428084204265))).map Grid.toRows)
private def box13283_12_gram9_run0 : Option (Grid 12) := box13283_12_gram9_run0Rows.map Grid.ofRows
private theorem box13283_12_gram9_run0_eq : (box13283_12_gram8_left.bind (run row13283Orientation.signs 8 0x80658694865460525042428084204265)) = box13283_12_gram9_run0 := by decide +kernel

private theorem box13283_12_gram9_run : box13283_12_gram8_left.bind (run row13283Orientation.signs 8 0x80658694865460525042428084204265) = box13283_12_gram9_run0 :=
  box13283_12_gram9_run0_eq

def box13283_12_gram9 : Tree 12 := .close 8 0x80658694865460525042428084204265
private theorem box13283_12_gram9_checked : box13283_12_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box13283_12_gram9_run (by decide +kernel)

private def box13283_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram8_right.bind (run row13283Orientation.signs 8 0x84966485869486548492842042654285))).map Grid.toRows)
private def box13283_12_gram10_run0 : Option (Grid 12) := box13283_12_gram10_run0Rows.map Grid.ofRows
private theorem box13283_12_gram10_run0_eq : (box13283_12_gram8_right.bind (run row13283Orientation.signs 8 0x84966485869486548492842042654285)) = box13283_12_gram10_run0 := by decide +kernel

private theorem box13283_12_gram10_run : box13283_12_gram8_right.bind (run row13283Orientation.signs 8 0x84966485869486548492842042654285) = box13283_12_gram10_run0 :=
  box13283_12_gram10_run0_eq

def box13283_12_gram10 : Tree 12 := .close 8 0x84966485869486548492842042654285
private theorem box13283_12_gram10_checked : box13283_12_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram10_run (by decide +kernel)

def box13283_12_gram8 : Tree 12 := .split 1 0x8496 4 5 (37963310762219) box13283_12_gram9 box13283_12_gram10
private theorem box13283_12_gram8_checked : box13283_12_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box13283_12_gram8_run box13283_12_gram8_left_eq box13283_12_gram8_right_eq box13283_12_gram9_checked box13283_12_gram10_checked

def box13283_12_gram6 : Tree 12 := .split 0 0x0 4 6 (-137270758569731) box13283_12_gram7 box13283_12_gram8
private theorem box13283_12_gram6_checked : box13283_12_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram6_run box13283_12_gram6_left_eq box13283_12_gram6_right_eq box13283_12_gram7_checked box13283_12_gram8_checked

private def box13283_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654))).map Grid.toRows)
private def box13283_12_gram11_run0 : Option (Grid 12) := box13283_12_gram11_run0Rows.map Grid.ofRows
private theorem box13283_12_gram11_run0_eq : (box13283_12_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654)) = box13283_12_gram11_run0 := by decide +kernel

private theorem box13283_12_gram11_run : box13283_12_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654) = box13283_12_gram11_run0 :=
  box13283_12_gram11_run0_eq

private def box13283_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram11_run0 0 0 4 6 (-137270758569731) false).map Grid.toRows)
private def box13283_12_gram11_left : Option (Grid 12) := box13283_12_gram11_leftRows.map Grid.ofRows
private theorem box13283_12_gram11_left_eq : splitChild? row13283Orientation.signs box13283_12_gram11_run0 0 0 4 6 (-137270758569731) false = box13283_12_gram11_left := by decide +kernel

private def box13283_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram11_run0 0 0 4 6 (-137270758569731) true).map Grid.toRows)
private def box13283_12_gram11_right : Option (Grid 12) := box13283_12_gram11_rightRows.map Grid.ofRows
private theorem box13283_12_gram11_right_eq : splitChild? row13283Orientation.signs box13283_12_gram11_run0 0 0 4 6 (-137270758569731) true = box13283_12_gram11_right := by decide +kernel

private def box13283_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram11_left.bind (run row13283Orientation.signs 19 0x312021a661b461943284a25484924371428091bab1a774b642a6ba968496a295426595a4a964))).map Grid.toRows)
private def box13283_12_gram12_run0 : Option (Grid 12) := box13283_12_gram12_run0Rows.map Grid.ofRows
private theorem box13283_12_gram12_run0_eq : (box13283_12_gram11_left.bind (run row13283Orientation.signs 19 0x312021a661b461943284a25484924371428091bab1a774b642a6ba968496a295426595a4a964)) = box13283_12_gram12_run0 := by decide +kernel

private theorem box13283_12_gram12_run : box13283_12_gram11_left.bind (run row13283Orientation.signs 19 0x312021a661b461943284a25484924371428091bab1a774b642a6ba968496a295426595a4a964) = box13283_12_gram12_run0 :=
  box13283_12_gram12_run0_eq

def box13283_12_gram12 : Tree 12 := .close 19 0x312021a661b461943284a25484924371428091bab1a774b642a6ba968496a295426595a4a964
private theorem box13283_12_gram12_checked : box13283_12_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box13283_12_gram12_run (by decide +kernel)

private def box13283_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram11_right.bind (run row13283Orientation.signs 16 0x91529542914251424280213042a6a2943284849240314280431040828496a964))).map Grid.toRows)
private def box13283_12_gram13_run0 : Option (Grid 12) := box13283_12_gram13_run0Rows.map Grid.ofRows
private theorem box13283_12_gram13_run0_eq : (box13283_12_gram11_right.bind (run row13283Orientation.signs 16 0x91529542914251424280213042a6a2943284849240314280431040828496a964)) = box13283_12_gram13_run0 := by decide +kernel

private theorem box13283_12_gram13_run : box13283_12_gram11_right.bind (run row13283Orientation.signs 16 0x91529542914251424280213042a6a2943284849240314280431040828496a964) = box13283_12_gram13_run0 :=
  box13283_12_gram13_run0_eq

def box13283_12_gram13 : Tree 12 := .close 16 0x91529542914251424280213042a6a2943284849240314280431040828496a964
private theorem box13283_12_gram13_checked : box13283_12_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram13_run (by decide +kernel)

def box13283_12_gram11 : Tree 12 := .split 3 0x428542658654 4 6 (-137270758569731) box13283_12_gram12 box13283_12_gram13
private theorem box13283_12_gram11_checked : box13283_12_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_12_gram11_run box13283_12_gram11_left_eq box13283_12_gram11_right_eq box13283_12_gram12_checked box13283_12_gram13_checked

def box13283_12_gram5 : Tree 12 := .split 0 0x0 4 5 (49338460039980) box13283_12_gram6 box13283_12_gram11
private theorem box13283_12_gram5_checked : box13283_12_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_12_gram5_run box13283_12_gram5_left_eq box13283_12_gram5_right_eq box13283_12_gram6_checked box13283_12_gram11_checked

def box13283_12_gram3 : Tree 12 := .split 0 0x0 4 6 (-159407277986785) box13283_12_gram4 box13283_12_gram5
private theorem box13283_12_gram3_checked : box13283_12_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram3_run box13283_12_gram3_left_eq box13283_12_gram3_right_eq box13283_12_gram4_checked box13283_12_gram5_checked

private def box13283_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram2_right.bind (run row13283Orientation.signs 13 0x32102194328491848492428043104082849664a5428542658654))).map Grid.toRows)
private def box13283_12_gram14_run0 : Option (Grid 12) := box13283_12_gram14_run0Rows.map Grid.ofRows
private theorem box13283_12_gram14_run0_eq : (box13283_12_gram2_right.bind (run row13283Orientation.signs 13 0x32102194328491848492428043104082849664a5428542658654)) = box13283_12_gram14_run0 := by decide +kernel

private theorem box13283_12_gram14_run : box13283_12_gram2_right.bind (run row13283Orientation.signs 13 0x32102194328491848492428043104082849664a5428542658654) = box13283_12_gram14_run0 :=
  box13283_12_gram14_run0_eq

def box13283_12_gram14 : Tree 12 := .close 13 0x32102194328491848492428043104082849664a5428542658654
private theorem box13283_12_gram14_checked : box13283_12_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram14_run (by decide +kernel)

def box13283_12_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (72088758595503) box13283_12_gram3 box13283_12_gram14
private theorem box13283_12_gram2_checked : box13283_12_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram2_run box13283_12_gram2_left_eq box13283_12_gram2_right_eq box13283_12_gram3_checked box13283_12_gram14_checked

private def box13283_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram1_right.bind (run row13283Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box13283_12_gram15_run0 : Option (Grid 12) := box13283_12_gram15_run0Rows.map Grid.ofRows
private theorem box13283_12_gram15_run0_eq : (box13283_12_gram1_right.bind (run row13283Orientation.signs 1 0x61a4)) = box13283_12_gram15_run0 := by decide +kernel

private theorem box13283_12_gram15_run : box13283_12_gram1_right.bind (run row13283Orientation.signs 1 0x61a4) = box13283_12_gram15_run0 :=
  box13283_12_gram15_run0_eq

private def box13283_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram15_run0 0 0 4 5 (72088758595503) false).map Grid.toRows)
private def box13283_12_gram15_left : Option (Grid 12) := box13283_12_gram15_leftRows.map Grid.ofRows
private theorem box13283_12_gram15_left_eq : splitChild? row13283Orientation.signs box13283_12_gram15_run0 0 0 4 5 (72088758595503) false = box13283_12_gram15_left := by decide +kernel

private def box13283_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram15_run0 0 0 4 5 (72088758595503) true).map Grid.toRows)
private def box13283_12_gram15_right : Option (Grid 12) := box13283_12_gram15_rightRows.map Grid.ofRows
private theorem box13283_12_gram15_right_eq : splitChild? row13283Orientation.signs box13283_12_gram15_run0 0 0 4 5 (72088758595503) true = box13283_12_gram15_right := by decide +kernel

private theorem box13283_12_gram16_run : box13283_12_gram15_left.bind (run row13283Orientation.signs 0 0x0) = box13283_12_gram15_left :=
  run_from_zero row13283Orientation.signs 0 box13283_12_gram15_left

private def box13283_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram15_left 0 0 4 6 (-70861200318567) false).map Grid.toRows)
private def box13283_12_gram16_left : Option (Grid 12) := box13283_12_gram16_leftRows.map Grid.ofRows
private theorem box13283_12_gram16_left_eq : splitChild? row13283Orientation.signs box13283_12_gram15_left 0 0 4 6 (-70861200318567) false = box13283_12_gram16_left := by decide +kernel

private def box13283_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram15_left 0 0 4 6 (-70861200318567) true).map Grid.toRows)
private def box13283_12_gram16_right : Option (Grid 12) := box13283_12_gram16_rightRows.map Grid.ofRows
private theorem box13283_12_gram16_right_eq : splitChild? row13283Orientation.signs box13283_12_gram15_left 0 0 4 6 (-70861200318567) true = box13283_12_gram16_right := by decide +kernel

private def box13283_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram16_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_12_gram17_run0 : Option (Grid 12) := box13283_12_gram17_run0Rows.map Grid.ofRows
private theorem box13283_12_gram17_run0_eq : (box13283_12_gram16_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_12_gram17_run0 := by decide +kernel

private theorem box13283_12_gram17_run : box13283_12_gram16_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_12_gram17_run0 :=
  box13283_12_gram17_run0_eq

private def box13283_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram17_run0 0 0 4 5 (49338460039980) false).map Grid.toRows)
private def box13283_12_gram17_left : Option (Grid 12) := box13283_12_gram17_leftRows.map Grid.ofRows
private theorem box13283_12_gram17_left_eq : splitChild? row13283Orientation.signs box13283_12_gram17_run0 0 0 4 5 (49338460039980) false = box13283_12_gram17_left := by decide +kernel

private def box13283_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram17_run0 0 0 4 5 (49338460039980) true).map Grid.toRows)
private def box13283_12_gram17_right : Option (Grid 12) := box13283_12_gram17_rightRows.map Grid.ofRows
private theorem box13283_12_gram17_right_eq : splitChild? row13283Orientation.signs box13283_12_gram17_run0 0 0 4 5 (49338460039980) true = box13283_12_gram17_right := by decide +kernel

private def box13283_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram17_left.bind (run row13283Orientation.signs 3 0x4052426595a4))).map Grid.toRows)
private def box13283_12_gram18_run0 : Option (Grid 12) := box13283_12_gram18_run0Rows.map Grid.ofRows
private theorem box13283_12_gram18_run0_eq : (box13283_12_gram17_left.bind (run row13283Orientation.signs 3 0x4052426595a4)) = box13283_12_gram18_run0 := by decide +kernel

private theorem box13283_12_gram18_run : box13283_12_gram17_left.bind (run row13283Orientation.signs 3 0x4052426595a4) = box13283_12_gram18_run0 :=
  box13283_12_gram18_run0_eq

private def box13283_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram18_run0 0 0 4 6 (-92997719735622) false).map Grid.toRows)
private def box13283_12_gram18_left : Option (Grid 12) := box13283_12_gram18_leftRows.map Grid.ofRows
private theorem box13283_12_gram18_left_eq : splitChild? row13283Orientation.signs box13283_12_gram18_run0 0 0 4 6 (-92997719735622) false = box13283_12_gram18_left := by decide +kernel

private def box13283_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram18_run0 0 0 4 6 (-92997719735622) true).map Grid.toRows)
private def box13283_12_gram18_right : Option (Grid 12) := box13283_12_gram18_rightRows.map Grid.ofRows
private theorem box13283_12_gram18_right_eq : splitChild? row13283Orientation.signs box13283_12_gram18_run0 0 0 4 6 (-92997719735622) true = box13283_12_gram18_right := by decide +kernel

private def box13283_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram18_left.bind (run row13283Orientation.signs 17 0x403143a5516450424031a59695a4619491a6a596619491a6615451424265a9649564))).map Grid.toRows)
private def box13283_12_gram19_run0 : Option (Grid 12) := box13283_12_gram19_run0Rows.map Grid.ofRows
private theorem box13283_12_gram19_run0_eq : (box13283_12_gram18_left.bind (run row13283Orientation.signs 17 0x403143a5516450424031a59695a4619491a6a596619491a6615451424265a9649564)) = box13283_12_gram19_run0 := by decide +kernel

private theorem box13283_12_gram19_run : box13283_12_gram18_left.bind (run row13283Orientation.signs 17 0x403143a5516450424031a59695a4619491a6a596619491a6615451424265a9649564) = box13283_12_gram19_run0 :=
  box13283_12_gram19_run0_eq

private def box13283_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram19_run0 0 0 4 5 (37963310762219) false).map Grid.toRows)
private def box13283_12_gram19_left : Option (Grid 12) := box13283_12_gram19_leftRows.map Grid.ofRows
private theorem box13283_12_gram19_left_eq : splitChild? row13283Orientation.signs box13283_12_gram19_run0 0 0 4 5 (37963310762219) false = box13283_12_gram19_left := by decide +kernel

private def box13283_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram19_run0 0 0 4 5 (37963310762219) true).map Grid.toRows)
private def box13283_12_gram19_right : Option (Grid 12) := box13283_12_gram19_rightRows.map Grid.ofRows
private theorem box13283_12_gram19_right_eq : splitChild? row13283Orientation.signs box13283_12_gram19_run0 0 0 4 5 (37963310762219) true = box13283_12_gram19_right := by decide +kernel

private def box13283_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram19_left.bind (run row13283Orientation.signs 31 0x4098849640a5a08590859065806595a48694a8548654a054a8929062605240525042a041904140314321213084203210a896849642658654a25421544052))).map Grid.toRows)
private def box13283_12_gram20_run0 : Option (Grid 12) := box13283_12_gram20_run0Rows.map Grid.ofRows
private theorem box13283_12_gram20_run0_eq : (box13283_12_gram19_left.bind (run row13283Orientation.signs 31 0x4098849640a5a08590859065806595a48694a8548654a054a8929062605240525042a041904140314321213084203210a896849642658654a25421544052)) = box13283_12_gram20_run0 := by decide +kernel

private theorem box13283_12_gram20_run : box13283_12_gram19_left.bind (run row13283Orientation.signs 31 0x4098849640a5a08590859065806595a48694a8548654a054a8929062605240525042a041904140314321213084203210a896849642658654a25421544052) = box13283_12_gram20_run0 :=
  box13283_12_gram20_run0_eq

def box13283_12_gram20 : Tree 12 := .close 31 0x4098849640a5a08590859065806595a48694a8548654a054a8929062605240525042a041904140314321213084203210a896849642658654a25421544052
private theorem box13283_12_gram20_checked : box13283_12_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box13283_12_gram20_run (by decide +kernel)

private def box13283_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram19_right.bind (run row13283Orientation.signs 32 0x509890a6a085908560859065806595a4a8548654a054a8929062605240525042a04140314321845021303210a896a5964265216595a4956451648654a254615451425042))).map Grid.toRows)
private def box13283_12_gram21_run0 : Option (Grid 12) := box13283_12_gram21_run0Rows.map Grid.ofRows
private theorem box13283_12_gram21_run0_eq : (box13283_12_gram19_right.bind (run row13283Orientation.signs 32 0x509890a6a085908560859065806595a4a8548654a054a8929062605240525042a04140314321845021303210a896a5964265216595a4956451648654a254615451425042)) = box13283_12_gram21_run0 := by decide +kernel

private def box13283_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram21_run0.bind (run row13283Orientation.signs 2 0x509890a6))).map Grid.toRows)
private def box13283_12_gram21_run32 : Option (Grid 12) := box13283_12_gram21_run32Rows.map Grid.ofRows
private theorem box13283_12_gram21_run32_eq : (box13283_12_gram21_run0.bind (run row13283Orientation.signs 2 0x509890a6)) = box13283_12_gram21_run32 := by decide +kernel

private theorem box13283_12_gram21_run : box13283_12_gram19_right.bind (run row13283Orientation.signs 34 0x509890a6a085908560859065806595a4a8548654a054a8929062605240525042a04140314321845021303210a896a5964265216595a4956451648654a254615451425042) = box13283_12_gram21_run32 :=
  run_from_eq row13283Orientation.signs 32 2 0x509890a6a085908560859065806595a4a8548654a054a8929062605240525042a04140314321845021303210a896a5964265216595a4956451648654a254615451425042 box13283_12_gram21_run0_eq (box13283_12_gram21_run32_eq)

def box13283_12_gram21 : Tree 12 := .close 34 0x509890a6a085908560859065806595a4a8548654a054a8929062605240525042a04140314321845021303210a896a5964265216595a4956451648654a254615451425042
private theorem box13283_12_gram21_checked : box13283_12_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram21_run (by decide +kernel)

def box13283_12_gram19 : Tree 12 := .split 17 0x403143a5516450424031a59695a4619491a6a596619491a6615451424265a9649564 4 5 (37963310762219) box13283_12_gram20 box13283_12_gram21
private theorem box13283_12_gram19_checked : box13283_12_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram19_run box13283_12_gram19_left_eq box13283_12_gram19_right_eq box13283_12_gram20_checked box13283_12_gram21_checked

private def box13283_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram18_right.bind (run row13283Orientation.signs 16 0x5420509890656054906260525042904140314310915440525142504242659564))).map Grid.toRows)
private def box13283_12_gram22_run0 : Option (Grid 12) := box13283_12_gram22_run0Rows.map Grid.ofRows
private theorem box13283_12_gram22_run0_eq : (box13283_12_gram18_right.bind (run row13283Orientation.signs 16 0x5420509890656054906260525042904140314310915440525142504242659564)) = box13283_12_gram22_run0 := by decide +kernel

private theorem box13283_12_gram22_run : box13283_12_gram18_right.bind (run row13283Orientation.signs 16 0x5420509890656054906260525042904140314310915440525142504242659564) = box13283_12_gram22_run0 :=
  box13283_12_gram22_run0_eq

def box13283_12_gram22 : Tree 12 := .close 16 0x5420509890656054906260525042904140314310915440525142504242659564
private theorem box13283_12_gram22_checked : box13283_12_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram22_run (by decide +kernel)

def box13283_12_gram18 : Tree 12 := .split 3 0x4052426595a4 4 6 (-92997719735622) box13283_12_gram19 box13283_12_gram22
private theorem box13283_12_gram18_checked : box13283_12_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram18_run box13283_12_gram18_left_eq box13283_12_gram18_right_eq box13283_12_gram19_checked box13283_12_gram22_checked

private def box13283_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram17_right.bind (run row13283Orientation.signs 6 0x4031a89643a5428551a48654))).map Grid.toRows)
private def box13283_12_gram23_run0 : Option (Grid 12) := box13283_12_gram23_run0Rows.map Grid.ofRows
private theorem box13283_12_gram23_run0_eq : (box13283_12_gram17_right.bind (run row13283Orientation.signs 6 0x4031a89643a5428551a48654)) = box13283_12_gram23_run0 := by decide +kernel

private theorem box13283_12_gram23_run : box13283_12_gram17_right.bind (run row13283Orientation.signs 6 0x4031a89643a5428551a48654) = box13283_12_gram23_run0 :=
  box13283_12_gram23_run0_eq

private def box13283_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram23_run0 0 0 4 6 (-92997719735622) false).map Grid.toRows)
private def box13283_12_gram23_left : Option (Grid 12) := box13283_12_gram23_leftRows.map Grid.ofRows
private theorem box13283_12_gram23_left_eq : splitChild? row13283Orientation.signs box13283_12_gram23_run0 0 0 4 6 (-92997719735622) false = box13283_12_gram23_left := by decide +kernel

private def box13283_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram23_run0 0 0 4 6 (-92997719735622) true).map Grid.toRows)
private def box13283_12_gram23_right : Option (Grid 12) := box13283_12_gram23_rightRows.map Grid.ofRows
private theorem box13283_12_gram23_right_eq : splitChild? row13283Orientation.signs box13283_12_gram23_run0 0 0 4 6 (-92997719735622) true = box13283_12_gram23_right := by decide +kernel

private def box13283_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram23_left.bind (run row13283Orientation.signs 1 0x4265))).map Grid.toRows)
private def box13283_12_gram24_run0 : Option (Grid 12) := box13283_12_gram24_run0Rows.map Grid.ofRows
private theorem box13283_12_gram24_run0_eq : (box13283_12_gram23_left.bind (run row13283Orientation.signs 1 0x4265)) = box13283_12_gram24_run0 := by decide +kernel

private theorem box13283_12_gram24_run : box13283_12_gram23_left.bind (run row13283Orientation.signs 1 0x4265) = box13283_12_gram24_run0 :=
  box13283_12_gram24_run0_eq

private def box13283_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram24_run0 0 0 4 5 (60713609317741) false).map Grid.toRows)
private def box13283_12_gram24_left : Option (Grid 12) := box13283_12_gram24_leftRows.map Grid.ofRows
private theorem box13283_12_gram24_left_eq : splitChild? row13283Orientation.signs box13283_12_gram24_run0 0 0 4 5 (60713609317741) false = box13283_12_gram24_left := by decide +kernel

private def box13283_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram24_run0 0 0 4 5 (60713609317741) true).map Grid.toRows)
private def box13283_12_gram24_right : Option (Grid 12) := box13283_12_gram24_rightRows.map Grid.ofRows
private theorem box13283_12_gram24_right_eq : splitChild? row13283Orientation.signs box13283_12_gram24_run0 0 0 4 5 (60713609317741) true = box13283_12_gram24_right := by decide +kernel

private def box13283_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram24_left.bind (run row13283Orientation.signs 18 0x65205098608590659564865490626052504290414031432121303210426595a421545142))).map Grid.toRows)
private def box13283_12_gram25_run0 : Option (Grid 12) := box13283_12_gram25_run0Rows.map Grid.ofRows
private theorem box13283_12_gram25_run0_eq : (box13283_12_gram24_left.bind (run row13283Orientation.signs 18 0x65205098608590659564865490626052504290414031432121303210426595a421545142)) = box13283_12_gram25_run0 := by decide +kernel

private theorem box13283_12_gram25_run : box13283_12_gram24_left.bind (run row13283Orientation.signs 18 0x65205098608590659564865490626052504290414031432121303210426595a421545142) = box13283_12_gram25_run0 :=
  box13283_12_gram25_run0_eq

def box13283_12_gram25 : Tree 12 := .close 18 0x65205098608590659564865490626052504290414031432121303210426595a421545142
private theorem box13283_12_gram25_checked : box13283_12_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box13283_12_gram25_run (by decide +kernel)

private def box13283_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram24_right.bind (run row13283Orientation.signs 15 0x82608620608580658694865460525042403142808420849643a542658654))).map Grid.toRows)
private def box13283_12_gram26_run0 : Option (Grid 12) := box13283_12_gram26_run0Rows.map Grid.ofRows
private theorem box13283_12_gram26_run0_eq : (box13283_12_gram24_right.bind (run row13283Orientation.signs 15 0x82608620608580658694865460525042403142808420849643a542658654)) = box13283_12_gram26_run0 := by decide +kernel

private theorem box13283_12_gram26_run : box13283_12_gram24_right.bind (run row13283Orientation.signs 15 0x82608620608580658694865460525042403142808420849643a542658654) = box13283_12_gram26_run0 :=
  box13283_12_gram26_run0_eq

def box13283_12_gram26 : Tree 12 := .close 15 0x82608620608580658694865460525042403142808420849643a542658654
private theorem box13283_12_gram26_checked : box13283_12_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram26_run (by decide +kernel)

def box13283_12_gram24 : Tree 12 := .split 1 0x4265 4 5 (60713609317741) box13283_12_gram25 box13283_12_gram26
private theorem box13283_12_gram24_checked : box13283_12_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram24_run box13283_12_gram24_left_eq box13283_12_gram24_right_eq box13283_12_gram25_checked box13283_12_gram26_checked

private def box13283_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram23_right.bind (run row13283Orientation.signs 32 0x40969086908560859065806586946054906286526052504284324251904182314031432121308120321091a681a52165619491546152514221303210a59695642154405251428465426595a4a964))).map Grid.toRows)
private def box13283_12_gram27_run0 : Option (Grid 12) := box13283_12_gram27_run0Rows.map Grid.ofRows
private theorem box13283_12_gram27_run0_eq : (box13283_12_gram23_right.bind (run row13283Orientation.signs 32 0x40969086908560859065806586946054906286526052504284324251904182314031432121308120321091a681a52165619491546152514221303210a59695642154405251428465426595a4a964)) = box13283_12_gram27_run0 := by decide +kernel

private def box13283_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram27_run0.bind (run row13283Orientation.signs 7 0x4096908690856085906580658694))).map Grid.toRows)
private def box13283_12_gram27_run32 : Option (Grid 12) := box13283_12_gram27_run32Rows.map Grid.ofRows
private theorem box13283_12_gram27_run32_eq : (box13283_12_gram27_run0.bind (run row13283Orientation.signs 7 0x4096908690856085906580658694)) = box13283_12_gram27_run32 := by decide +kernel

private theorem box13283_12_gram27_run : box13283_12_gram23_right.bind (run row13283Orientation.signs 39 0x40969086908560859065806586946054906286526052504284324251904182314031432121308120321091a681a52165619491546152514221303210a59695642154405251428465426595a4a964) = box13283_12_gram27_run32 :=
  run_from_eq row13283Orientation.signs 32 7 0x40969086908560859065806586946054906286526052504284324251904182314031432121308120321091a681a52165619491546152514221303210a59695642154405251428465426595a4a964 box13283_12_gram27_run0_eq (box13283_12_gram27_run32_eq)

def box13283_12_gram27 : Tree 12 := .close 39 0x40969086908560859065806586946054906286526052504284324251904182314031432121308120321091a681a52165619491546152514221303210a59695642154405251428465426595a4a964
private theorem box13283_12_gram27_checked : box13283_12_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram27_run (by decide +kernel)

def box13283_12_gram23 : Tree 12 := .split 6 0x4031a89643a5428551a48654 4 6 (-92997719735622) box13283_12_gram24 box13283_12_gram27
private theorem box13283_12_gram23_checked : box13283_12_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box13283_12_gram23_run box13283_12_gram23_left_eq box13283_12_gram23_right_eq box13283_12_gram24_checked box13283_12_gram27_checked

def box13283_12_gram17 : Tree 12 := .split 1 0xa964 4 5 (49338460039980) box13283_12_gram18 box13283_12_gram23
private theorem box13283_12_gram17_checked : box13283_12_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram17_run box13283_12_gram17_left_eq box13283_12_gram17_right_eq box13283_12_gram18_checked box13283_12_gram23_checked

private def box13283_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram16_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964))).map Grid.toRows)
private def box13283_12_gram28_run0 : Option (Grid 12) := box13283_12_gram28_run0Rows.map Grid.ofRows
private theorem box13283_12_gram28_run0_eq : (box13283_12_gram16_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964)) = box13283_12_gram28_run0 := by decide +kernel

private theorem box13283_12_gram28_run : box13283_12_gram16_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964) = box13283_12_gram28_run0 :=
  box13283_12_gram28_run0_eq

def box13283_12_gram28 : Tree 12 := .close 5 0xa96464a9a96464a9a964
private theorem box13283_12_gram28_checked : box13283_12_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram28_run (by decide +kernel)

def box13283_12_gram16 : Tree 12 := .split 0 0x0 4 6 (-70861200318567) box13283_12_gram17 box13283_12_gram28
private theorem box13283_12_gram16_checked : box13283_12_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram16_run box13283_12_gram16_left_eq box13283_12_gram16_right_eq box13283_12_gram17_checked box13283_12_gram28_checked

private def box13283_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4))).map Grid.toRows)
private def box13283_12_gram29_run0 : Option (Grid 12) := box13283_12_gram29_run0Rows.map Grid.ofRows
private theorem box13283_12_gram29_run0_eq : (box13283_12_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4)) = box13283_12_gram29_run0 := by decide +kernel

private theorem box13283_12_gram29_run : box13283_12_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4) = box13283_12_gram29_run0 :=
  box13283_12_gram29_run0_eq

private def box13283_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram29_run0 0 0 4 6 (-70861200318567) false).map Grid.toRows)
private def box13283_12_gram29_left : Option (Grid 12) := box13283_12_gram29_leftRows.map Grid.ofRows
private theorem box13283_12_gram29_left_eq : splitChild? row13283Orientation.signs box13283_12_gram29_run0 0 0 4 6 (-70861200318567) false = box13283_12_gram29_left := by decide +kernel

private def box13283_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram29_run0 0 0 4 6 (-70861200318567) true).map Grid.toRows)
private def box13283_12_gram29_right : Option (Grid 12) := box13283_12_gram29_rightRows.map Grid.ofRows
private theorem box13283_12_gram29_right_eq : splitChild? row13283Orientation.signs box13283_12_gram29_run0 0 0 4 6 (-70861200318567) true = box13283_12_gram29_right := by decide +kernel

private def box13283_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram29_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_12_gram30_run0 : Option (Grid 12) := box13283_12_gram30_run0Rows.map Grid.ofRows
private theorem box13283_12_gram30_run0_eq : (box13283_12_gram29_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_12_gram30_run0 := by decide +kernel

private theorem box13283_12_gram30_run : box13283_12_gram29_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_12_gram30_run0 :=
  box13283_12_gram30_run0_eq

private def box13283_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram30_run0 0 0 4 5 (94839057151026) false).map Grid.toRows)
private def box13283_12_gram30_left : Option (Grid 12) := box13283_12_gram30_leftRows.map Grid.ofRows
private theorem box13283_12_gram30_left_eq : splitChild? row13283Orientation.signs box13283_12_gram30_run0 0 0 4 5 (94839057151026) false = box13283_12_gram30_left := by decide +kernel

private def box13283_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram30_run0 0 0 4 5 (94839057151026) true).map Grid.toRows)
private def box13283_12_gram30_right : Option (Grid 12) := box13283_12_gram30_rightRows.map Grid.ofRows
private theorem box13283_12_gram30_right_eq : splitChild? row13283Orientation.signs box13283_12_gram30_run0 0 0 4 5 (94839057151026) true = box13283_12_gram30_right := by decide +kernel

private theorem box13283_12_gram31_run : box13283_12_gram30_left.bind (run row13283Orientation.signs 0 0x0) = box13283_12_gram30_left :=
  run_from_zero row13283Orientation.signs 0 box13283_12_gram30_left

private def box13283_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram30_left 0 0 4 6 (-92997719735622) false).map Grid.toRows)
private def box13283_12_gram31_left : Option (Grid 12) := box13283_12_gram31_leftRows.map Grid.ofRows
private theorem box13283_12_gram31_left_eq : splitChild? row13283Orientation.signs box13283_12_gram30_left 0 0 4 6 (-92997719735622) false = box13283_12_gram31_left := by decide +kernel

private def box13283_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram30_left 0 0 4 6 (-92997719735622) true).map Grid.toRows)
private def box13283_12_gram31_right : Option (Grid 12) := box13283_12_gram31_rightRows.map Grid.ofRows
private theorem box13283_12_gram31_right_eq : splitChild? row13283Orientation.signs box13283_12_gram30_left 0 0 4 6 (-92997719735622) true = box13283_12_gram31_right := by decide +kernel

private def box13283_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram31_left.bind (run row13283Orientation.signs 2 0x84968654))).map Grid.toRows)
private def box13283_12_gram32_run0 : Option (Grid 12) := box13283_12_gram32_run0Rows.map Grid.ofRows
private theorem box13283_12_gram32_run0_eq : (box13283_12_gram31_left.bind (run row13283Orientation.signs 2 0x84968654)) = box13283_12_gram32_run0 := by decide +kernel

private theorem box13283_12_gram32_run : box13283_12_gram31_left.bind (run row13283Orientation.signs 2 0x84968654) = box13283_12_gram32_run0 :=
  box13283_12_gram32_run0_eq

private def box13283_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram32_run0 0 0 4 5 (83463907873264) false).map Grid.toRows)
private def box13283_12_gram32_left : Option (Grid 12) := box13283_12_gram32_leftRows.map Grid.ofRows
private theorem box13283_12_gram32_left_eq : splitChild? row13283Orientation.signs box13283_12_gram32_run0 0 0 4 5 (83463907873264) false = box13283_12_gram32_left := by decide +kernel

private def box13283_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_12_gram32_run0 0 0 4 5 (83463907873264) true).map Grid.toRows)
private def box13283_12_gram32_right : Option (Grid 12) := box13283_12_gram32_rightRows.map Grid.ofRows
private theorem box13283_12_gram32_right_eq : splitChild? row13283Orientation.signs box13283_12_gram32_run0 0 0 4 5 (83463907873264) true = box13283_12_gram32_right := by decide +kernel

private def box13283_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram32_left.bind (run row13283Orientation.signs 7 0x8420849642858265869484204265))).map Grid.toRows)
private def box13283_12_gram33_run0 : Option (Grid 12) := box13283_12_gram33_run0Rows.map Grid.ofRows
private theorem box13283_12_gram33_run0_eq : (box13283_12_gram32_left.bind (run row13283Orientation.signs 7 0x8420849642858265869484204265)) = box13283_12_gram33_run0 := by decide +kernel

private theorem box13283_12_gram33_run : box13283_12_gram32_left.bind (run row13283Orientation.signs 7 0x8420849642858265869484204265) = box13283_12_gram33_run0 :=
  box13283_12_gram33_run0_eq

def box13283_12_gram33 : Tree 12 := .close 7 0x8420849642858265869484204265
private theorem box13283_12_gram33_checked : box13283_12_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box13283_12_gram33_run (by decide +kernel)

private def box13283_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram32_right.bind (run row13283Orientation.signs 4 0x3041408242854265))).map Grid.toRows)
private def box13283_12_gram34_run0 : Option (Grid 12) := box13283_12_gram34_run0Rows.map Grid.ofRows
private theorem box13283_12_gram34_run0_eq : (box13283_12_gram32_right.bind (run row13283Orientation.signs 4 0x3041408242854265)) = box13283_12_gram34_run0 := by decide +kernel

private theorem box13283_12_gram34_run : box13283_12_gram32_right.bind (run row13283Orientation.signs 4 0x3041408242854265) = box13283_12_gram34_run0 :=
  box13283_12_gram34_run0_eq

def box13283_12_gram34 : Tree 12 := .close 4 0x3041408242854265
private theorem box13283_12_gram34_checked : box13283_12_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram34_run (by decide +kernel)

def box13283_12_gram32 : Tree 12 := .split 2 0x84968654 4 5 (83463907873264) box13283_12_gram33 box13283_12_gram34
private theorem box13283_12_gram32_checked : box13283_12_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram32_run box13283_12_gram32_left_eq box13283_12_gram32_right_eq box13283_12_gram33_checked box13283_12_gram34_checked

private def box13283_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram31_right.bind (run row13283Orientation.signs 15 0x516261522130321021656194615251422130321091b4b154215451424265))).map Grid.toRows)
private def box13283_12_gram35_run0 : Option (Grid 12) := box13283_12_gram35_run0Rows.map Grid.ofRows
private theorem box13283_12_gram35_run0_eq : (box13283_12_gram31_right.bind (run row13283Orientation.signs 15 0x516261522130321021656194615251422130321091b4b154215451424265)) = box13283_12_gram35_run0 := by decide +kernel

private theorem box13283_12_gram35_run : box13283_12_gram31_right.bind (run row13283Orientation.signs 15 0x516261522130321021656194615251422130321091b4b154215451424265) = box13283_12_gram35_run0 :=
  box13283_12_gram35_run0_eq

def box13283_12_gram35 : Tree 12 := .close 15 0x516261522130321021656194615251422130321091b4b154215451424265
private theorem box13283_12_gram35_checked : box13283_12_gram35.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram35_run (by decide +kernel)

def box13283_12_gram31 : Tree 12 := .split 0 0x0 4 6 (-92997719735622) box13283_12_gram32 box13283_12_gram35
private theorem box13283_12_gram31_checked : box13283_12_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram31_run box13283_12_gram31_left_eq box13283_12_gram31_right_eq box13283_12_gram32_checked box13283_12_gram35_checked

private def box13283_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram30_right.bind (run row13283Orientation.signs 16 0x5421428021303210215440825142428084a54031a89643a54285426551a48654))).map Grid.toRows)
private def box13283_12_gram36_run0 : Option (Grid 12) := box13283_12_gram36_run0Rows.map Grid.ofRows
private theorem box13283_12_gram36_run0_eq : (box13283_12_gram30_right.bind (run row13283Orientation.signs 16 0x5421428021303210215440825142428084a54031a89643a54285426551a48654)) = box13283_12_gram36_run0 := by decide +kernel

private theorem box13283_12_gram36_run : box13283_12_gram30_right.bind (run row13283Orientation.signs 16 0x5421428021303210215440825142428084a54031a89643a54285426551a48654) = box13283_12_gram36_run0 :=
  box13283_12_gram36_run0_eq

def box13283_12_gram36 : Tree 12 := .close 16 0x5421428021303210215440825142428084a54031a89643a54285426551a48654
private theorem box13283_12_gram36_checked : box13283_12_gram36.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram36_run (by decide +kernel)

def box13283_12_gram30 : Tree 12 := .split 1 0xa964 4 5 (94839057151026) box13283_12_gram31 box13283_12_gram36
private theorem box13283_12_gram30_checked : box13283_12_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram30_run box13283_12_gram30_left_eq box13283_12_gram30_right_eq box13283_12_gram31_checked box13283_12_gram36_checked

private def box13283_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram29_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964))).map Grid.toRows)
private def box13283_12_gram37_run0 : Option (Grid 12) := box13283_12_gram37_run0Rows.map Grid.ofRows
private theorem box13283_12_gram37_run0_eq : (box13283_12_gram29_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964)) = box13283_12_gram37_run0 := by decide +kernel

private theorem box13283_12_gram37_run : box13283_12_gram29_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964) = box13283_12_gram37_run0 :=
  box13283_12_gram37_run0_eq

def box13283_12_gram37 : Tree 12 := .close 5 0xa96464a9a96464a9a964
private theorem box13283_12_gram37_checked : box13283_12_gram37.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram37_run (by decide +kernel)

def box13283_12_gram29 : Tree 12 := .split 4 0x403143a5428551a4 4 6 (-70861200318567) box13283_12_gram30 box13283_12_gram37
private theorem box13283_12_gram29_checked : box13283_12_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box13283_12_gram29_run box13283_12_gram29_left_eq box13283_12_gram29_right_eq box13283_12_gram30_checked box13283_12_gram37_checked

def box13283_12_gram15 : Tree 12 := .split 1 0x61a4 4 5 (72088758595503) box13283_12_gram16 box13283_12_gram29
private theorem box13283_12_gram15_checked : box13283_12_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_12_gram15_run box13283_12_gram15_left_eq box13283_12_gram15_right_eq box13283_12_gram16_checked box13283_12_gram29_checked

def box13283_12_gram1 : Tree 12 := .split 0 0x0 4 6 (-115134239152676) box13283_12_gram2 box13283_12_gram15
private theorem box13283_12_gram1_checked : box13283_12_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_12_gram1_run box13283_12_gram1_left_eq box13283_12_gram1_right_eq box13283_12_gram2_checked box13283_12_gram15_checked

private def box13283_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_12_gram0_right.bind (run row13283Orientation.signs 20 0xa152514242a1a24142802130321084a521545142403154a842a8a298a896428551a4a954a8548654))).map Grid.toRows)
private def box13283_12_gram38_run0 : Option (Grid 12) := box13283_12_gram38_run0Rows.map Grid.ofRows
private theorem box13283_12_gram38_run0_eq : (box13283_12_gram0_right.bind (run row13283Orientation.signs 20 0xa152514242a1a24142802130321084a521545142403154a842a8a298a896428551a4a954a8548654)) = box13283_12_gram38_run0 := by decide +kernel

private theorem box13283_12_gram38_run : box13283_12_gram0_right.bind (run row13283Orientation.signs 20 0xa152514242a1a24142802130321084a521545142403154a842a8a298a896428551a4a954a8548654) = box13283_12_gram38_run0 :=
  box13283_12_gram38_run0_eq

def box13283_12_gram38 : Tree 12 := .close 20 0xa152514242a1a24142802130321084a521545142403154a842a8a298a896428551a4a954a8548654
private theorem box13283_12_gram38_checked : box13283_12_gram38.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_12_gram38_run (by decide +kernel)

def box13283_12_gram0 : Tree 12 := .split 11 0x21303210506260522130321021303210213064b94285 4 5 (117589355706549) box13283_12_gram1 box13283_12_gram38
private theorem box13283_12_gram0_checked : box13283_12_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_12_start = true :=
  Tree.checkToFrom_split_eq box13283_12_gram0_run box13283_12_gram0_left_eq box13283_12_gram0_right_eq box13283_12_gram1_checked box13283_12_gram38_checked

def box13283_12 : CoherenceTree 12 := .box box13283_12_gram0

theorem box13283_12_checked : box13283_12.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box13283_12_gram0)
    box13283_12_start_eq box13283_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
