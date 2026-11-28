module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_26_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram6_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram124_run0 : Option (Grid 12) := box19941_26_gram124_run0Rows.map Grid.ofRows
private theorem box19941_26_gram124_run0_eq : (box19941_26_gram6_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram124_run0 := by decide +kernel

private theorem box19941_26_gram124_run : box19941_26_gram6_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram124_run0 :=
  box19941_26_gram124_run0_eq

private def box19941_26_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram124_run0 0 0 3 11 (-140865401964690) false).map Grid.toRows)
private def box19941_26_gram124_left : Option (Grid 12) := box19941_26_gram124_leftRows.map Grid.ofRows
private theorem box19941_26_gram124_left_eq : splitChild? row19941Orientation.signs box19941_26_gram124_run0 0 0 3 11 (-140865401964690) false = box19941_26_gram124_left := by decide +kernel

private def box19941_26_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram124_run0 0 0 3 11 (-140865401964690) true).map Grid.toRows)
private def box19941_26_gram124_right : Option (Grid 12) := box19941_26_gram124_rightRows.map Grid.ofRows
private theorem box19941_26_gram124_right_eq : splitChild? row19941Orientation.signs box19941_26_gram124_run0 0 0 3 11 (-140865401964690) true = box19941_26_gram124_right := by decide +kernel

private def box19941_26_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram124_left.bind (run row19941Orientation.signs 31 0xb1a7a1b471b4b17474b1b471b74174bab174b74174bab74174bab74174bab74174bab74174bab74174bab74174ba71bab74174bab74174bab74174bab731))).map Grid.toRows)
private def box19941_26_gram125_run0 : Option (Grid 12) := box19941_26_gram125_run0Rows.map Grid.ofRows
private theorem box19941_26_gram125_run0_eq : (box19941_26_gram124_left.bind (run row19941Orientation.signs 31 0xb1a7a1b471b4b17474b1b471b74174bab174b74174bab74174bab74174bab74174bab74174bab74174bab74174ba71bab74174bab74174bab74174bab731)) = box19941_26_gram125_run0 := by decide +kernel

private theorem box19941_26_gram125_run : box19941_26_gram124_left.bind (run row19941Orientation.signs 31 0xb1a7a1b471b4b17474b1b471b74174bab174b74174bab74174bab74174bab74174bab74174bab74174bab74174ba71bab74174bab74174bab74174bab731) = box19941_26_gram125_run0 :=
  box19941_26_gram125_run0_eq

private def box19941_26_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram125_run0 0 0 3 11 (-152183712950926) false).map Grid.toRows)
private def box19941_26_gram125_left : Option (Grid 12) := box19941_26_gram125_leftRows.map Grid.ofRows
private theorem box19941_26_gram125_left_eq : splitChild? row19941Orientation.signs box19941_26_gram125_run0 0 0 3 11 (-152183712950926) false = box19941_26_gram125_left := by decide +kernel

private def box19941_26_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram125_run0 0 0 3 11 (-152183712950926) true).map Grid.toRows)
private def box19941_26_gram125_right : Option (Grid 12) := box19941_26_gram125_rightRows.map Grid.ofRows
private theorem box19941_26_gram125_right_eq : splitChild? row19941Orientation.signs box19941_26_gram125_run0 0 0 3 11 (-152183712950926) true = box19941_26_gram125_right := by decide +kernel

private def box19941_26_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram125_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram126_run0 : Option (Grid 12) := box19941_26_gram126_run0Rows.map Grid.ofRows
private theorem box19941_26_gram126_run0_eq : (box19941_26_gram125_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram126_run0 := by decide +kernel

private theorem box19941_26_gram126_run : box19941_26_gram125_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram126_run0 :=
  box19941_26_gram126_run0_eq

def box19941_26_gram126 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram126_checked : box19941_26_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram125_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram126_run (by decide +kernel)

private def box19941_26_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram125_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram127_run0 : Option (Grid 12) := box19941_26_gram127_run0Rows.map Grid.ofRows
private theorem box19941_26_gram127_run0_eq : (box19941_26_gram125_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram127_run0 := by decide +kernel

private theorem box19941_26_gram127_run : box19941_26_gram125_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram127_run0 :=
  box19941_26_gram127_run0_eq

def box19941_26_gram127 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram127_checked : box19941_26_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram125_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram127_run (by decide +kernel)

def box19941_26_gram125 : Tree 12 := .split 31 0xb1a7a1b471b4b17474b1b471b74174bab174b74174bab74174bab74174bab74174bab74174bab74174bab74174ba71bab74174bab74174bab74174bab731 3 11 (-152183712950926) box19941_26_gram126 box19941_26_gram127
private theorem box19941_26_gram125_checked : box19941_26_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram124_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram125_run box19941_26_gram125_left_eq box19941_26_gram125_right_eq box19941_26_gram126_checked box19941_26_gram127_checked

private theorem box19941_26_gram128_run : box19941_26_gram124_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram124_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram124_right

private def box19941_26_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram124_right 0 0 4 11 (95592158019744) false).map Grid.toRows)
private def box19941_26_gram128_left : Option (Grid 12) := box19941_26_gram128_leftRows.map Grid.ofRows
private theorem box19941_26_gram128_left_eq : splitChild? row19941Orientation.signs box19941_26_gram124_right 0 0 4 11 (95592158019744) false = box19941_26_gram128_left := by decide +kernel

private def box19941_26_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram124_right 0 0 4 11 (95592158019744) true).map Grid.toRows)
private def box19941_26_gram128_right : Option (Grid 12) := box19941_26_gram128_rightRows.map Grid.ofRows
private theorem box19941_26_gram128_right_eq : splitChild? row19941Orientation.signs box19941_26_gram124_right 0 0 4 11 (95592158019744) true = box19941_26_gram128_right := by decide +kernel

private theorem box19941_26_gram129_run : box19941_26_gram128_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram128_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram128_left

private def box19941_26_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram128_left 0 0 1 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram129_left : Option (Grid 12) := box19941_26_gram129_leftRows.map Grid.ofRows
private theorem box19941_26_gram129_left_eq : splitChild? row19941Orientation.signs box19941_26_gram128_left 0 0 1 11 (50318914074800) false = box19941_26_gram129_left := by decide +kernel

private def box19941_26_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram128_left 0 0 1 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram129_right : Option (Grid 12) := box19941_26_gram129_rightRows.map Grid.ofRows
private theorem box19941_26_gram129_right_eq : splitChild? row19941Orientation.signs box19941_26_gram128_left 0 0 1 11 (50318914074800) true = box19941_26_gram129_right := by decide +kernel

private def box19941_26_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram129_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b251b051))).map Grid.toRows)
private def box19941_26_gram130_run0 : Option (Grid 12) := box19941_26_gram130_run0Rows.map Grid.ofRows
private theorem box19941_26_gram130_run0_eq : (box19941_26_gram129_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b251b051)) = box19941_26_gram130_run0 := by decide +kernel

private theorem box19941_26_gram130_run : box19941_26_gram129_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b251b051) = box19941_26_gram130_run0 :=
  box19941_26_gram130_run0_eq

private def box19941_26_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram130_run0 0 0 3 11 (-129547090978454) false).map Grid.toRows)
private def box19941_26_gram130_left : Option (Grid 12) := box19941_26_gram130_leftRows.map Grid.ofRows
private theorem box19941_26_gram130_left_eq : splitChild? row19941Orientation.signs box19941_26_gram130_run0 0 0 3 11 (-129547090978454) false = box19941_26_gram130_left := by decide +kernel

private def box19941_26_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram130_run0 0 0 3 11 (-129547090978454) true).map Grid.toRows)
private def box19941_26_gram130_right : Option (Grid 12) := box19941_26_gram130_rightRows.map Grid.ofRows
private theorem box19941_26_gram130_right_eq : splitChild? row19941Orientation.signs box19941_26_gram130_run0 0 0 3 11 (-129547090978454) true = box19941_26_gram130_right := by decide +kernel

private def box19941_26_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram130_left.bind (run row19941Orientation.signs 9 0x71b4b7a1b7a474b1b7a474b174ba71bab731))).map Grid.toRows)
private def box19941_26_gram131_run0 : Option (Grid 12) := box19941_26_gram131_run0Rows.map Grid.ofRows
private theorem box19941_26_gram131_run0_eq : (box19941_26_gram130_left.bind (run row19941Orientation.signs 9 0x71b4b7a1b7a474b1b7a474b174ba71bab731)) = box19941_26_gram131_run0 := by decide +kernel

private theorem box19941_26_gram131_run : box19941_26_gram130_left.bind (run row19941Orientation.signs 9 0x71b4b7a1b7a474b1b7a474b174ba71bab731) = box19941_26_gram131_run0 :=
  box19941_26_gram131_run0_eq

private def box19941_26_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram131_run0 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram131_left : Option (Grid 12) := box19941_26_gram131_leftRows.map Grid.ofRows
private theorem box19941_26_gram131_left_eq : splitChild? row19941Orientation.signs box19941_26_gram131_run0 0 0 1 11 (39000603088564) false = box19941_26_gram131_left := by decide +kernel

private def box19941_26_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram131_run0 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram131_right : Option (Grid 12) := box19941_26_gram131_rightRows.map Grid.ofRows
private theorem box19941_26_gram131_right_eq : splitChild? row19941Orientation.signs box19941_26_gram131_run0 0 0 1 11 (39000603088564) true = box19941_26_gram131_right := by decide +kernel

private def box19941_26_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram131_left.bind (run row19941Orientation.signs 5 0xb47174bab7a474b1b731))).map Grid.toRows)
private def box19941_26_gram132_run0 : Option (Grid 12) := box19941_26_gram132_run0Rows.map Grid.ofRows
private theorem box19941_26_gram132_run0_eq : (box19941_26_gram131_left.bind (run row19941Orientation.signs 5 0xb47174bab7a474b1b731)) = box19941_26_gram132_run0 := by decide +kernel

private theorem box19941_26_gram132_run : box19941_26_gram131_left.bind (run row19941Orientation.signs 5 0xb47174bab7a474b1b731) = box19941_26_gram132_run0 :=
  box19941_26_gram132_run0_eq

def box19941_26_gram132 : Tree 12 := .close 5 0xb47174bab7a474b1b731
private theorem box19941_26_gram132_checked : box19941_26_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram132_run (by decide +kernel)

private def box19941_26_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram131_right.bind (run row19941Orientation.signs 6 0xb1a7a1b471b3b173b7a1b731))).map Grid.toRows)
private def box19941_26_gram133_run0 : Option (Grid 12) := box19941_26_gram133_run0Rows.map Grid.ofRows
private theorem box19941_26_gram133_run0_eq : (box19941_26_gram131_right.bind (run row19941Orientation.signs 6 0xb1a7a1b471b3b173b7a1b731)) = box19941_26_gram133_run0 := by decide +kernel

private theorem box19941_26_gram133_run : box19941_26_gram131_right.bind (run row19941Orientation.signs 6 0xb1a7a1b471b3b173b7a1b731) = box19941_26_gram133_run0 :=
  box19941_26_gram133_run0_eq

def box19941_26_gram133 : Tree 12 := .close 6 0xb1a7a1b471b3b173b7a1b731
private theorem box19941_26_gram133_checked : box19941_26_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram131_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram133_run (by decide +kernel)

def box19941_26_gram131 : Tree 12 := .split 9 0x71b4b7a1b7a474b1b7a474b174ba71bab731 1 11 (39000603088564) box19941_26_gram132 box19941_26_gram133
private theorem box19941_26_gram131_checked : box19941_26_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram130_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram131_run box19941_26_gram131_left_eq box19941_26_gram131_right_eq box19941_26_gram132_checked box19941_26_gram133_checked

private def box19941_26_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram130_right.bind (run row19941Orientation.signs 2 0x43b0b031))).map Grid.toRows)
private def box19941_26_gram134_run0 : Option (Grid 12) := box19941_26_gram134_run0Rows.map Grid.ofRows
private theorem box19941_26_gram134_run0_eq : (box19941_26_gram130_right.bind (run row19941Orientation.signs 2 0x43b0b031)) = box19941_26_gram134_run0 := by decide +kernel

private theorem box19941_26_gram134_run : box19941_26_gram130_right.bind (run row19941Orientation.signs 2 0x43b0b031) = box19941_26_gram134_run0 :=
  box19941_26_gram134_run0_eq

private def box19941_26_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram134_run0 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram134_left : Option (Grid 12) := box19941_26_gram134_leftRows.map Grid.ofRows
private theorem box19941_26_gram134_left_eq : splitChild? row19941Orientation.signs box19941_26_gram134_run0 0 0 1 11 (39000603088564) false = box19941_26_gram134_left := by decide +kernel

private def box19941_26_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram134_run0 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram134_right : Option (Grid 12) := box19941_26_gram134_rightRows.map Grid.ofRows
private theorem box19941_26_gram134_right_eq : splitChild? row19941Orientation.signs box19941_26_gram134_run0 0 0 1 11 (39000603088564) true = box19941_26_gram134_right := by decide +kernel

private def box19941_26_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram134_left.bind (run row19941Orientation.signs 15 0x63b1b67161b0b671657171b3b65285b1b7a1b210a1b481b3b731b03181b0))).map Grid.toRows)
private def box19941_26_gram135_run0 : Option (Grid 12) := box19941_26_gram135_run0Rows.map Grid.ofRows
private theorem box19941_26_gram135_run0_eq : (box19941_26_gram134_left.bind (run row19941Orientation.signs 15 0x63b1b67161b0b671657171b3b65285b1b7a1b210a1b481b3b731b03181b0)) = box19941_26_gram135_run0 := by decide +kernel

private theorem box19941_26_gram135_run : box19941_26_gram134_left.bind (run row19941Orientation.signs 15 0x63b1b67161b0b671657171b3b65285b1b7a1b210a1b481b3b731b03181b0) = box19941_26_gram135_run0 :=
  box19941_26_gram135_run0_eq

private def box19941_26_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram135_run0 0 0 4 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram135_left : Option (Grid 12) := box19941_26_gram135_leftRows.map Grid.ofRows
private theorem box19941_26_gram135_left_eq : splitChild? row19941Orientation.signs box19941_26_gram135_run0 0 0 4 11 (84273847033508) false = box19941_26_gram135_left := by decide +kernel

private def box19941_26_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram135_run0 0 0 4 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram135_right : Option (Grid 12) := box19941_26_gram135_rightRows.map Grid.ofRows
private theorem box19941_26_gram135_right_eq : splitChild? row19941Orientation.signs box19941_26_gram135_run0 0 0 4 11 (84273847033508) true = box19941_26_gram135_right := by decide +kernel

private def box19941_26_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram135_left.bind (run row19941Orientation.signs 32 0xb6756375617542536152653263755362653260b1b6717531324021306375617542535362615265327531324063754253536265323240213063754253605265325041324075ba40b1b7a1632071b3b07342536052a5b170b1b7a15041a1b450b454b143b140b1))).map Grid.toRows)
private def box19941_26_gram136_run0 : Option (Grid 12) := box19941_26_gram136_run0Rows.map Grid.ofRows
private theorem box19941_26_gram136_run0_eq : (box19941_26_gram135_left.bind (run row19941Orientation.signs 32 0xb6756375617542536152653263755362653260b1b6717531324021306375617542535362615265327531324063754253536265323240213063754253605265325041324075ba40b1b7a1632071b3b07342536052a5b170b1b7a15041a1b450b454b143b140b1)) = box19941_26_gram136_run0 := by decide +kernel

private def box19941_26_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram136_run0.bind (run row19941Orientation.signs 19 0xb6756375617542536152653263755362653260b1b67175313240213063756175425353626152))).map Grid.toRows)
private def box19941_26_gram136_run32 : Option (Grid 12) := box19941_26_gram136_run32Rows.map Grid.ofRows
private theorem box19941_26_gram136_run32_eq : (box19941_26_gram136_run0.bind (run row19941Orientation.signs 19 0xb6756375617542536152653263755362653260b1b67175313240213063756175425353626152)) = box19941_26_gram136_run32 := by decide +kernel

private theorem box19941_26_gram136_run : box19941_26_gram135_left.bind (run row19941Orientation.signs 51 0xb6756375617542536152653263755362653260b1b6717531324021306375617542535362615265327531324063754253536265323240213063754253605265325041324075ba40b1b7a1632071b3b07342536052a5b170b1b7a15041a1b450b454b143b140b1) = box19941_26_gram136_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0xb6756375617542536152653263755362653260b1b6717531324021306375617542535362615265327531324063754253536265323240213063754253605265325041324075ba40b1b7a1632071b3b07342536052a5b170b1b7a15041a1b450b454b143b140b1 box19941_26_gram136_run0_eq (box19941_26_gram136_run32_eq)

private def box19941_26_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram136_run32 0 0 3 11 (-123887935485336) false).map Grid.toRows)
private def box19941_26_gram136_left : Option (Grid 12) := box19941_26_gram136_leftRows.map Grid.ofRows
private theorem box19941_26_gram136_left_eq : splitChild? row19941Orientation.signs box19941_26_gram136_run32 0 0 3 11 (-123887935485336) false = box19941_26_gram136_left := by decide +kernel

private def box19941_26_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram136_run32 0 0 3 11 (-123887935485336) true).map Grid.toRows)
private def box19941_26_gram136_right : Option (Grid 12) := box19941_26_gram136_rightRows.map Grid.ofRows
private theorem box19941_26_gram136_right_eq : splitChild? row19941Orientation.signs box19941_26_gram136_run32 0 0 3 11 (-123887935485336) true = box19941_26_gram136_right := by decide +kernel

private def box19941_26_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram136_left.bind (run row19941Orientation.signs 32 0x40989086907686758694976487b390836043653285b163b1b7a19781803161b0b6403240643075ba74ba64988675637586949384918487b384b381b371b3653243b160b140b1b671b7317531b0316430))).map Grid.toRows)
private def box19941_26_gram137_run0 : Option (Grid 12) := box19941_26_gram137_run0Rows.map Grid.ofRows
private theorem box19941_26_gram137_run0_eq : (box19941_26_gram136_left.bind (run row19941Orientation.signs 32 0x40989086907686758694976487b390836043653285b163b1b7a19781803161b0b6403240643075ba74ba64988675637586949384918487b384b381b371b3653243b160b140b1b671b7317531b0316430)) = box19941_26_gram137_run0 := by decide +kernel

private def box19941_26_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram137_run0.bind (run row19941Orientation.signs 8 0x40989086907686758694976487b39083))).map Grid.toRows)
private def box19941_26_gram137_run32 : Option (Grid 12) := box19941_26_gram137_run32Rows.map Grid.ofRows
private theorem box19941_26_gram137_run32_eq : (box19941_26_gram137_run0.bind (run row19941Orientation.signs 8 0x40989086907686758694976487b39083)) = box19941_26_gram137_run32 := by decide +kernel

private theorem box19941_26_gram137_run : box19941_26_gram136_left.bind (run row19941Orientation.signs 40 0x40989086907686758694976487b390836043653285b163b1b7a19781803161b0b6403240643075ba74ba64988675637586949384918487b384b381b371b3653243b160b140b1b671b7317531b0316430) = box19941_26_gram137_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x40989086907686758694976487b390836043653285b163b1b7a19781803161b0b6403240643075ba74ba64988675637586949384918487b384b381b371b3653243b160b140b1b671b7317531b0316430 box19941_26_gram137_run0_eq (box19941_26_gram137_run32_eq)

def box19941_26_gram137 : Tree 12 := .close 40 0x40989086907686758694976487b390836043653285b163b1b7a19781803161b0b6403240643075ba74ba64988675637586949384918487b384b381b371b3653243b160b140b1b671b7317531b0316430
private theorem box19941_26_gram137_checked : box19941_26_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram136_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram137_run (by decide +kernel)

private def box19941_26_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram136_right.bind (run row19941Orientation.signs 32 0x84608640649884968675869487b360436052653285b1b7a150417531803132406430649886756375869487b384b381b371b342535362653243b160b140b1b6717531b03132406430))).map Grid.toRows)
private def box19941_26_gram138_run0 : Option (Grid 12) := box19941_26_gram138_run0Rows.map Grid.ofRows
private theorem box19941_26_gram138_run0_eq : (box19941_26_gram136_right.bind (run row19941Orientation.signs 32 0x84608640649884968675869487b360436052653285b1b7a150417531803132406430649886756375869487b384b381b371b342535362653243b160b140b1b6717531b03132406430)) = box19941_26_gram138_run0 := by decide +kernel

private def box19941_26_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram138_run0.bind (run row19941Orientation.signs 4 0x8460864064988496))).map Grid.toRows)
private def box19941_26_gram138_run32 : Option (Grid 12) := box19941_26_gram138_run32Rows.map Grid.ofRows
private theorem box19941_26_gram138_run32_eq : (box19941_26_gram138_run0.bind (run row19941Orientation.signs 4 0x8460864064988496)) = box19941_26_gram138_run32 := by decide +kernel

private theorem box19941_26_gram138_run : box19941_26_gram136_right.bind (run row19941Orientation.signs 36 0x84608640649884968675869487b360436052653285b1b7a150417531803132406430649886756375869487b384b381b371b342535362653243b160b140b1b6717531b03132406430) = box19941_26_gram138_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x84608640649884968675869487b360436052653285b1b7a150417531803132406430649886756375869487b384b381b371b342535362653243b160b140b1b6717531b03132406430 box19941_26_gram138_run0_eq (box19941_26_gram138_run32_eq)

def box19941_26_gram138 : Tree 12 := .close 36 0x84608640649884968675869487b360436052653285b1b7a150417531803132406430649886756375869487b384b381b371b342535362653243b160b140b1b6717531b03132406430
private theorem box19941_26_gram138_checked : box19941_26_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram136_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram138_run (by decide +kernel)

def box19941_26_gram136 : Tree 12 := .split 51 0xb6756375617542536152653263755362653260b1b6717531324021306375617542535362615265327531324063754253536265323240213063754253605265325041324075ba40b1b7a1632071b3b07342536052a5b170b1b7a15041a1b450b454b143b140b1 3 11 (-123887935485336) box19941_26_gram137 box19941_26_gram138
private theorem box19941_26_gram136_checked : box19941_26_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram135_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram136_run box19941_26_gram136_left_eq box19941_26_gram136_right_eq box19941_26_gram137_checked box19941_26_gram138_checked

private def box19941_26_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram135_right.bind (run row19941Orientation.signs 32 0x749884968675976587658694954353626532753163403240643097b895b893b8649885b784964276867563758694b974976453626052653274b172b15041753132406430b21075ba649885b784b786756375869487b34253215353626052653260b140b1b7a1b6715041753161b021b03240643075ba85b784b7637587b371b3b073425353626052653274b163b160b140b1b7a1b67150717531703161b0324075ba617575b4b67471b3b07342535362605265326032a5b174b170b1b7a1b941504164b0324075ba74baa1b491b484b3425354b143b140b1))).map Grid.toRows)
private def box19941_26_gram139_run0 : Option (Grid 12) := box19941_26_gram139_run0Rows.map Grid.ofRows
private theorem box19941_26_gram139_run0_eq : (box19941_26_gram135_right.bind (run row19941Orientation.signs 32 0x749884968675976587658694954353626532753163403240643097b895b893b8649885b784964276867563758694b974976453626052653274b172b15041753132406430b21075ba649885b784b786756375869487b34253215353626052653260b140b1b7a1b6715041753161b021b03240643075ba85b784b7637587b371b3b073425353626052653274b163b160b140b1b7a1b67150717531703161b0324075ba617575b4b67471b3b07342535362605265326032a5b174b170b1b7a1b941504164b0324075ba74baa1b491b484b3425354b143b140b1)) = box19941_26_gram139_run0 := by decide +kernel

private def box19941_26_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram139_run0.bind (run row19941Orientation.signs 32 0x749884968675976587658694954353626532753163403240643097b895b893b8649885b784964276867563758694b974976453626052653274b172b15041753132406430b21075ba649885b784b786756375869487b34253215353626052653260b140b1b7a1b6715041753161b021b03240643075ba85b784b7637587b371b3b073425353626052653274b163b160b140b1b7a1b6715071))).map Grid.toRows)
private def box19941_26_gram139_run32 : Option (Grid 12) := box19941_26_gram139_run32Rows.map Grid.ofRows
private theorem box19941_26_gram139_run32_eq : (box19941_26_gram139_run0.bind (run row19941Orientation.signs 32 0x749884968675976587658694954353626532753163403240643097b895b893b8649885b784964276867563758694b974976453626052653274b172b15041753132406430b21075ba649885b784b786756375869487b34253215353626052653260b140b1b7a1b6715041753161b021b03240643075ba85b784b7637587b371b3b073425353626052653274b163b160b140b1b7a1b6715071)) = box19941_26_gram139_run32 := by decide +kernel

private def box19941_26_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram139_run32.bind (run row19941Orientation.signs 32 0x749884968675976587658694954353626532753163403240643097b895b893b8649885b784964276867563758694b974976453626052653274b172b15041753132406430b21075ba649885b784b786756375869487b34253))).map Grid.toRows)
private def box19941_26_gram139_run64 : Option (Grid 12) := box19941_26_gram139_run64Rows.map Grid.ofRows
private theorem box19941_26_gram139_run64_eq : (box19941_26_gram139_run32.bind (run row19941Orientation.signs 32 0x749884968675976587658694954353626532753163403240643097b895b893b8649885b784964276867563758694b974976453626052653274b172b15041753132406430b21075ba649885b784b786756375869487b34253)) = box19941_26_gram139_run64 := by decide +kernel

private def box19941_26_gram139_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram139_run64.bind (run row19941Orientation.signs 12 0x749884968675976587658694954353626532753163403240))).map Grid.toRows)
private def box19941_26_gram139_run96 : Option (Grid 12) := box19941_26_gram139_run96Rows.map Grid.ofRows
private theorem box19941_26_gram139_run96_eq : (box19941_26_gram139_run64.bind (run row19941Orientation.signs 12 0x749884968675976587658694954353626532753163403240)) = box19941_26_gram139_run96 := by decide +kernel

private theorem box19941_26_gram139_run : box19941_26_gram135_right.bind (run row19941Orientation.signs 108 0x749884968675976587658694954353626532753163403240643097b895b893b8649885b784964276867563758694b974976453626052653274b172b15041753132406430b21075ba649885b784b786756375869487b34253215353626052653260b140b1b7a1b6715041753161b021b03240643075ba85b784b7637587b371b3b073425353626052653274b163b160b140b1b7a1b67150717531703161b0324075ba617575b4b67471b3b07342535362605265326032a5b174b170b1b7a1b941504164b0324075ba74baa1b491b484b3425354b143b140b1) = box19941_26_gram139_run96 :=
  run_from_eq row19941Orientation.signs 32 76 0x749884968675976587658694954353626532753163403240643097b895b893b8649885b784964276867563758694b974976453626052653274b172b15041753132406430b21075ba649885b784b786756375869487b34253215353626052653260b140b1b7a1b6715041753161b021b03240643075ba85b784b7637587b371b3b073425353626052653274b163b160b140b1b7a1b67150717531703161b0324075ba617575b4b67471b3b07342535362605265326032a5b174b170b1b7a1b941504164b0324075ba74baa1b491b484b3425354b143b140b1 box19941_26_gram139_run0_eq (run_from_eq row19941Orientation.signs 32 44 0x749884968675976587658694954353626532753163403240643097b895b893b8649885b784964276867563758694b974976453626052653274b172b15041753132406430b21075ba649885b784b786756375869487b34253215353626052653260b140b1b7a1b6715041753161b021b03240643075ba85b784b7637587b371b3b073425353626052653274b163b160b140b1b7a1b6715071 box19941_26_gram139_run32_eq (run_from_eq row19941Orientation.signs 32 12 0x749884968675976587658694954353626532753163403240643097b895b893b8649885b784964276867563758694b974976453626052653274b172b15041753132406430b21075ba649885b784b786756375869487b34253 box19941_26_gram139_run64_eq (box19941_26_gram139_run96_eq)))

def box19941_26_gram139 : Tree 12 := .close 108 0x749884968675976587658694954353626532753163403240643097b895b893b8649885b784964276867563758694b974976453626052653274b172b15041753132406430b21075ba649885b784b786756375869487b34253215353626052653260b140b1b7a1b6715041753161b021b03240643075ba85b784b7637587b371b3b073425353626052653274b163b160b140b1b7a1b67150717531703161b0324075ba617575b4b67471b3b07342535362605265326032a5b174b170b1b7a1b941504164b0324075ba74baa1b491b484b3425354b143b140b1
private theorem box19941_26_gram139_checked : box19941_26_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram135_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram139_run (by decide +kernel)

def box19941_26_gram135 : Tree 12 := .split 15 0x63b1b67161b0b671657171b3b65285b1b7a1b210a1b481b3b731b03181b0 4 11 (84273847033508) box19941_26_gram136 box19941_26_gram139
private theorem box19941_26_gram135_checked : box19941_26_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram134_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram135_run box19941_26_gram135_left_eq box19941_26_gram135_right_eq box19941_26_gram136_checked box19941_26_gram139_checked

private def box19941_26_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram134_right.bind (run row19941Orientation.signs 32 0x64306498849686756375869487b36052653275b160b150b140b1b7a1b6716351854184b061b06430b6756375617575b475a4b67471b3b0736052653274b170b1b7a1b671635161b0b7a46052653274b143b150b14381b6716571803184b061b074ba71baa1b450b481b3b65254b140b1b671b051b731b03181b0))).map Grid.toRows)
private def box19941_26_gram140_run0 : Option (Grid 12) := box19941_26_gram140_run0Rows.map Grid.ofRows
private theorem box19941_26_gram140_run0_eq : (box19941_26_gram134_right.bind (run row19941Orientation.signs 32 0x64306498849686756375869487b36052653275b160b150b140b1b7a1b6716351854184b061b06430b6756375617575b475a4b67471b3b0736052653274b170b1b7a1b671635161b0b7a46052653274b143b150b14381b6716571803184b061b074ba71baa1b450b481b3b65254b140b1b671b051b731b03181b0)) = box19941_26_gram140_run0 := by decide +kernel

private def box19941_26_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram140_run0.bind (run row19941Orientation.signs 29 0x64306498849686756375869487b36052653275b160b150b140b1b7a1b6716351854184b061b06430b6756375617575b475a4b67471b3b0736052))).map Grid.toRows)
private def box19941_26_gram140_run32 : Option (Grid 12) := box19941_26_gram140_run32Rows.map Grid.ofRows
private theorem box19941_26_gram140_run32_eq : (box19941_26_gram140_run0.bind (run row19941Orientation.signs 29 0x64306498849686756375869487b36052653275b160b150b140b1b7a1b6716351854184b061b06430b6756375617575b475a4b67471b3b0736052)) = box19941_26_gram140_run32 := by decide +kernel

private theorem box19941_26_gram140_run : box19941_26_gram134_right.bind (run row19941Orientation.signs 61 0x64306498849686756375869487b36052653275b160b150b140b1b7a1b6716351854184b061b06430b6756375617575b475a4b67471b3b0736052653274b170b1b7a1b671635161b0b7a46052653274b143b150b14381b6716571803184b061b074ba71baa1b450b481b3b65254b140b1b671b051b731b03181b0) = box19941_26_gram140_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x64306498849686756375869487b36052653275b160b150b140b1b7a1b6716351854184b061b06430b6756375617575b475a4b67471b3b0736052653274b170b1b7a1b671635161b0b7a46052653274b143b150b14381b6716571803184b061b074ba71baa1b450b481b3b65254b140b1b671b051b731b03181b0 box19941_26_gram140_run0_eq (box19941_26_gram140_run32_eq)

def box19941_26_gram140 : Tree 12 := .close 61 0x64306498849686756375869487b36052653275b160b150b140b1b7a1b6716351854184b061b06430b6756375617575b475a4b67471b3b0736052653274b170b1b7a1b671635161b0b7a46052653274b143b150b14381b6716571803184b061b074ba71baa1b450b481b3b65254b140b1b671b051b731b03181b0
private theorem box19941_26_gram140_checked : box19941_26_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram134_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram140_run (by decide +kernel)

def box19941_26_gram134 : Tree 12 := .split 2 0x43b0b031 1 11 (39000603088564) box19941_26_gram135 box19941_26_gram140
private theorem box19941_26_gram134_checked : box19941_26_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram130_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram134_run box19941_26_gram134_left_eq box19941_26_gram134_right_eq box19941_26_gram135_checked box19941_26_gram140_checked

def box19941_26_gram130 : Tree 12 := .split 4 0x42b5a1b4b251b051 3 11 (-129547090978454) box19941_26_gram131 box19941_26_gram134
private theorem box19941_26_gram130_checked : box19941_26_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram129_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram130_run box19941_26_gram130_left_eq box19941_26_gram130_right_eq box19941_26_gram131_checked box19941_26_gram134_checked

private def box19941_26_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram129_right.bind (run row19941Orientation.signs 5 0x74b174ba71baa1b4b731))).map Grid.toRows)
private def box19941_26_gram141_run0 : Option (Grid 12) := box19941_26_gram141_run0Rows.map Grid.ofRows
private theorem box19941_26_gram141_run0_eq : (box19941_26_gram129_right.bind (run row19941Orientation.signs 5 0x74b174ba71baa1b4b731)) = box19941_26_gram141_run0 := by decide +kernel

private theorem box19941_26_gram141_run : box19941_26_gram129_right.bind (run row19941Orientation.signs 5 0x74b174ba71baa1b4b731) = box19941_26_gram141_run0 :=
  box19941_26_gram141_run0_eq

private def box19941_26_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram141_run0 0 0 3 11 (-129547090978454) false).map Grid.toRows)
private def box19941_26_gram141_left : Option (Grid 12) := box19941_26_gram141_leftRows.map Grid.ofRows
private theorem box19941_26_gram141_left_eq : splitChild? row19941Orientation.signs box19941_26_gram141_run0 0 0 3 11 (-129547090978454) false = box19941_26_gram141_left := by decide +kernel

private def box19941_26_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram141_run0 0 0 3 11 (-129547090978454) true).map Grid.toRows)
private def box19941_26_gram141_right : Option (Grid 12) := box19941_26_gram141_rightRows.map Grid.ofRows
private theorem box19941_26_gram141_right_eq : splitChild? row19941Orientation.signs box19941_26_gram141_run0 0 0 3 11 (-129547090978454) true = box19941_26_gram141_right := by decide +kernel

private def box19941_26_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram141_left.bind (run row19941Orientation.signs 7 0xba71b74174bab7a1b74174bab731))).map Grid.toRows)
private def box19941_26_gram142_run0 : Option (Grid 12) := box19941_26_gram142_run0Rows.map Grid.ofRows
private theorem box19941_26_gram142_run0_eq : (box19941_26_gram141_left.bind (run row19941Orientation.signs 7 0xba71b74174bab7a1b74174bab731)) = box19941_26_gram142_run0 := by decide +kernel

private theorem box19941_26_gram142_run : box19941_26_gram141_left.bind (run row19941Orientation.signs 7 0xba71b74174bab7a1b74174bab731) = box19941_26_gram142_run0 :=
  box19941_26_gram142_run0_eq

def box19941_26_gram142 : Tree 12 := .close 7 0xba71b74174bab7a1b74174bab731
private theorem box19941_26_gram142_checked : box19941_26_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram142_run (by decide +kernel)

private theorem box19941_26_gram143_run : box19941_26_gram141_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram141_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram141_right

private def box19941_26_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram141_right 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram143_left : Option (Grid 12) := box19941_26_gram143_leftRows.map Grid.ofRows
private theorem box19941_26_gram143_left_eq : splitChild? row19941Orientation.signs box19941_26_gram141_right 0 0 1 11 (61637225061036) false = box19941_26_gram143_left := by decide +kernel

private def box19941_26_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram141_right 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram143_right : Option (Grid 12) := box19941_26_gram143_rightRows.map Grid.ofRows
private theorem box19941_26_gram143_right_eq : splitChild? row19941Orientation.signs box19941_26_gram141_right 0 0 1 11 (61637225061036) true = box19941_26_gram143_right := by decide +kernel

private def box19941_26_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram143_left.bind (run row19941Orientation.signs 8 0xb7a1b741b73174ba71baa1b474b1b741))).map Grid.toRows)
private def box19941_26_gram144_run0 : Option (Grid 12) := box19941_26_gram144_run0Rows.map Grid.ofRows
private theorem box19941_26_gram144_run0_eq : (box19941_26_gram143_left.bind (run row19941Orientation.signs 8 0xb7a1b741b73174ba71baa1b474b1b741)) = box19941_26_gram144_run0 := by decide +kernel

private theorem box19941_26_gram144_run : box19941_26_gram143_left.bind (run row19941Orientation.signs 8 0xb7a1b741b73174ba71baa1b474b1b741) = box19941_26_gram144_run0 :=
  box19941_26_gram144_run0_eq

def box19941_26_gram144 : Tree 12 := .close 8 0xb7a1b741b73174ba71baa1b474b1b741
private theorem box19941_26_gram144_checked : box19941_26_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram143_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram144_run (by decide +kernel)

private def box19941_26_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram143_right.bind (run row19941Orientation.signs 9 0xb1a7b7a474b1b7a1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_26_gram145_run0 : Option (Grid 12) := box19941_26_gram145_run0Rows.map Grid.ofRows
private theorem box19941_26_gram145_run0_eq : (box19941_26_gram143_right.bind (run row19941Orientation.signs 9 0xb1a7b7a474b1b7a1b74174ba71baa1b4b731)) = box19941_26_gram145_run0 := by decide +kernel

private theorem box19941_26_gram145_run : box19941_26_gram143_right.bind (run row19941Orientation.signs 9 0xb1a7b7a474b1b7a1b74174ba71baa1b4b731) = box19941_26_gram145_run0 :=
  box19941_26_gram145_run0_eq

def box19941_26_gram145 : Tree 12 := .close 9 0xb1a7b7a474b1b7a1b74174ba71baa1b4b731
private theorem box19941_26_gram145_checked : box19941_26_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram143_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram145_run (by decide +kernel)

def box19941_26_gram143 : Tree 12 := .split 0 0x0 1 11 (61637225061036) box19941_26_gram144 box19941_26_gram145
private theorem box19941_26_gram143_checked : box19941_26_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram141_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram143_run box19941_26_gram143_left_eq box19941_26_gram143_right_eq box19941_26_gram144_checked box19941_26_gram145_checked

def box19941_26_gram141 : Tree 12 := .split 5 0x74b174ba71baa1b4b731 3 11 (-129547090978454) box19941_26_gram142 box19941_26_gram143
private theorem box19941_26_gram141_checked : box19941_26_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram129_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram141_run box19941_26_gram141_left_eq box19941_26_gram141_right_eq box19941_26_gram142_checked box19941_26_gram143_checked

def box19941_26_gram129 : Tree 12 := .split 0 0x0 1 11 (50318914074800) box19941_26_gram130 box19941_26_gram141
private theorem box19941_26_gram129_checked : box19941_26_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram128_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram129_run box19941_26_gram129_left_eq box19941_26_gram129_right_eq box19941_26_gram130_checked box19941_26_gram141_checked

private theorem box19941_26_gram146_run : box19941_26_gram128_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram128_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram128_right

private def box19941_26_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram128_right 0 0 1 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram146_left : Option (Grid 12) := box19941_26_gram146_leftRows.map Grid.ofRows
private theorem box19941_26_gram146_left_eq : splitChild? row19941Orientation.signs box19941_26_gram128_right 0 0 1 11 (50318914074800) false = box19941_26_gram146_left := by decide +kernel

private def box19941_26_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram128_right 0 0 1 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram146_right : Option (Grid 12) := box19941_26_gram146_rightRows.map Grid.ofRows
private theorem box19941_26_gram146_right_eq : splitChild? row19941Orientation.signs box19941_26_gram128_right 0 0 1 11 (50318914074800) true = box19941_26_gram146_right := by decide +kernel

private def box19941_26_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram146_left.bind (run row19941Orientation.signs 11 0x657143b775b371b370b1b7a1a1b4b652b052b251b731))).map Grid.toRows)
private def box19941_26_gram147_run0 : Option (Grid 12) := box19941_26_gram147_run0Rows.map Grid.ofRows
private theorem box19941_26_gram147_run0_eq : (box19941_26_gram146_left.bind (run row19941Orientation.signs 11 0x657143b775b371b370b1b7a1a1b4b652b052b251b731)) = box19941_26_gram147_run0 := by decide +kernel

private theorem box19941_26_gram147_run : box19941_26_gram146_left.bind (run row19941Orientation.signs 11 0x657143b775b371b370b1b7a1a1b4b652b052b251b731) = box19941_26_gram147_run0 :=
  box19941_26_gram147_run0_eq

private def box19941_26_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram147_run0 0 0 3 11 (-129547090978454) false).map Grid.toRows)
private def box19941_26_gram147_left : Option (Grid 12) := box19941_26_gram147_leftRows.map Grid.ofRows
private theorem box19941_26_gram147_left_eq : splitChild? row19941Orientation.signs box19941_26_gram147_run0 0 0 3 11 (-129547090978454) false = box19941_26_gram147_left := by decide +kernel

private def box19941_26_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram147_run0 0 0 3 11 (-129547090978454) true).map Grid.toRows)
private def box19941_26_gram147_right : Option (Grid 12) := box19941_26_gram147_rightRows.map Grid.ofRows
private theorem box19941_26_gram147_right_eq : splitChild? row19941Orientation.signs box19941_26_gram147_run0 0 0 3 11 (-129547090978454) true = box19941_26_gram147_right := by decide +kernel

private def box19941_26_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram147_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731))).map Grid.toRows)
private def box19941_26_gram148_run0 : Option (Grid 12) := box19941_26_gram148_run0Rows.map Grid.ofRows
private theorem box19941_26_gram148_run0_eq : (box19941_26_gram147_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731)) = box19941_26_gram148_run0 := by decide +kernel

private theorem box19941_26_gram148_run : box19941_26_gram147_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731) = box19941_26_gram148_run0 :=
  box19941_26_gram148_run0_eq

def box19941_26_gram148 : Tree 12 := .close 5 0xb1a7a1b471b3b173b731
private theorem box19941_26_gram148_checked : box19941_26_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram147_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram148_run (by decide +kernel)

private def box19941_26_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram147_right.bind (run row19941Orientation.signs 32 0x74ba637575b4a1b4b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba42b5617575b4a1b471b3b173b7a1b671b731b03161b0617575b4a1b471b3b173b07374b154b1b7a1b671b031703174ba617571b3))).map Grid.toRows)
private def box19941_26_gram149_run0 : Option (Grid 12) := box19941_26_gram149_run0Rows.map Grid.ofRows
private theorem box19941_26_gram149_run0_eq : (box19941_26_gram147_right.bind (run row19941Orientation.signs 32 0x74ba637575b4a1b4b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba42b5617575b4a1b471b3b173b7a1b671b731b03161b0617575b4a1b471b3b173b07374b154b1b7a1b671b031703174ba617571b3)) = box19941_26_gram149_run0 := by decide +kernel

private def box19941_26_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram149_run0.bind (run row19941Orientation.signs 16 0x74ba637575b4a1b4b173653274b1b7a1b731637575b4a1b471b3b173653274b1))).map Grid.toRows)
private def box19941_26_gram149_run32 : Option (Grid 12) := box19941_26_gram149_run32Rows.map Grid.ofRows
private theorem box19941_26_gram149_run32_eq : (box19941_26_gram149_run0.bind (run row19941Orientation.signs 16 0x74ba637575b4a1b4b173653274b1b7a1b731637575b4a1b471b3b173653274b1)) = box19941_26_gram149_run32 := by decide +kernel

private theorem box19941_26_gram149_run : box19941_26_gram147_right.bind (run row19941Orientation.signs 48 0x74ba637575b4a1b4b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba42b5617575b4a1b471b3b173b7a1b671b731b03161b0617575b4a1b471b3b173b07374b154b1b7a1b671b031703174ba617571b3) = box19941_26_gram149_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x74ba637575b4a1b4b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba42b5617575b4a1b471b3b173b7a1b671b731b03161b0617575b4a1b471b3b173b07374b154b1b7a1b671b031703174ba617571b3 box19941_26_gram149_run0_eq (box19941_26_gram149_run32_eq)

private def box19941_26_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram149_run32 0 0 4 11 (106910469005980) false).map Grid.toRows)
private def box19941_26_gram149_left : Option (Grid 12) := box19941_26_gram149_leftRows.map Grid.ofRows
private theorem box19941_26_gram149_left_eq : splitChild? row19941Orientation.signs box19941_26_gram149_run32 0 0 4 11 (106910469005980) false = box19941_26_gram149_left := by decide +kernel

private def box19941_26_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram149_run32 0 0 4 11 (106910469005980) true).map Grid.toRows)
private def box19941_26_gram149_right : Option (Grid 12) := box19941_26_gram149_rightRows.map Grid.ofRows
private theorem box19941_26_gram149_right_eq : splitChild? row19941Orientation.signs box19941_26_gram149_run32 0 0 4 11 (106910469005980) true = box19941_26_gram149_right := by decide +kernel

private def box19941_26_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram149_left.bind (run row19941Orientation.signs 32 0x9653954353626532537143606340324075ba93b8649884b795864276867575b48694b974976487b371b360526532a5b174b154b143b172b140b1b7a15071b731b03121b032406430b21075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b073725342532153954360526532a5b174b154b143b140b1b7a153715071b731b031703174ba85b7637575b4a1b487b371b3b173b073653274b1b7a1b731703174ba54b7637575b4a1b471b4b7a4b173653274b154b1b7a1b731))).map Grid.toRows)
private def box19941_26_gram150_run0 : Option (Grid 12) := box19941_26_gram150_run0Rows.map Grid.ofRows
private theorem box19941_26_gram150_run0_eq : (box19941_26_gram149_left.bind (run row19941Orientation.signs 32 0x9653954353626532537143606340324075ba93b8649884b795864276867575b48694b974976487b371b360526532a5b174b154b143b172b140b1b7a15071b731b03121b032406430b21075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b073725342532153954360526532a5b174b154b143b140b1b7a153715071b731b031703174ba85b7637575b4a1b487b371b3b173b073653274b1b7a1b731703174ba54b7637575b4a1b471b4b7a4b173653274b154b1b7a1b731)) = box19941_26_gram150_run0 := by decide +kernel

private def box19941_26_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram150_run0.bind (run row19941Orientation.signs 32 0x9653954353626532537143606340324075ba93b8649884b795864276867575b48694b974976487b371b360526532a5b174b154b143b172b140b1b7a15071b731b03121b032406430b21075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b073725342532153954360526532a5b174b154b143b140b1b7a1))).map Grid.toRows)
private def box19941_26_gram150_run32 : Option (Grid 12) := box19941_26_gram150_run32Rows.map Grid.ofRows
private theorem box19941_26_gram150_run32_eq : (box19941_26_gram150_run0.bind (run row19941Orientation.signs 32 0x9653954353626532537143606340324075ba93b8649884b795864276867575b48694b974976487b371b360526532a5b174b154b143b172b140b1b7a15071b731b03121b032406430b21075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b073725342532153954360526532a5b174b154b143b140b1b7a1)) = box19941_26_gram150_run32 := by decide +kernel

private def box19941_26_gram150_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram150_run32.bind (run row19941Orientation.signs 32 0x9653954353626532537143606340324075ba93b8649884b795864276867575b48694b974976487b371b360526532a5b174b154b143b172b140b1b7a15071b731))).map Grid.toRows)
private def box19941_26_gram150_run64 : Option (Grid 12) := box19941_26_gram150_run64Rows.map Grid.ofRows
private theorem box19941_26_gram150_run64_eq : (box19941_26_gram150_run32.bind (run row19941Orientation.signs 32 0x9653954353626532537143606340324075ba93b8649884b795864276867575b48694b974976487b371b360526532a5b174b154b143b172b140b1b7a15071b731)) = box19941_26_gram150_run64 := by decide +kernel

private theorem box19941_26_gram150_run : box19941_26_gram149_left.bind (run row19941Orientation.signs 96 0x9653954353626532537143606340324075ba93b8649884b795864276867575b48694b974976487b371b360526532a5b174b154b143b172b140b1b7a15071b731b03121b032406430b21075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b073725342532153954360526532a5b174b154b143b140b1b7a153715071b731b031703174ba85b7637575b4a1b487b371b3b173b073653274b1b7a1b731703174ba54b7637575b4a1b471b4b7a4b173653274b154b1b7a1b731) = box19941_26_gram150_run64 :=
  run_from_eq row19941Orientation.signs 32 64 0x9653954353626532537143606340324075ba93b8649884b795864276867575b48694b974976487b371b360526532a5b174b154b143b172b140b1b7a15071b731b03121b032406430b21075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b073725342532153954360526532a5b174b154b143b140b1b7a153715071b731b031703174ba85b7637575b4a1b487b371b3b173b073653274b1b7a1b731703174ba54b7637575b4a1b471b4b7a4b173653274b154b1b7a1b731 box19941_26_gram150_run0_eq (run_from_eq row19941Orientation.signs 32 32 0x9653954353626532537143606340324075ba93b8649884b795864276867575b48694b974976487b371b360526532a5b174b154b143b172b140b1b7a15071b731b03121b032406430b21075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b073725342532153954360526532a5b174b154b143b140b1b7a1 box19941_26_gram150_run32_eq (box19941_26_gram150_run64_eq))

def box19941_26_gram150 : Tree 12 := .close 96 0x9653954353626532537143606340324075ba93b8649884b795864276867575b48694b974976487b371b360526532a5b174b154b143b172b140b1b7a15071b731b03121b032406430b21075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b073725342532153954360526532a5b174b154b143b140b1b7a153715071b731b031703174ba85b7637575b4a1b487b371b3b173b073653274b1b7a1b731703174ba54b7637575b4a1b471b4b7a4b173653274b154b1b7a1b731
private theorem box19941_26_gram150_checked : box19941_26_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram149_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram150_run (by decide +kernel)

private def box19941_26_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram149_right.bind (run row19941Orientation.signs 2 0xb74174ba))).map Grid.toRows)
private def box19941_26_gram151_run0 : Option (Grid 12) := box19941_26_gram151_run0Rows.map Grid.ofRows
private theorem box19941_26_gram151_run0_eq : (box19941_26_gram149_right.bind (run row19941Orientation.signs 2 0xb74174ba)) = box19941_26_gram151_run0 := by decide +kernel

private theorem box19941_26_gram151_run : box19941_26_gram149_right.bind (run row19941Orientation.signs 2 0xb74174ba) = box19941_26_gram151_run0 :=
  box19941_26_gram151_run0_eq

def box19941_26_gram151 : Tree 12 := .close 2 0xb74174ba
private theorem box19941_26_gram151_checked : box19941_26_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram149_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram151_run (by decide +kernel)

def box19941_26_gram149 : Tree 12 := .split 48 0x74ba637575b4a1b4b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba42b5617575b4a1b471b3b173b7a1b671b731b03161b0617575b4a1b471b3b173b07374b154b1b7a1b671b031703174ba617571b3 4 11 (106910469005980) box19941_26_gram150 box19941_26_gram151
private theorem box19941_26_gram149_checked : box19941_26_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram147_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram149_run box19941_26_gram149_left_eq box19941_26_gram149_right_eq box19941_26_gram150_checked box19941_26_gram151_checked

def box19941_26_gram147 : Tree 12 := .split 11 0x657143b775b371b370b1b7a1a1b4b652b052b251b731 3 11 (-129547090978454) box19941_26_gram148 box19941_26_gram149
private theorem box19941_26_gram147_checked : box19941_26_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram146_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram147_run box19941_26_gram147_left_eq box19941_26_gram147_right_eq box19941_26_gram148_checked box19941_26_gram149_checked

private def box19941_26_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram146_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_26_gram152_run0 : Option (Grid 12) := box19941_26_gram152_run0Rows.map Grid.ofRows
private theorem box19941_26_gram152_run0_eq : (box19941_26_gram146_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731)) = box19941_26_gram152_run0 := by decide +kernel

private theorem box19941_26_gram152_run : box19941_26_gram146_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731) = box19941_26_gram152_run0 :=
  box19941_26_gram152_run0_eq

def box19941_26_gram152 : Tree 12 := .close 7 0xb7a474b1b7a1b74174baa1b4b731
private theorem box19941_26_gram152_checked : box19941_26_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram146_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram152_run (by decide +kernel)

def box19941_26_gram146 : Tree 12 := .split 0 0x0 1 11 (50318914074800) box19941_26_gram147 box19941_26_gram152
private theorem box19941_26_gram146_checked : box19941_26_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram128_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram146_run box19941_26_gram146_left_eq box19941_26_gram146_right_eq box19941_26_gram147_checked box19941_26_gram152_checked

def box19941_26_gram128 : Tree 12 := .split 0 0x0 4 11 (95592158019744) box19941_26_gram129 box19941_26_gram146
private theorem box19941_26_gram128_checked : box19941_26_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram124_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram128_run box19941_26_gram128_left_eq box19941_26_gram128_right_eq box19941_26_gram129_checked box19941_26_gram146_checked

def box19941_26_gram124 : Tree 12 := .split 1 0xa1b4 3 11 (-140865401964690) box19941_26_gram125 box19941_26_gram128
theorem box19941_26_gram124_checked : box19941_26_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram6_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram124_run box19941_26_gram124_left_eq box19941_26_gram124_right_eq box19941_26_gram125_checked box19941_26_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
