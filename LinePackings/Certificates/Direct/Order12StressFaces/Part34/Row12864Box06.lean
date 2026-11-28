module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12864_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12864_6_start : Option (Grid 12) := box12864_6_startRows.map Grid.ofRows
private theorem box12864_6_start_eq : (some (angleStart row12864Pattern row12864Cuts (206004498580110, 206373934487043))) = box12864_6_start := by decide +kernel

private def box12864_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_start.bind (run row12864Orientation.signs 19 0x21303210ba7591a272a12130321075ba8295ba75403121303210a8b785b743b763b4b1732130))).map Grid.toRows)
private def box12864_6_gram0_run0 : Option (Grid 12) := box12864_6_gram0_run0Rows.map Grid.ofRows
private theorem box12864_6_gram0_run0_eq : (box12864_6_start.bind (run row12864Orientation.signs 19 0x21303210ba7591a272a12130321075ba8295ba75403121303210a8b785b743b763b4b1732130)) = box12864_6_gram0_run0 := by decide +kernel

private theorem box12864_6_gram0_run : box12864_6_start.bind (run row12864Orientation.signs 19 0x21303210ba7591a272a12130321075ba8295ba75403121303210a8b785b743b763b4b1732130) = box12864_6_gram0_run0 :=
  box12864_6_gram0_run0_eq

private def box12864_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram0_run0 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box12864_6_gram0_left : Option (Grid 12) := box12864_6_gram0_leftRows.map Grid.ofRows
private theorem box12864_6_gram0_left_eq : splitChild? row12864Orientation.signs box12864_6_gram0_run0 0 0 4 6 (-113219021286511) false = box12864_6_gram0_left := by decide +kernel

private def box12864_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram0_run0 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box12864_6_gram0_right : Option (Grid 12) := box12864_6_gram0_rightRows.map Grid.ofRows
private theorem box12864_6_gram0_right_eq : splitChild? row12864Orientation.signs box12864_6_gram0_run0 0 0 4 6 (-113219021286511) true = box12864_6_gram0_right := by decide +kernel

private def box12864_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram0_left.bind (run row12864Orientation.signs 2 0x63b465a4))).map Grid.toRows)
private def box12864_6_gram1_run0 : Option (Grid 12) := box12864_6_gram1_run0Rows.map Grid.ofRows
private theorem box12864_6_gram1_run0_eq : (box12864_6_gram0_left.bind (run row12864Orientation.signs 2 0x63b465a4)) = box12864_6_gram1_run0 := by decide +kernel

private theorem box12864_6_gram1_run : box12864_6_gram0_left.bind (run row12864Orientation.signs 2 0x63b465a4) = box12864_6_gram1_run0 :=
  box12864_6_gram1_run0_eq

private def box12864_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram1_run0 0 0 5 6 (76712717092019) false).map Grid.toRows)
private def box12864_6_gram1_left : Option (Grid 12) := box12864_6_gram1_leftRows.map Grid.ofRows
private theorem box12864_6_gram1_left_eq : splitChild? row12864Orientation.signs box12864_6_gram1_run0 0 0 5 6 (76712717092019) false = box12864_6_gram1_left := by decide +kernel

private def box12864_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram1_run0 0 0 5 6 (76712717092019) true).map Grid.toRows)
private def box12864_6_gram1_right : Option (Grid 12) := box12864_6_gram1_rightRows.map Grid.ofRows
private theorem box12864_6_gram1_right_eq : splitChild? row12864Orientation.signs box12864_6_gram1_run0 0 0 5 6 (76712717092019) true = box12864_6_gram1_right := by decide +kernel

private def box12864_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram1_left.bind (run row12864Orientation.signs 3 0xb1a265b2b265))).map Grid.toRows)
private def box12864_6_gram2_run0 : Option (Grid 12) := box12864_6_gram2_run0Rows.map Grid.ofRows
private theorem box12864_6_gram2_run0_eq : (box12864_6_gram1_left.bind (run row12864Orientation.signs 3 0xb1a265b2b265)) = box12864_6_gram2_run0 := by decide +kernel

private theorem box12864_6_gram2_run : box12864_6_gram1_left.bind (run row12864Orientation.signs 3 0xb1a265b2b265) = box12864_6_gram2_run0 :=
  box12864_6_gram2_run0_eq

private def box12864_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram2_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box12864_6_gram2_left : Option (Grid 12) := box12864_6_gram2_leftRows.map Grid.ofRows
private theorem box12864_6_gram2_left_eq : splitChild? row12864Orientation.signs box12864_6_gram2_run0 0 0 4 6 (-159796477886777) false = box12864_6_gram2_left := by decide +kernel

private def box12864_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram2_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box12864_6_gram2_right : Option (Grid 12) := box12864_6_gram2_rightRows.map Grid.ofRows
private theorem box12864_6_gram2_right_eq : splitChild? row12864Orientation.signs box12864_6_gram2_run0 0 0 4 6 (-159796477886777) true = box12864_6_gram2_right := by decide +kernel

private def box12864_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram2_left.bind (run row12864Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12864_6_gram3_run0 : Option (Grid 12) := box12864_6_gram3_run0Rows.map Grid.ofRows
private theorem box12864_6_gram3_run0_eq : (box12864_6_gram2_left.bind (run row12864Orientation.signs 1 0xb264)) = box12864_6_gram3_run0 := by decide +kernel

private theorem box12864_6_gram3_run : box12864_6_gram2_left.bind (run row12864Orientation.signs 1 0xb264) = box12864_6_gram3_run0 :=
  box12864_6_gram3_run0_eq

def box12864_6_gram3 : Tree 12 := .close 1 0xb264
private theorem box12864_6_gram3_checked : box12864_6_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box12864_6_gram3_run (by decide +kernel)

private def box12864_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram2_right.bind (run row12864Orientation.signs 28 0xb6212130321061a721b661b4a694a194b162a9212130321021b661b4b164b1a291a22130321021a96194a96491a2a67161b46194a964a654))).map Grid.toRows)
private def box12864_6_gram4_run0 : Option (Grid 12) := box12864_6_gram4_run0Rows.map Grid.ofRows
private theorem box12864_6_gram4_run0_eq : (box12864_6_gram2_right.bind (run row12864Orientation.signs 28 0xb6212130321061a721b661b4a694a194b162a9212130321021b661b4b164b1a291a22130321021a96194a96491a2a67161b46194a964a654)) = box12864_6_gram4_run0 := by decide +kernel

private theorem box12864_6_gram4_run : box12864_6_gram2_right.bind (run row12864Orientation.signs 28 0xb6212130321061a721b661b4a694a194b162a9212130321021b661b4b164b1a291a22130321021a96194a96491a2a67161b46194a964a654) = box12864_6_gram4_run0 :=
  box12864_6_gram4_run0_eq

def box12864_6_gram4 : Tree 12 := .close 28 0xb6212130321061a721b661b4a694a194b162a9212130321021b661b4b164b1a291a22130321021a96194a96491a2a67161b46194a964a654
private theorem box12864_6_gram4_checked : box12864_6_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box12864_6_gram4_run (by decide +kernel)

def box12864_6_gram2 : Tree 12 := .split 3 0xb1a265b2b265 4 6 (-159796477886777) box12864_6_gram3 box12864_6_gram4
private theorem box12864_6_gram2_checked : box12864_6_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12864_6_gram2_run box12864_6_gram2_left_eq box12864_6_gram2_right_eq box12864_6_gram3_checked box12864_6_gram4_checked

private def box12864_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram1_right.bind (run row12864Orientation.signs 14 0x53626352321021a9a9645364a65464535362324043b7746542655364))).map Grid.toRows)
private def box12864_6_gram5_run0 : Option (Grid 12) := box12864_6_gram5_run0Rows.map Grid.ofRows
private theorem box12864_6_gram5_run0_eq : (box12864_6_gram1_right.bind (run row12864Orientation.signs 14 0x53626352321021a9a9645364a65464535362324043b7746542655364)) = box12864_6_gram5_run0 := by decide +kernel

private theorem box12864_6_gram5_run : box12864_6_gram1_right.bind (run row12864Orientation.signs 14 0x53626352321021a9a9645364a65464535362324043b7746542655364) = box12864_6_gram5_run0 :=
  box12864_6_gram5_run0_eq

def box12864_6_gram5 : Tree 12 := .close 14 0x53626352321021a9a9645364a65464535362324043b7746542655364
private theorem box12864_6_gram5_checked : box12864_6_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_6_gram5_run (by decide +kernel)

def box12864_6_gram1 : Tree 12 := .split 2 0x63b465a4 5 6 (76712717092019) box12864_6_gram2 box12864_6_gram5
private theorem box12864_6_gram1_checked : box12864_6_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_6_gram1_run box12864_6_gram1_left_eq box12864_6_gram1_right_eq box12864_6_gram2_checked box12864_6_gram5_checked

private theorem box12864_6_gram6_run : box12864_6_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_6_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_6_gram0_right

private def box12864_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram0_right 0 0 5 6 (103378353052798) false).map Grid.toRows)
private def box12864_6_gram6_left : Option (Grid 12) := box12864_6_gram6_leftRows.map Grid.ofRows
private theorem box12864_6_gram6_left_eq : splitChild? row12864Orientation.signs box12864_6_gram0_right 0 0 5 6 (103378353052798) false = box12864_6_gram6_left := by decide +kernel

private def box12864_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram0_right 0 0 5 6 (103378353052798) true).map Grid.toRows)
private def box12864_6_gram6_right : Option (Grid 12) := box12864_6_gram6_rightRows.map Grid.ofRows
private theorem box12864_6_gram6_right_eq : splitChild? row12864Orientation.signs box12864_6_gram0_right 0 0 5 6 (103378353052798) true = box12864_6_gram6_right := by decide +kernel

private theorem box12864_6_gram7_run : box12864_6_gram6_left.bind (run row12864Orientation.signs 0 0x0) = box12864_6_gram6_left :=
  run_from_zero row12864Orientation.signs 0 box12864_6_gram6_left

private def box12864_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram6_left 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box12864_6_gram7_left : Option (Grid 12) := box12864_6_gram7_leftRows.map Grid.ofRows
private theorem box12864_6_gram7_left_eq : splitChild? row12864Orientation.signs box12864_6_gram6_left 0 0 4 6 (-66641564686245) false = box12864_6_gram7_left := by decide +kernel

private def box12864_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram6_left 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box12864_6_gram7_right : Option (Grid 12) := box12864_6_gram7_rightRows.map Grid.ofRows
private theorem box12864_6_gram7_right_eq : splitChild? row12864Orientation.signs box12864_6_gram6_left 0 0 4 6 (-66641564686245) true = box12864_6_gram7_right := by decide +kernel

private theorem box12864_6_gram8_run : box12864_6_gram7_left.bind (run row12864Orientation.signs 0 0x0) = box12864_6_gram7_left :=
  run_from_zero row12864Orientation.signs 0 box12864_6_gram7_left

private def box12864_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram7_left 0 0 5 6 (61721230569388) false).map Grid.toRows)
private def box12864_6_gram8_left : Option (Grid 12) := box12864_6_gram8_leftRows.map Grid.ofRows
private theorem box12864_6_gram8_left_eq : splitChild? row12864Orientation.signs box12864_6_gram7_left 0 0 5 6 (61721230569388) false = box12864_6_gram8_left := by decide +kernel

private def box12864_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram7_left 0 0 5 6 (61721230569388) true).map Grid.toRows)
private def box12864_6_gram8_right : Option (Grid 12) := box12864_6_gram8_rightRows.map Grid.ofRows
private theorem box12864_6_gram8_right_eq : splitChild? row12864Orientation.signs box12864_6_gram7_left 0 0 5 6 (61721230569388) true = box12864_6_gram8_right := by decide +kernel

private def box12864_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_6_gram9_run0 : Option (Grid 12) := box12864_6_gram9_run0Rows.map Grid.ofRows
private theorem box12864_6_gram9_run0_eq : (box12864_6_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_6_gram9_run0 := by decide +kernel

private theorem box12864_6_gram9_run : box12864_6_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_6_gram9_run0 :=
  box12864_6_gram9_run0_eq

def box12864_6_gram9 : Tree 12 := .close 2 0xb652b265
private theorem box12864_6_gram9_checked : box12864_6_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_6_gram9_run (by decide +kernel)

private theorem box12864_6_gram10_run : box12864_6_gram8_right.bind (run row12864Orientation.signs 0 0x0) = box12864_6_gram8_right :=
  run_from_zero row12864Orientation.signs 0 box12864_6_gram8_right

private def box12864_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram8_right 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box12864_6_gram10_left : Option (Grid 12) := box12864_6_gram10_leftRows.map Grid.ofRows
private theorem box12864_6_gram10_left_eq : splitChild? row12864Orientation.signs box12864_6_gram8_right 0 0 4 6 (-89930292986378) false = box12864_6_gram10_left := by decide +kernel

private def box12864_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram8_right 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box12864_6_gram10_right : Option (Grid 12) := box12864_6_gram10_rightRows.map Grid.ofRows
private theorem box12864_6_gram10_right_eq : splitChild? row12864Orientation.signs box12864_6_gram8_right 0 0 4 6 (-89930292986378) true = box12864_6_gram10_right := by decide +kernel

private def box12864_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram10_left.bind (run row12864Orientation.signs 25 0x21a721a6a29595a4a96472a1a67172617231a921a6212130321021a96194a96491a2a6712130321021a961b46194a964a654))).map Grid.toRows)
private def box12864_6_gram11_run0 : Option (Grid 12) := box12864_6_gram11_run0Rows.map Grid.ofRows
private theorem box12864_6_gram11_run0_eq : (box12864_6_gram10_left.bind (run row12864Orientation.signs 25 0x21a721a6a29595a4a96472a1a67172617231a921a6212130321021a96194a96491a2a6712130321021a961b46194a964a654)) = box12864_6_gram11_run0 := by decide +kernel

private theorem box12864_6_gram11_run : box12864_6_gram10_left.bind (run row12864Orientation.signs 25 0x21a721a6a29595a4a96472a1a67172617231a921a6212130321021a96194a96491a2a6712130321021a961b46194a964a654) = box12864_6_gram11_run0 :=
  box12864_6_gram11_run0_eq

def box12864_6_gram11 : Tree 12 := .close 25 0x21a721a6a29595a4a96472a1a67172617231a921a6212130321021a96194a96491a2a6712130321021a961b46194a964a654
private theorem box12864_6_gram11_checked : box12864_6_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box12864_6_gram11_run (by decide +kernel)

private def box12864_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram10_right.bind (run row12864Orientation.signs 28 0xa95292a1a261a9212130321021a6a964a164916461a2a6712130321021a6a16461a261522130321021a9a9645164a671619491a2a964a654))).map Grid.toRows)
private def box12864_6_gram12_run0 : Option (Grid 12) := box12864_6_gram12_run0Rows.map Grid.ofRows
private theorem box12864_6_gram12_run0_eq : (box12864_6_gram10_right.bind (run row12864Orientation.signs 28 0xa95292a1a261a9212130321021a6a964a164916461a2a6712130321021a6a16461a261522130321021a9a9645164a671619491a2a964a654)) = box12864_6_gram12_run0 := by decide +kernel

private theorem box12864_6_gram12_run : box12864_6_gram10_right.bind (run row12864Orientation.signs 28 0xa95292a1a261a9212130321021a6a964a164916461a2a6712130321021a6a16461a261522130321021a9a9645164a671619491a2a964a654) = box12864_6_gram12_run0 :=
  box12864_6_gram12_run0_eq

def box12864_6_gram12 : Tree 12 := .close 28 0xa95292a1a261a9212130321021a6a964a164916461a2a6712130321021a6a16461a261522130321021a9a9645164a671619491a2a964a654
private theorem box12864_6_gram12_checked : box12864_6_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box12864_6_gram12_run (by decide +kernel)

def box12864_6_gram10 : Tree 12 := .split 0 0x0 4 6 (-89930292986378) box12864_6_gram11 box12864_6_gram12
private theorem box12864_6_gram10_checked : box12864_6_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_6_gram10_run box12864_6_gram10_left_eq box12864_6_gram10_right_eq box12864_6_gram11_checked box12864_6_gram12_checked

def box12864_6_gram8 : Tree 12 := .split 0 0x0 5 6 (61721230569388) box12864_6_gram9 box12864_6_gram10
private theorem box12864_6_gram8_checked : box12864_6_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box12864_6_gram8_run box12864_6_gram8_left_eq box12864_6_gram8_right_eq box12864_6_gram9_checked box12864_6_gram10_checked

private theorem box12864_6_gram13_run : box12864_6_gram7_right.bind (run row12864Orientation.signs 0 0x0) = box12864_6_gram7_right :=
  run_from_zero row12864Orientation.signs 0 box12864_6_gram7_right

private def box12864_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram7_right 0 0 5 6 (61721230569388) false).map Grid.toRows)
private def box12864_6_gram13_left : Option (Grid 12) := box12864_6_gram13_leftRows.map Grid.ofRows
private theorem box12864_6_gram13_left_eq : splitChild? row12864Orientation.signs box12864_6_gram7_right 0 0 5 6 (61721230569388) false = box12864_6_gram13_left := by decide +kernel

private def box12864_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram7_right 0 0 5 6 (61721230569388) true).map Grid.toRows)
private def box12864_6_gram13_right : Option (Grid 12) := box12864_6_gram13_rightRows.map Grid.ofRows
private theorem box12864_6_gram13_right_eq : splitChild? row12864Orientation.signs box12864_6_gram7_right 0 0 5 6 (61721230569388) true = box12864_6_gram13_right := by decide +kernel

private def box12864_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_6_gram14_run0 : Option (Grid 12) := box12864_6_gram14_run0Rows.map Grid.ofRows
private theorem box12864_6_gram14_run0_eq : (box12864_6_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_6_gram14_run0 := by decide +kernel

private theorem box12864_6_gram14_run : box12864_6_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_6_gram14_run0 :=
  box12864_6_gram14_run0_eq

def box12864_6_gram14 : Tree 12 := .close 2 0xb652b265
private theorem box12864_6_gram14_checked : box12864_6_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box12864_6_gram14_run (by decide +kernel)

private def box12864_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram13_right.bind (run row12864Orientation.signs 14 0x32412130324121303241213032412130324121303241432042b6b265))).map Grid.toRows)
private def box12864_6_gram15_run0 : Option (Grid 12) := box12864_6_gram15_run0Rows.map Grid.ofRows
private theorem box12864_6_gram15_run0_eq : (box12864_6_gram13_right.bind (run row12864Orientation.signs 14 0x32412130324121303241213032412130324121303241432042b6b265)) = box12864_6_gram15_run0 := by decide +kernel

private theorem box12864_6_gram15_run : box12864_6_gram13_right.bind (run row12864Orientation.signs 14 0x32412130324121303241213032412130324121303241432042b6b265) = box12864_6_gram15_run0 :=
  box12864_6_gram15_run0_eq

private def box12864_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram15_run0 0 0 4 6 (-43352836386112) false).map Grid.toRows)
private def box12864_6_gram15_left : Option (Grid 12) := box12864_6_gram15_leftRows.map Grid.ofRows
private theorem box12864_6_gram15_left_eq : splitChild? row12864Orientation.signs box12864_6_gram15_run0 0 0 4 6 (-43352836386112) false = box12864_6_gram15_left := by decide +kernel

private def box12864_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram15_run0 0 0 4 6 (-43352836386112) true).map Grid.toRows)
private def box12864_6_gram15_right : Option (Grid 12) := box12864_6_gram15_rightRows.map Grid.ofRows
private theorem box12864_6_gram15_right_eq : splitChild? row12864Orientation.signs box12864_6_gram15_run0 0 0 4 6 (-43352836386112) true = box12864_6_gram15_right := by decide +kernel

private def box12864_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram15_left.bind (run row12864Orientation.signs 32 0x85b686b5869565a485738753536275a1a671321063a785b621a665a45364a16461a25162a671a3212130321021a6869565a4a1645164a6712130321061a721a651a46194a16491a2a67161a76194a964a16491a2a67161a761b46194a964a654b1a291a22130))).map Grid.toRows)
private def box12864_6_gram16_run0 : Option (Grid 12) := box12864_6_gram16_run0Rows.map Grid.ofRows
private theorem box12864_6_gram16_run0_eq : (box12864_6_gram15_left.bind (run row12864Orientation.signs 32 0x85b686b5869565a485738753536275a1a671321063a785b621a665a45364a16461a25162a671a3212130321021a6869565a4a1645164a6712130321061a721a651a46194a16491a2a67161a76194a964a16491a2a67161a761b46194a964a654b1a291a22130)) = box12864_6_gram16_run0 := by decide +kernel

private def box12864_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram16_run0.bind (run row12864Orientation.signs 19 0x85b686b5869565a485738753536275a1a671321063a785b621a665a45364a16461a25162a671))).map Grid.toRows)
private def box12864_6_gram16_run32 : Option (Grid 12) := box12864_6_gram16_run32Rows.map Grid.ofRows
private theorem box12864_6_gram16_run32_eq : (box12864_6_gram16_run0.bind (run row12864Orientation.signs 19 0x85b686b5869565a485738753536275a1a671321063a785b621a665a45364a16461a25162a671)) = box12864_6_gram16_run32 := by decide +kernel

private theorem box12864_6_gram16_run : box12864_6_gram15_left.bind (run row12864Orientation.signs 51 0x85b686b5869565a485738753536275a1a671321063a785b621a665a45364a16461a25162a671a3212130321021a6869565a4a1645164a6712130321061a721a651a46194a16491a2a67161a76194a964a16491a2a67161a761b46194a964a654b1a291a22130) = box12864_6_gram16_run32 :=
  run_from_eq row12864Orientation.signs 32 19 0x85b686b5869565a485738753536275a1a671321063a785b621a665a45364a16461a25162a671a3212130321021a6869565a4a1645164a6712130321061a721a651a46194a16491a2a67161a76194a964a16491a2a67161a761b46194a964a654b1a291a22130 box12864_6_gram16_run0_eq (box12864_6_gram16_run32_eq)

def box12864_6_gram16 : Tree 12 := .close 51 0x85b686b5869565a485738753536275a1a671321063a785b621a665a45364a16461a25162a671a3212130321021a6869565a4a1645164a6712130321061a721a651a46194a16491a2a67161a76194a964a16491a2a67161a761b46194a964a654b1a291a22130
private theorem box12864_6_gram16_checked : box12864_6_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box12864_6_gram16_run (by decide +kernel)

private def box12864_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram15_right.bind (run row12864Orientation.signs 32 0x63a760435062913275a14031a321214021304320321063a793644031a32140212140213043203241904140314021214021304320516487b3b0436043b06232414031402121304320512063a76043506232414031a3212140213043206043324140312130432063a761a761b4b1a232414031a321213043204265324140312130432042b674a695a46194a964b3645364a6544031))).map Grid.toRows)
private def box12864_6_gram17_run0 : Option (Grid 12) := box12864_6_gram17_run0Rows.map Grid.ofRows
private theorem box12864_6_gram17_run0_eq : (box12864_6_gram15_right.bind (run row12864Orientation.signs 32 0x63a760435062913275a14031a321214021304320321063a793644031a32140212140213043203241904140314021214021304320516487b3b0436043b06232414031402121304320512063a76043506232414031a3212140213043206043324140312130432063a761a761b4b1a232414031a321213043204265324140312130432042b674a695a46194a964b3645364a6544031)) = box12864_6_gram17_run0 := by decide +kernel

private def box12864_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram17_run0.bind (run row12864Orientation.signs 32 0x63a760435062913275a14031a321214021304320321063a793644031a32140212140213043203241904140314021214021304320516487b3b0436043b06232414031402121304320512063a76043506232414031))).map Grid.toRows)
private def box12864_6_gram17_run32 : Option (Grid 12) := box12864_6_gram17_run32Rows.map Grid.ofRows
private theorem box12864_6_gram17_run32_eq : (box12864_6_gram17_run0.bind (run row12864Orientation.signs 32 0x63a760435062913275a14031a321214021304320321063a793644031a32140212140213043203241904140314021214021304320516487b3b0436043b06232414031402121304320512063a76043506232414031)) = box12864_6_gram17_run32 := by decide +kernel

private def box12864_6_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram17_run32.bind (run row12864Orientation.signs 10 0x63a760435062913275a14031a321214021304320))).map Grid.toRows)
private def box12864_6_gram17_run64 : Option (Grid 12) := box12864_6_gram17_run64Rows.map Grid.ofRows
private theorem box12864_6_gram17_run64_eq : (box12864_6_gram17_run32.bind (run row12864Orientation.signs 10 0x63a760435062913275a14031a321214021304320)) = box12864_6_gram17_run64 := by decide +kernel

private theorem box12864_6_gram17_run : box12864_6_gram15_right.bind (run row12864Orientation.signs 74 0x63a760435062913275a14031a321214021304320321063a793644031a32140212140213043203241904140314021214021304320516487b3b0436043b06232414031402121304320512063a76043506232414031a3212140213043206043324140312130432063a761a761b4b1a232414031a321213043204265324140312130432042b674a695a46194a964b3645364a6544031) = box12864_6_gram17_run64 :=
  run_from_eq row12864Orientation.signs 32 42 0x63a760435062913275a14031a321214021304320321063a793644031a32140212140213043203241904140314021214021304320516487b3b0436043b06232414031402121304320512063a76043506232414031a3212140213043206043324140312130432063a761a761b4b1a232414031a321213043204265324140312130432042b674a695a46194a964b3645364a6544031 box12864_6_gram17_run0_eq (run_from_eq row12864Orientation.signs 32 10 0x63a760435062913275a14031a321214021304320321063a793644031a32140212140213043203241904140314021214021304320516487b3b0436043b06232414031402121304320512063a76043506232414031 box12864_6_gram17_run32_eq (box12864_6_gram17_run64_eq))

private def box12864_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram17_run64 0 0 5 6 (82549791811093) false).map Grid.toRows)
private def box12864_6_gram17_left : Option (Grid 12) := box12864_6_gram17_leftRows.map Grid.ofRows
private theorem box12864_6_gram17_left_eq : splitChild? row12864Orientation.signs box12864_6_gram17_run64 0 0 5 6 (82549791811093) false = box12864_6_gram17_left := by decide +kernel

private def box12864_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram17_run64 0 0 5 6 (82549791811093) true).map Grid.toRows)
private def box12864_6_gram17_right : Option (Grid 12) := box12864_6_gram17_rightRows.map Grid.ofRows
private theorem box12864_6_gram17_right_eq : splitChild? row12864Orientation.signs box12864_6_gram17_run64 0 0 5 6 (82549791811093) true = box12864_6_gram17_right := by decide +kernel

private def box12864_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram17_left.bind (run row12864Orientation.signs 28 0xb783b392324187b0b980b950213043203210b0987095b97590759765b26542659065b9a495a4a96497649364a65450629051705121404320))).map Grid.toRows)
private def box12864_6_gram18_run0 : Option (Grid 12) := box12864_6_gram18_run0Rows.map Grid.ofRows
private theorem box12864_6_gram18_run0_eq : (box12864_6_gram17_left.bind (run row12864Orientation.signs 28 0xb783b392324187b0b980b950213043203210b0987095b97590759765b26542659065b9a495a4a96497649364a65450629051705121404320)) = box12864_6_gram18_run0 := by decide +kernel

private theorem box12864_6_gram18_run : box12864_6_gram17_left.bind (run row12864Orientation.signs 28 0xb783b392324187b0b980b950213043203210b0987095b97590759765b26542659065b9a495a4a96497649364a65450629051705121404320) = box12864_6_gram18_run0 :=
  box12864_6_gram18_run0_eq

def box12864_6_gram18 : Tree 12 := .close 28 0xb783b392324187b0b980b950213043203210b0987095b97590759765b26542659065b9a495a4a96497649364a65450629051705121404320
private theorem box12864_6_gram18_checked : box12864_6_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box12864_6_gram18_run (by decide +kernel)

private def box12864_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram17_right.bind (run row12864Orientation.signs 15 0x758085708750508785b686b5869587b38573536250627051b34043203210))).map Grid.toRows)
private def box12864_6_gram19_run0 : Option (Grid 12) := box12864_6_gram19_run0Rows.map Grid.ofRows
private theorem box12864_6_gram19_run0_eq : (box12864_6_gram17_right.bind (run row12864Orientation.signs 15 0x758085708750508785b686b5869587b38573536250627051b34043203210)) = box12864_6_gram19_run0 := by decide +kernel

private theorem box12864_6_gram19_run : box12864_6_gram17_right.bind (run row12864Orientation.signs 15 0x758085708750508785b686b5869587b38573536250627051b34043203210) = box12864_6_gram19_run0 :=
  box12864_6_gram19_run0_eq

def box12864_6_gram19 : Tree 12 := .close 15 0x758085708750508785b686b5869587b38573536250627051b34043203210
private theorem box12864_6_gram19_checked : box12864_6_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box12864_6_gram19_run (by decide +kernel)

def box12864_6_gram17 : Tree 12 := .split 74 0x63a760435062913275a14031a321214021304320321063a793644031a32140212140213043203241904140314021214021304320516487b3b0436043b06232414031402121304320512063a76043506232414031a3212140213043206043324140312130432063a761a761b4b1a232414031a321213043204265324140312130432042b674a695a46194a964b3645364a6544031 5 6 (82549791811093) box12864_6_gram18 box12864_6_gram19
private theorem box12864_6_gram17_checked : box12864_6_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box12864_6_gram17_run box12864_6_gram17_left_eq box12864_6_gram17_right_eq box12864_6_gram18_checked box12864_6_gram19_checked

def box12864_6_gram15 : Tree 12 := .split 14 0x32412130324121303241213032412130324121303241432042b6b265 4 6 (-43352836386112) box12864_6_gram16 box12864_6_gram17
private theorem box12864_6_gram15_checked : box12864_6_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box12864_6_gram15_run box12864_6_gram15_left_eq box12864_6_gram15_right_eq box12864_6_gram16_checked box12864_6_gram17_checked

def box12864_6_gram13 : Tree 12 := .split 0 0x0 5 6 (61721230569388) box12864_6_gram14 box12864_6_gram15
private theorem box12864_6_gram13_checked : box12864_6_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box12864_6_gram13_run box12864_6_gram13_left_eq box12864_6_gram13_right_eq box12864_6_gram14_checked box12864_6_gram15_checked

def box12864_6_gram7 : Tree 12 := .split 0 0x0 4 6 (-66641564686245) box12864_6_gram8 box12864_6_gram13
private theorem box12864_6_gram7_checked : box12864_6_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box12864_6_gram7_run box12864_6_gram7_left_eq box12864_6_gram7_right_eq box12864_6_gram8_checked box12864_6_gram13_checked

private def box12864_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram6_right.bind (run row12864Orientation.signs 1 0x8695))).map Grid.toRows)
private def box12864_6_gram20_run0 : Option (Grid 12) := box12864_6_gram20_run0Rows.map Grid.ofRows
private theorem box12864_6_gram20_run0_eq : (box12864_6_gram6_right.bind (run row12864Orientation.signs 1 0x8695)) = box12864_6_gram20_run0 := by decide +kernel

private theorem box12864_6_gram20_run : box12864_6_gram6_right.bind (run row12864Orientation.signs 1 0x8695) = box12864_6_gram20_run0 :=
  box12864_6_gram20_run0_eq

private def box12864_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram20_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box12864_6_gram20_left : Option (Grid 12) := box12864_6_gram20_leftRows.map Grid.ofRows
private theorem box12864_6_gram20_left_eq : splitChild? row12864Orientation.signs box12864_6_gram20_run0 0 0 4 6 (-66641564686245) false = box12864_6_gram20_left := by decide +kernel

private def box12864_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram20_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box12864_6_gram20_right : Option (Grid 12) := box12864_6_gram20_rightRows.map Grid.ofRows
private theorem box12864_6_gram20_right_eq : splitChild? row12864Orientation.signs box12864_6_gram20_run0 0 0 4 6 (-66641564686245) true = box12864_6_gram20_right := by decide +kernel

private def box12864_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram20_left.bind (run row12864Orientation.signs 29 0x321051b774a575a46354b1a291a253622130321074a5ba7575a42130321074a575a451642130321021a974a57465b26563b465a46194a964a654))).map Grid.toRows)
private def box12864_6_gram21_run0 : Option (Grid 12) := box12864_6_gram21_run0Rows.map Grid.ofRows
private theorem box12864_6_gram21_run0_eq : (box12864_6_gram20_left.bind (run row12864Orientation.signs 29 0x321051b774a575a46354b1a291a253622130321074a5ba7575a42130321074a575a451642130321021a974a57465b26563b465a46194a964a654)) = box12864_6_gram21_run0 := by decide +kernel

private theorem box12864_6_gram21_run : box12864_6_gram20_left.bind (run row12864Orientation.signs 29 0x321051b774a575a46354b1a291a253622130321074a5ba7575a42130321074a575a451642130321021a974a57465b26563b465a46194a964a654) = box12864_6_gram21_run0 :=
  box12864_6_gram21_run0_eq

private def box12864_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram21_run0 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box12864_6_gram21_left : Option (Grid 12) := box12864_6_gram21_leftRows.map Grid.ofRows
private theorem box12864_6_gram21_left_eq : splitChild? row12864Orientation.signs box12864_6_gram21_run0 0 0 4 6 (-89930292986378) false = box12864_6_gram21_left := by decide +kernel

private def box12864_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram21_run0 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box12864_6_gram21_right : Option (Grid 12) := box12864_6_gram21_rightRows.map Grid.ofRows
private theorem box12864_6_gram21_right_eq : splitChild? row12864Orientation.signs box12864_6_gram21_run0 0 0 4 6 (-89930292986378) true = box12864_6_gram21_right := by decide +kernel

private def box12864_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram21_left.bind (run row12864Orientation.signs 3 0x74a574657564))).map Grid.toRows)
private def box12864_6_gram22_run0 : Option (Grid 12) := box12864_6_gram22_run0Rows.map Grid.ofRows
private theorem box12864_6_gram22_run0_eq : (box12864_6_gram21_left.bind (run row12864Orientation.signs 3 0x74a574657564)) = box12864_6_gram22_run0 := by decide +kernel

private theorem box12864_6_gram22_run : box12864_6_gram21_left.bind (run row12864Orientation.signs 3 0x74a574657564) = box12864_6_gram22_run0 :=
  box12864_6_gram22_run0_eq

def box12864_6_gram22 : Tree 12 := .close 3 0x74a574657564
private theorem box12864_6_gram22_checked : box12864_6_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box12864_6_gram22_run (by decide +kernel)

private def box12864_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram21_right.bind (run row12864Orientation.signs 10 0x6532321021a665a461945364a654635453626152))).map Grid.toRows)
private def box12864_6_gram23_run0 : Option (Grid 12) := box12864_6_gram23_run0Rows.map Grid.ofRows
private theorem box12864_6_gram23_run0_eq : (box12864_6_gram21_right.bind (run row12864Orientation.signs 10 0x6532321021a665a461945364a654635453626152)) = box12864_6_gram23_run0 := by decide +kernel

private theorem box12864_6_gram23_run : box12864_6_gram21_right.bind (run row12864Orientation.signs 10 0x6532321021a665a461945364a654635453626152) = box12864_6_gram23_run0 :=
  box12864_6_gram23_run0_eq

def box12864_6_gram23 : Tree 12 := .close 10 0x6532321021a665a461945364a654635453626152
private theorem box12864_6_gram23_checked : box12864_6_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box12864_6_gram23_run (by decide +kernel)

def box12864_6_gram21 : Tree 12 := .split 29 0x321051b774a575a46354b1a291a253622130321074a5ba7575a42130321074a575a451642130321021a974a57465b26563b465a46194a964a654 4 6 (-89930292986378) box12864_6_gram22 box12864_6_gram23
private theorem box12864_6_gram21_checked : box12864_6_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box12864_6_gram21_run box12864_6_gram21_left_eq box12864_6_gram21_right_eq box12864_6_gram22_checked box12864_6_gram23_checked

private def box12864_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram20_right.bind (run row12864Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box12864_6_gram24_run0 : Option (Grid 12) := box12864_6_gram24_run0Rows.map Grid.ofRows
private theorem box12864_6_gram24_run0_eq : (box12864_6_gram20_right.bind (run row12864Orientation.signs 1 0x65a4)) = box12864_6_gram24_run0 := by decide +kernel

private theorem box12864_6_gram24_run : box12864_6_gram20_right.bind (run row12864Orientation.signs 1 0x65a4) = box12864_6_gram24_run0 :=
  box12864_6_gram24_run0_eq

private def box12864_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram24_run0 0 0 5 6 (137741263038735) false).map Grid.toRows)
private def box12864_6_gram24_left : Option (Grid 12) := box12864_6_gram24_leftRows.map Grid.ofRows
private theorem box12864_6_gram24_left_eq : splitChild? row12864Orientation.signs box12864_6_gram24_run0 0 0 5 6 (137741263038735) false = box12864_6_gram24_left := by decide +kernel

private def box12864_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram24_run0 0 0 5 6 (137741263038735) true).map Grid.toRows)
private def box12864_6_gram24_right : Option (Grid 12) := box12864_6_gram24_rightRows.map Grid.ofRows
private theorem box12864_6_gram24_right_eq : splitChild? row12864Orientation.signs box12864_6_gram24_run0 0 0 5 6 (137741263038735) true = box12864_6_gram24_right := by decide +kernel

private def box12864_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram24_left.bind (run row12864Orientation.signs 3 0x85b682b6b265))).map Grid.toRows)
private def box12864_6_gram25_run0 : Option (Grid 12) := box12864_6_gram25_run0Rows.map Grid.ofRows
private theorem box12864_6_gram25_run0_eq : (box12864_6_gram24_left.bind (run row12864Orientation.signs 3 0x85b682b6b265)) = box12864_6_gram25_run0 := by decide +kernel

private theorem box12864_6_gram25_run : box12864_6_gram24_left.bind (run row12864Orientation.signs 3 0x85b682b6b265) = box12864_6_gram25_run0 :=
  box12864_6_gram25_run0_eq

private def box12864_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram25_run0 0 0 4 6 (-43352836386112) false).map Grid.toRows)
private def box12864_6_gram25_left : Option (Grid 12) := box12864_6_gram25_leftRows.map Grid.ofRows
private theorem box12864_6_gram25_left_eq : splitChild? row12864Orientation.signs box12864_6_gram25_run0 0 0 4 6 (-43352836386112) false = box12864_6_gram25_left := by decide +kernel

private def box12864_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram25_run0 0 0 4 6 (-43352836386112) true).map Grid.toRows)
private def box12864_6_gram25_right : Option (Grid 12) := box12864_6_gram25_rightRows.map Grid.ofRows
private theorem box12864_6_gram25_right_eq : splitChild? row12864Orientation.signs box12864_6_gram25_run0 0 0 4 6 (-43352836386112) true = box12864_6_gram25_right := by decide +kernel

private def box12864_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram25_left.bind (run row12864Orientation.signs 9 0x51b7b1a25164619491a2a964b3645364a654))).map Grid.toRows)
private def box12864_6_gram26_run0 : Option (Grid 12) := box12864_6_gram26_run0Rows.map Grid.ofRows
private theorem box12864_6_gram26_run0_eq : (box12864_6_gram25_left.bind (run row12864Orientation.signs 9 0x51b7b1a25164619491a2a964b3645364a654)) = box12864_6_gram26_run0 := by decide +kernel

private theorem box12864_6_gram26_run : box12864_6_gram25_left.bind (run row12864Orientation.signs 9 0x51b7b1a25164619491a2a964b3645364a654) = box12864_6_gram26_run0 :=
  box12864_6_gram26_run0_eq

private def box12864_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram26_run0 0 0 5 6 (120559808045766) false).map Grid.toRows)
private def box12864_6_gram26_left : Option (Grid 12) := box12864_6_gram26_leftRows.map Grid.ofRows
private theorem box12864_6_gram26_left_eq : splitChild? row12864Orientation.signs box12864_6_gram26_run0 0 0 5 6 (120559808045766) false = box12864_6_gram26_left := by decide +kernel

private def box12864_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_6_gram26_run0 0 0 5 6 (120559808045766) true).map Grid.toRows)
private def box12864_6_gram26_right : Option (Grid 12) := box12864_6_gram26_rightRows.map Grid.ofRows
private theorem box12864_6_gram26_right_eq : splitChild? row12864Orientation.signs box12864_6_gram26_run0 0 0 5 6 (120559808045766) true = box12864_6_gram26_right := by decide +kernel

private def box12864_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram26_left.bind (run row12864Orientation.signs 32 0x312021b632b5b18381a2a89253626152b342324121304320321051b782b621a66395a164b1a253626152324140312130432051b7426563b4b1a232414031432042b6b465b265a9645164a654))).map Grid.toRows)
private def box12864_6_gram27_run0 : Option (Grid 12) := box12864_6_gram27_run0Rows.map Grid.ofRows
private theorem box12864_6_gram27_run0_eq : (box12864_6_gram26_left.bind (run row12864Orientation.signs 32 0x312021b632b5b18381a2a89253626152b342324121304320321051b782b621a66395a164b1a253626152324140312130432051b7426563b4b1a232414031432042b6b465b265a9645164a654)) = box12864_6_gram27_run0 := by decide +kernel

private def box12864_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram27_run0.bind (run row12864Orientation.signs 6 0x312021b632b5b18381a2a892))).map Grid.toRows)
private def box12864_6_gram27_run32 : Option (Grid 12) := box12864_6_gram27_run32Rows.map Grid.ofRows
private theorem box12864_6_gram27_run32_eq : (box12864_6_gram27_run0.bind (run row12864Orientation.signs 6 0x312021b632b5b18381a2a892)) = box12864_6_gram27_run32 := by decide +kernel

private theorem box12864_6_gram27_run : box12864_6_gram26_left.bind (run row12864Orientation.signs 38 0x312021b632b5b18381a2a89253626152b342324121304320321051b782b621a66395a164b1a253626152324140312130432051b7426563b4b1a232414031432042b6b465b265a9645164a654) = box12864_6_gram27_run32 :=
  run_from_eq row12864Orientation.signs 32 6 0x312021b632b5b18381a2a89253626152b342324121304320321051b782b621a66395a164b1a253626152324140312130432051b7426563b4b1a232414031432042b6b465b265a9645164a654 box12864_6_gram27_run0_eq (box12864_6_gram27_run32_eq)

def box12864_6_gram27 : Tree 12 := .close 38 0x312021b632b5b18381a2a89253626152b342324121304320321051b782b621a66395a164b1a253626152324140312130432051b7426563b4b1a232414031432042b6b465b265a9645164a654
private theorem box12864_6_gram27_checked : box12864_6_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box12864_6_gram27_run (by decide +kernel)

private def box12864_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram26_right.bind (run row12864Orientation.signs 11 0x823121308120321082b621a686b58695b265a6546152))).map Grid.toRows)
private def box12864_6_gram28_run0 : Option (Grid 12) := box12864_6_gram28_run0Rows.map Grid.ofRows
private theorem box12864_6_gram28_run0_eq : (box12864_6_gram26_right.bind (run row12864Orientation.signs 11 0x823121308120321082b621a686b58695b265a6546152)) = box12864_6_gram28_run0 := by decide +kernel

private theorem box12864_6_gram28_run : box12864_6_gram26_right.bind (run row12864Orientation.signs 11 0x823121308120321082b621a686b58695b265a6546152) = box12864_6_gram28_run0 :=
  box12864_6_gram28_run0_eq

def box12864_6_gram28 : Tree 12 := .close 11 0x823121308120321082b621a686b58695b265a6546152
private theorem box12864_6_gram28_checked : box12864_6_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box12864_6_gram28_run (by decide +kernel)

def box12864_6_gram26 : Tree 12 := .split 9 0x51b7b1a25164619491a2a964b3645364a654 5 6 (120559808045766) box12864_6_gram27 box12864_6_gram28
private theorem box12864_6_gram26_checked : box12864_6_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box12864_6_gram26_run box12864_6_gram26_left_eq box12864_6_gram26_right_eq box12864_6_gram27_checked box12864_6_gram28_checked

private def box12864_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram25_right.bind (run row12864Orientation.signs 32 0x8250508785b682b686b5869570858075857387535362506275a1324182317580215082302130512063958753604381a253627062506232412130432063956043536232414031213043206395536232414031213043206395536232414031213043204265a89232414031432042b6a9645364))).map Grid.toRows)
private def box12864_6_gram29_run0 : Option (Grid 12) := box12864_6_gram29_run0Rows.map Grid.ofRows
private theorem box12864_6_gram29_run0_eq : (box12864_6_gram25_right.bind (run row12864Orientation.signs 32 0x8250508785b682b686b5869570858075857387535362506275a1324182317580215082302130512063958753604381a253627062506232412130432063956043536232414031213043206395536232414031213043206395536232414031213043204265a89232414031432042b6a9645364)) = box12864_6_gram29_run0 := by decide +kernel

private def box12864_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram29_run0.bind (run row12864Orientation.signs 25 0x8250508785b682b686b5869570858075857387535362506275a1324182317580215082302130512063958753604381a25362))).map Grid.toRows)
private def box12864_6_gram29_run32 : Option (Grid 12) := box12864_6_gram29_run32Rows.map Grid.ofRows
private theorem box12864_6_gram29_run32_eq : (box12864_6_gram29_run0.bind (run row12864Orientation.signs 25 0x8250508785b682b686b5869570858075857387535362506275a1324182317580215082302130512063958753604381a25362)) = box12864_6_gram29_run32 := by decide +kernel

private theorem box12864_6_gram29_run : box12864_6_gram25_right.bind (run row12864Orientation.signs 57 0x8250508785b682b686b5869570858075857387535362506275a1324182317580215082302130512063958753604381a253627062506232412130432063956043536232414031213043206395536232414031213043206395536232414031213043204265a89232414031432042b6a9645364) = box12864_6_gram29_run32 :=
  run_from_eq row12864Orientation.signs 32 25 0x8250508785b682b686b5869570858075857387535362506275a1324182317580215082302130512063958753604381a253627062506232412130432063956043536232414031213043206395536232414031213043206395536232414031213043204265a89232414031432042b6a9645364 box12864_6_gram29_run0_eq (box12864_6_gram29_run32_eq)

def box12864_6_gram29 : Tree 12 := .close 57 0x8250508785b682b686b5869570858075857387535362506275a1324182317580215082302130512063958753604381a253627062506232412130432063956043536232414031213043206395536232414031213043206395536232414031213043204265a89232414031432042b6a9645364
private theorem box12864_6_gram29_checked : box12864_6_gram29.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box12864_6_gram29_run (by decide +kernel)

def box12864_6_gram25 : Tree 12 := .split 3 0x85b682b6b265 4 6 (-43352836386112) box12864_6_gram26 box12864_6_gram29
private theorem box12864_6_gram25_checked : box12864_6_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box12864_6_gram25_run box12864_6_gram25_left_eq box12864_6_gram25_right_eq box12864_6_gram26_checked box12864_6_gram29_checked

private def box12864_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_6_gram24_right.bind (run row12864Orientation.signs 14 0x81328231823021308120321082b7218782b6879672b586959765b265))).map Grid.toRows)
private def box12864_6_gram30_run0 : Option (Grid 12) := box12864_6_gram30_run0Rows.map Grid.ofRows
private theorem box12864_6_gram30_run0_eq : (box12864_6_gram24_right.bind (run row12864Orientation.signs 14 0x81328231823021308120321082b7218782b6879672b586959765b265)) = box12864_6_gram30_run0 := by decide +kernel

private theorem box12864_6_gram30_run : box12864_6_gram24_right.bind (run row12864Orientation.signs 14 0x81328231823021308120321082b7218782b6879672b586959765b265) = box12864_6_gram30_run0 :=
  box12864_6_gram30_run0_eq

def box12864_6_gram30 : Tree 12 := .close 14 0x81328231823021308120321082b7218782b6879672b586959765b265
private theorem box12864_6_gram30_checked : box12864_6_gram30.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box12864_6_gram30_run (by decide +kernel)

def box12864_6_gram24 : Tree 12 := .split 1 0x65a4 5 6 (137741263038735) box12864_6_gram25 box12864_6_gram30
private theorem box12864_6_gram24_checked : box12864_6_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box12864_6_gram24_run box12864_6_gram24_left_eq box12864_6_gram24_right_eq box12864_6_gram25_checked box12864_6_gram30_checked

def box12864_6_gram20 : Tree 12 := .split 1 0x8695 4 6 (-66641564686245) box12864_6_gram21 box12864_6_gram24
private theorem box12864_6_gram20_checked : box12864_6_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_6_gram20_run box12864_6_gram20_left_eq box12864_6_gram20_right_eq box12864_6_gram21_checked box12864_6_gram24_checked

def box12864_6_gram6 : Tree 12 := .split 0 0x0 5 6 (103378353052798) box12864_6_gram7 box12864_6_gram20
private theorem box12864_6_gram6_checked : box12864_6_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_6_gram6_run box12864_6_gram6_left_eq box12864_6_gram6_right_eq box12864_6_gram7_checked box12864_6_gram20_checked

def box12864_6_gram0 : Tree 12 := .split 19 0x21303210ba7591a272a12130321075ba8295ba75403121303210a8b785b743b763b4b1732130 4 6 (-113219021286511) box12864_6_gram1 box12864_6_gram6
private theorem box12864_6_gram0_checked : box12864_6_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_6_start = true :=
  Tree.checkToFrom_split_eq box12864_6_gram0_run box12864_6_gram0_left_eq box12864_6_gram0_right_eq box12864_6_gram1_checked box12864_6_gram6_checked

def box12864_6 : CoherenceTree 12 := .box box12864_6_gram0

theorem box12864_6_checked : box12864_6.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12864_6_gram0)
    box12864_6_start_eq box12864_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
