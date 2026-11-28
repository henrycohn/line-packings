module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12587_6_start : Option (Grid 12) := box12587_6_startRows.map Grid.ofRows
private theorem box12587_6_start_eq : (some (angleStart row12587Pattern row12587Cuts (206004498580110, 206373934487043))) = box12587_6_start := by decide +kernel

private def box12587_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_start.bind (run row12587Orientation.signs 16 0x914365a240313240439842a5a2659843403132104398a386984365a243812130))).map Grid.toRows)
private def box12587_6_gram0_run0 : Option (Grid 12) := box12587_6_gram0_run0Rows.map Grid.ofRows
private theorem box12587_6_gram0_run0_eq : (box12587_6_start.bind (run row12587Orientation.signs 16 0x914365a240313240439842a5a2659843403132104398a386984365a243812130)) = box12587_6_gram0_run0 := by decide +kernel

private theorem box12587_6_gram0_run : box12587_6_start.bind (run row12587Orientation.signs 16 0x914365a240313240439842a5a2659843403132104398a386984365a243812130) = box12587_6_gram0_run0 :=
  box12587_6_gram0_run0_eq

private def box12587_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram0_run0 0 0 3 10 (-118102107965449) false).map Grid.toRows)
private def box12587_6_gram0_left : Option (Grid 12) := box12587_6_gram0_leftRows.map Grid.ofRows
private theorem box12587_6_gram0_left_eq : splitChild? row12587Orientation.signs box12587_6_gram0_run0 0 0 3 10 (-118102107965449) false = box12587_6_gram0_left := by decide +kernel

private def box12587_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram0_run0 0 0 3 10 (-118102107965449) true).map Grid.toRows)
private def box12587_6_gram0_right : Option (Grid 12) := box12587_6_gram0_rightRows.map Grid.ofRows
private theorem box12587_6_gram0_right_eq : splitChild? row12587Orientation.signs box12587_6_gram0_run0 0 0 3 10 (-118102107965449) true = box12587_6_gram0_right := by decide +kernel

private theorem box12587_6_gram1_run : box12587_6_gram0_left.bind (run row12587Orientation.signs 0 0x0) = box12587_6_gram0_left :=
  run_from_zero row12587Orientation.signs 0 box12587_6_gram0_left

private def box12587_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram0_left 0 0 3 10 (-162238021226246) false).map Grid.toRows)
private def box12587_6_gram1_left : Option (Grid 12) := box12587_6_gram1_leftRows.map Grid.ofRows
private theorem box12587_6_gram1_left_eq : splitChild? row12587Orientation.signs box12587_6_gram0_left 0 0 3 10 (-162238021226246) false = box12587_6_gram1_left := by decide +kernel

private def box12587_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram0_left 0 0 3 10 (-162238021226246) true).map Grid.toRows)
private def box12587_6_gram1_right : Option (Grid 12) := box12587_6_gram1_rightRows.map Grid.ofRows
private theorem box12587_6_gram1_right_eq : splitChild? row12587Orientation.signs box12587_6_gram0_left 0 0 3 10 (-162238021226246) true = box12587_6_gram1_right := by decide +kernel

private def box12587_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram1_left.bind (run row12587Orientation.signs 8 0x64a542a5a2656597817396ba87a3a943))).map Grid.toRows)
private def box12587_6_gram2_run0 : Option (Grid 12) := box12587_6_gram2_run0Rows.map Grid.ofRows
private theorem box12587_6_gram2_run0_eq : (box12587_6_gram1_left.bind (run row12587Orientation.signs 8 0x64a542a5a2656597817396ba87a3a943)) = box12587_6_gram2_run0 := by decide +kernel

private theorem box12587_6_gram2_run : box12587_6_gram1_left.bind (run row12587Orientation.signs 8 0x64a542a5a2656597817396ba87a3a943) = box12587_6_gram2_run0 :=
  box12587_6_gram2_run0_eq

private def box12587_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram2_run0 0 0 3 4 (46629766676452) false).map Grid.toRows)
private def box12587_6_gram2_left : Option (Grid 12) := box12587_6_gram2_leftRows.map Grid.ofRows
private theorem box12587_6_gram2_left_eq : splitChild? row12587Orientation.signs box12587_6_gram2_run0 0 0 3 4 (46629766676452) false = box12587_6_gram2_left := by decide +kernel

private def box12587_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram2_run0 0 0 3 4 (46629766676452) true).map Grid.toRows)
private def box12587_6_gram2_right : Option (Grid 12) := box12587_6_gram2_rightRows.map Grid.ofRows
private theorem box12587_6_gram2_right_eq : splitChild? row12587Orientation.signs box12587_6_gram2_run0 0 0 3 4 (46629766676452) true = box12587_6_gram2_right := by decide +kernel

private def box12587_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram2_left.bind (run row12587Orientation.signs 10 0x61527081213061a7519471839143814340313240))).map Grid.toRows)
private def box12587_6_gram3_run0 : Option (Grid 12) := box12587_6_gram3_run0Rows.map Grid.ofRows
private theorem box12587_6_gram3_run0_eq : (box12587_6_gram2_left.bind (run row12587Orientation.signs 10 0x61527081213061a7519471839143814340313240)) = box12587_6_gram3_run0 := by decide +kernel

private theorem box12587_6_gram3_run : box12587_6_gram2_left.bind (run row12587Orientation.signs 10 0x61527081213061a7519471839143814340313240) = box12587_6_gram3_run0 :=
  box12587_6_gram3_run0_eq

private def box12587_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram3_run0 0 0 3 10 (-184305977856645) false).map Grid.toRows)
private def box12587_6_gram3_left : Option (Grid 12) := box12587_6_gram3_leftRows.map Grid.ofRows
private theorem box12587_6_gram3_left_eq : splitChild? row12587Orientation.signs box12587_6_gram3_run0 0 0 3 10 (-184305977856645) false = box12587_6_gram3_left := by decide +kernel

private def box12587_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram3_run0 0 0 3 10 (-184305977856645) true).map Grid.toRows)
private def box12587_6_gram3_right : Option (Grid 12) := box12587_6_gram3_rightRows.map Grid.ofRows
private theorem box12587_6_gram3_right_eq : splitChild? row12587Orientation.signs box12587_6_gram3_run0 0 0 3 10 (-184305977856645) true = box12587_6_gram3_right := by decide +kernel

private def box12587_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram3_left.bind (run row12587Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12587_6_gram4_run0 : Option (Grid 12) := box12587_6_gram4_run0Rows.map Grid.ofRows
private theorem box12587_6_gram4_run0_eq : (box12587_6_gram3_left.bind (run row12587Orientation.signs 1 0xa031)) = box12587_6_gram4_run0 := by decide +kernel

private theorem box12587_6_gram4_run : box12587_6_gram3_left.bind (run row12587Orientation.signs 1 0xa031) = box12587_6_gram4_run0 :=
  box12587_6_gram4_run0_eq

def box12587_6_gram4 : Tree 12 := .close 1 0xa031
private theorem box12587_6_gram4_checked : box12587_6_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box12587_6_gram4_run (by decide +kernel)

private def box12587_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram3_right.bind (run row12587Orientation.signs 19 0x6493964363a161a064306320a1838173a073605260a17081324093a750a487a340a3a073a043))).map Grid.toRows)
private def box12587_6_gram5_run0 : Option (Grid 12) := box12587_6_gram5_run0Rows.map Grid.ofRows
private theorem box12587_6_gram5_run0_eq : (box12587_6_gram3_right.bind (run row12587Orientation.signs 19 0x6493964363a161a064306320a1838173a073605260a17081324093a750a487a340a3a073a043)) = box12587_6_gram5_run0 := by decide +kernel

private theorem box12587_6_gram5_run : box12587_6_gram3_right.bind (run row12587Orientation.signs 19 0x6493964363a161a064306320a1838173a073605260a17081324093a750a487a340a3a073a043) = box12587_6_gram5_run0 :=
  box12587_6_gram5_run0_eq

def box12587_6_gram5 : Tree 12 := .close 19 0x6493964363a161a064306320a1838173a073605260a17081324093a750a487a340a3a073a043
private theorem box12587_6_gram5_checked : box12587_6_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box12587_6_gram5_run (by decide +kernel)

def box12587_6_gram3 : Tree 12 := .split 10 0x61527081213061a7519471839143814340313240 3 10 (-184305977856645) box12587_6_gram4 box12587_6_gram5
private theorem box12587_6_gram3_checked : box12587_6_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12587_6_gram3_run box12587_6_gram3_left_eq box12587_6_gram3_right_eq box12587_6_gram4_checked box12587_6_gram5_checked

private def box12587_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram2_right.bind (run row12587Orientation.signs 1 0xa043))).map Grid.toRows)
private def box12587_6_gram6_run0 : Option (Grid 12) := box12587_6_gram6_run0Rows.map Grid.ofRows
private theorem box12587_6_gram6_run0_eq : (box12587_6_gram2_right.bind (run row12587Orientation.signs 1 0xa043)) = box12587_6_gram6_run0 := by decide +kernel

private theorem box12587_6_gram6_run : box12587_6_gram2_right.bind (run row12587Orientation.signs 1 0xa043) = box12587_6_gram6_run0 :=
  box12587_6_gram6_run0_eq

def box12587_6_gram6 : Tree 12 := .close 1 0xa043
private theorem box12587_6_gram6_checked : box12587_6_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box12587_6_gram6_run (by decide +kernel)

def box12587_6_gram2 : Tree 12 := .split 8 0x64a542a5a2656597817396ba87a3a943 3 4 (46629766676452) box12587_6_gram3 box12587_6_gram6
private theorem box12587_6_gram2_checked : box12587_6_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12587_6_gram2_run box12587_6_gram2_left_eq box12587_6_gram2_right_eq box12587_6_gram3_checked box12587_6_gram6_checked

private def box12587_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram1_right.bind (run row12587Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box12587_6_gram7_run0 : Option (Grid 12) := box12587_6_gram7_run0Rows.map Grid.ofRows
private theorem box12587_6_gram7_run0_eq : (box12587_6_gram1_right.bind (run row12587Orientation.signs 1 0x63a7)) = box12587_6_gram7_run0 := by decide +kernel

private theorem box12587_6_gram7_run : box12587_6_gram1_right.bind (run row12587Orientation.signs 1 0x63a7) = box12587_6_gram7_run0 :=
  box12587_6_gram7_run0_eq

private def box12587_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram7_run0 0 0 3 4 (59975782870651) false).map Grid.toRows)
private def box12587_6_gram7_left : Option (Grid 12) := box12587_6_gram7_leftRows.map Grid.ofRows
private theorem box12587_6_gram7_left_eq : splitChild? row12587Orientation.signs box12587_6_gram7_run0 0 0 3 4 (59975782870651) false = box12587_6_gram7_left := by decide +kernel

private def box12587_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram7_run0 0 0 3 4 (59975782870651) true).map Grid.toRows)
private def box12587_6_gram7_right : Option (Grid 12) := box12587_6_gram7_rightRows.map Grid.ofRows
private theorem box12587_6_gram7_right_eq : splitChild? row12587Orientation.signs box12587_6_gram7_run0 0 0 3 4 (59975782870651) true = box12587_6_gram7_right := by decide +kernel

private def box12587_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram7_left.bind (run row12587Orientation.signs 10 0x3240213051949084984391438143904140313240))).map Grid.toRows)
private def box12587_6_gram8_run0 : Option (Grid 12) := box12587_6_gram8_run0Rows.map Grid.ofRows
private theorem box12587_6_gram8_run0_eq : (box12587_6_gram7_left.bind (run row12587Orientation.signs 10 0x3240213051949084984391438143904140313240)) = box12587_6_gram8_run0 := by decide +kernel

private theorem box12587_6_gram8_run : box12587_6_gram7_left.bind (run row12587Orientation.signs 10 0x3240213051949084984391438143904140313240) = box12587_6_gram8_run0 :=
  box12587_6_gram8_run0_eq

private def box12587_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram8_run0 0 0 3 10 (-140170064595848) false).map Grid.toRows)
private def box12587_6_gram8_left : Option (Grid 12) := box12587_6_gram8_leftRows.map Grid.ofRows
private theorem box12587_6_gram8_left_eq : splitChild? row12587Orientation.signs box12587_6_gram8_run0 0 0 3 10 (-140170064595848) false = box12587_6_gram8_left := by decide +kernel

private def box12587_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_6_gram8_run0 0 0 3 10 (-140170064595848) true).map Grid.toRows)
private def box12587_6_gram8_right : Option (Grid 12) := box12587_6_gram8_rightRows.map Grid.ofRows
private theorem box12587_6_gram8_right_eq : splitChild? row12587Orientation.signs box12587_6_gram8_run0 0 0 3 10 (-140170064595848) true = box12587_6_gram8_right := by decide +kernel

private def box12587_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram8_left.bind (run row12587Orientation.signs 32 0x53626352653263a853a886a763a7a6976597859365a2536296a163a18691a67161a03240612053a842a5a2658593605260a153a861a7659795a450a4a093a983718391738173a0739143904353626152708196ba63a893a786976597968787a3a943))).map Grid.toRows)
private def box12587_6_gram9_run0 : Option (Grid 12) := box12587_6_gram9_run0Rows.map Grid.ofRows
private theorem box12587_6_gram9_run0_eq : (box12587_6_gram8_left.bind (run row12587Orientation.signs 32 0x53626352653263a853a886a763a7a6976597859365a2536296a163a18691a67161a03240612053a842a5a2658593605260a153a861a7659795a450a4a093a983718391738173a0739143904353626152708196ba63a893a786976597968787a3a943)) = box12587_6_gram9_run0 := by decide +kernel

private def box12587_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram9_run0.bind (run row12587Orientation.signs 17 0x53626352653263a853a886a763a7a6976597859365a2536296a163a18691a67161a0))).map Grid.toRows)
private def box12587_6_gram9_run32 : Option (Grid 12) := box12587_6_gram9_run32Rows.map Grid.ofRows
private theorem box12587_6_gram9_run32_eq : (box12587_6_gram9_run0.bind (run row12587Orientation.signs 17 0x53626352653263a853a886a763a7a6976597859365a2536296a163a18691a67161a0)) = box12587_6_gram9_run32 := by decide +kernel

private theorem box12587_6_gram9_run : box12587_6_gram8_left.bind (run row12587Orientation.signs 49 0x53626352653263a853a886a763a7a6976597859365a2536296a163a18691a67161a03240612053a842a5a2658593605260a153a861a7659795a450a4a093a983718391738173a0739143904353626152708196ba63a893a786976597968787a3a943) = box12587_6_gram9_run32 :=
  run_from_eq row12587Orientation.signs 32 17 0x53626352653263a853a886a763a7a6976597859365a2536296a163a18691a67161a03240612053a842a5a2658593605260a153a861a7659795a450a4a093a983718391738173a0739143904353626152708196ba63a893a786976597968787a3a943 box12587_6_gram9_run0_eq (box12587_6_gram9_run32_eq)

def box12587_6_gram9 : Tree 12 := .close 49 0x53626352653263a853a886a763a7a6976597859365a2536296a163a18691a67161a03240612053a842a5a2658593605260a153a861a7659795a450a4a093a983718391738173a0739143904353626152708196ba63a893a786976597968787a3a943
private theorem box12587_6_gram9_checked : box12587_6_gram9.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box12587_6_gram9_run (by decide +kernel)

private def box12587_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram8_right.bind (run row12587Orientation.signs 25 0x306263526052324053a8659742a5a26595a450a4a9548573a073a95395435362708163a853a863a781a76597968787a3a983))).map Grid.toRows)
private def box12587_6_gram10_run0 : Option (Grid 12) := box12587_6_gram10_run0Rows.map Grid.ofRows
private theorem box12587_6_gram10_run0_eq : (box12587_6_gram8_right.bind (run row12587Orientation.signs 25 0x306263526052324053a8659742a5a26595a450a4a9548573a073a95395435362708163a853a863a781a76597968787a3a983)) = box12587_6_gram10_run0 := by decide +kernel

private theorem box12587_6_gram10_run : box12587_6_gram8_right.bind (run row12587Orientation.signs 25 0x306263526052324053a8659742a5a26595a450a4a9548573a073a95395435362708163a853a863a781a76597968787a3a983) = box12587_6_gram10_run0 :=
  box12587_6_gram10_run0_eq

def box12587_6_gram10 : Tree 12 := .close 25 0x306263526052324053a8659742a5a26595a450a4a9548573a073a95395435362708163a853a863a781a76597968787a3a983
private theorem box12587_6_gram10_checked : box12587_6_gram10.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box12587_6_gram10_run (by decide +kernel)

def box12587_6_gram8 : Tree 12 := .split 10 0x3240213051949084984391438143904140313240 3 10 (-140170064595848) box12587_6_gram9 box12587_6_gram10
private theorem box12587_6_gram8_checked : box12587_6_gram8.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box12587_6_gram8_run box12587_6_gram8_left_eq box12587_6_gram8_right_eq box12587_6_gram9_checked box12587_6_gram10_checked

private def box12587_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram7_right.bind (run row12587Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12587_6_gram11_run0 : Option (Grid 12) := box12587_6_gram11_run0Rows.map Grid.ofRows
private theorem box12587_6_gram11_run0_eq : (box12587_6_gram7_right.bind (run row12587Orientation.signs 2 0x43204031)) = box12587_6_gram11_run0 := by decide +kernel

private theorem box12587_6_gram11_run : box12587_6_gram7_right.bind (run row12587Orientation.signs 2 0x43204031) = box12587_6_gram11_run0 :=
  box12587_6_gram11_run0_eq

def box12587_6_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12587_6_gram11_checked : box12587_6_gram11.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box12587_6_gram11_run (by decide +kernel)

def box12587_6_gram7 : Tree 12 := .split 1 0x63a7 3 4 (59975782870651) box12587_6_gram8 box12587_6_gram11
private theorem box12587_6_gram7_checked : box12587_6_gram7.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12587_6_gram7_run box12587_6_gram7_left_eq box12587_6_gram7_right_eq box12587_6_gram8_checked box12587_6_gram11_checked

def box12587_6_gram1 : Tree 12 := .split 0 0x0 3 10 (-162238021226246) box12587_6_gram2 box12587_6_gram7
private theorem box12587_6_gram1_checked : box12587_6_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_6_gram1_run box12587_6_gram1_left_eq box12587_6_gram1_right_eq box12587_6_gram2_checked box12587_6_gram7_checked

private def box12587_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_6_gram0_right.bind (run row12587Orientation.signs 25 0x95a3954353626352324053a953a8a398439898a7659742a5a26595a496a38573a953536263a863a753a76597968787a3a983))).map Grid.toRows)
private def box12587_6_gram12_run0 : Option (Grid 12) := box12587_6_gram12_run0Rows.map Grid.ofRows
private theorem box12587_6_gram12_run0_eq : (box12587_6_gram0_right.bind (run row12587Orientation.signs 25 0x95a3954353626352324053a953a8a398439898a7659742a5a26595a496a38573a953536263a863a753a76597968787a3a983)) = box12587_6_gram12_run0 := by decide +kernel

private theorem box12587_6_gram12_run : box12587_6_gram0_right.bind (run row12587Orientation.signs 25 0x95a3954353626352324053a953a8a398439898a7659742a5a26595a496a38573a953536263a863a753a76597968787a3a983) = box12587_6_gram12_run0 :=
  box12587_6_gram12_run0_eq

def box12587_6_gram12 : Tree 12 := .close 25 0x95a3954353626352324053a953a8a398439898a7659742a5a26595a496a38573a953536263a863a753a76597968787a3a983
private theorem box12587_6_gram12_checked : box12587_6_gram12.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_6_gram12_run (by decide +kernel)

def box12587_6_gram0 : Tree 12 := .split 16 0x914365a240313240439842a5a2659843403132104398a386984365a243812130 3 10 (-118102107965449) box12587_6_gram1 box12587_6_gram12
private theorem box12587_6_gram0_checked : box12587_6_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_6_start = true :=
  Tree.checkToFrom_split_eq box12587_6_gram0_run box12587_6_gram0_left_eq box12587_6_gram0_right_eq box12587_6_gram1_checked box12587_6_gram12_checked

def box12587_6 : CoherenceTree 12 := .box box12587_6_gram0

theorem box12587_6_checked : box12587_6.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12587_6_gram0)
    box12587_6_start_eq box12587_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
