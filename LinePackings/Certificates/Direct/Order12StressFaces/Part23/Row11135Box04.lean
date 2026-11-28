module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11135_4_start : Option (Grid 12) := box11135_4_startRows.map Grid.ofRows
private theorem box11135_4_start_eq : (some (angleStart row11135Pattern row11135Cuts (205265626766245, 205635062673177))) = box11135_4_start := by decide +kernel

private theorem box11135_4_gram0_run : box11135_4_start.bind (run row11135Orientation.signs 0 0x0) = box11135_4_start :=
  run_from_zero row11135Orientation.signs 0 box11135_4_start

private def box11135_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_start 0 0 3 6 (114066519206825) false).map Grid.toRows)
private def box11135_4_gram0_left : Option (Grid 12) := box11135_4_gram0_leftRows.map Grid.ofRows
private theorem box11135_4_gram0_left_eq : splitChild? row11135Orientation.signs box11135_4_start 0 0 3 6 (114066519206825) false = box11135_4_gram0_left := by decide +kernel

private def box11135_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_start 0 0 3 6 (114066519206825) true).map Grid.toRows)
private def box11135_4_gram0_right : Option (Grid 12) := box11135_4_gram0_rightRows.map Grid.ofRows
private theorem box11135_4_gram0_right_eq : splitChild? row11135Orientation.signs box11135_4_start 0 0 3 6 (114066519206825) true = box11135_4_gram0_right := by decide +kernel

private theorem box11135_4_gram1_run : box11135_4_gram0_left.bind (run row11135Orientation.signs 0 0x0) = box11135_4_gram0_left :=
  run_from_zero row11135Orientation.signs 0 box11135_4_gram0_left

private def box11135_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram0_left 0 0 3 4 (100681131799397) false).map Grid.toRows)
private def box11135_4_gram1_left : Option (Grid 12) := box11135_4_gram1_leftRows.map Grid.ofRows
private theorem box11135_4_gram1_left_eq : splitChild? row11135Orientation.signs box11135_4_gram0_left 0 0 3 4 (100681131799397) false = box11135_4_gram1_left := by decide +kernel

private def box11135_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram0_left 0 0 3 4 (100681131799397) true).map Grid.toRows)
private def box11135_4_gram1_right : Option (Grid 12) := box11135_4_gram1_rightRows.map Grid.ofRows
private theorem box11135_4_gram1_right_eq : splitChild? row11135Orientation.signs box11135_4_gram0_left 0 0 3 4 (100681131799397) true = box11135_4_gram1_right := by decide +kernel

private def box11135_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram1_left.bind (run row11135Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11135_4_gram2_run0 : Option (Grid 12) := box11135_4_gram2_run0Rows.map Grid.ofRows
private theorem box11135_4_gram2_run0_eq : (box11135_4_gram1_left.bind (run row11135Orientation.signs 1 0x3210)) = box11135_4_gram2_run0 := by decide +kernel

private theorem box11135_4_gram2_run : box11135_4_gram1_left.bind (run row11135Orientation.signs 1 0x3210) = box11135_4_gram2_run0 :=
  box11135_4_gram2_run0_eq

private def box11135_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram2_run0 0 0 3 6 (68282247473649) false).map Grid.toRows)
private def box11135_4_gram2_left : Option (Grid 12) := box11135_4_gram2_leftRows.map Grid.ofRows
private theorem box11135_4_gram2_left_eq : splitChild? row11135Orientation.signs box11135_4_gram2_run0 0 0 3 6 (68282247473649) false = box11135_4_gram2_left := by decide +kernel

private def box11135_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram2_run0 0 0 3 6 (68282247473649) true).map Grid.toRows)
private def box11135_4_gram2_right : Option (Grid 12) := box11135_4_gram2_rightRows.map Grid.ofRows
private theorem box11135_4_gram2_right_eq : splitChild? row11135Orientation.signs box11135_4_gram2_run0 0 0 3 6 (68282247473649) true = box11135_4_gram2_right := by decide +kernel

private def box11135_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63))).map Grid.toRows)
private def box11135_4_gram3_run0 : Option (Grid 12) := box11135_4_gram3_run0Rows.map Grid.ofRows
private theorem box11135_4_gram3_run0_eq : (box11135_4_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63)) = box11135_4_gram3_run0 := by decide +kernel

private theorem box11135_4_gram3_run : box11135_4_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63) = box11135_4_gram3_run0 :=
  box11135_4_gram3_run0_eq

def box11135_4_gram3 : Tree 12 := .close 5 0x946393b8b9a7b376ba63
private theorem box11135_4_gram3_checked : box11135_4_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_4_gram3_run (by decide +kernel)

private def box11135_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram2_right.bind (run row11135Orientation.signs 3 0xb496b376a673))).map Grid.toRows)
private def box11135_4_gram4_run0 : Option (Grid 12) := box11135_4_gram4_run0Rows.map Grid.ofRows
private theorem box11135_4_gram4_run0_eq : (box11135_4_gram2_right.bind (run row11135Orientation.signs 3 0xb496b376a673)) = box11135_4_gram4_run0 := by decide +kernel

private theorem box11135_4_gram4_run : box11135_4_gram2_right.bind (run row11135Orientation.signs 3 0xb496b376a673) = box11135_4_gram4_run0 :=
  box11135_4_gram4_run0_eq

private def box11135_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram4_run0 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11135_4_gram4_left : Option (Grid 12) := box11135_4_gram4_leftRows.map Grid.ofRows
private theorem box11135_4_gram4_left_eq : splitChild? row11135Orientation.signs box11135_4_gram4_run0 0 0 3 4 (59293035863653) false = box11135_4_gram4_left := by decide +kernel

private def box11135_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram4_run0 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11135_4_gram4_right : Option (Grid 12) := box11135_4_gram4_rightRows.map Grid.ofRows
private theorem box11135_4_gram4_right_eq : splitChild? row11135Orientation.signs box11135_4_gram4_run0 0 0 3 4 (59293035863653) true = box11135_4_gram4_right := by decide +kernel

private def box11135_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram4_left.bind (run row11135Orientation.signs 29 0xb6a4a6b3b6a3b4a3b463a643b432b398a3b7b9a7b6a7b4a774a6b3a6b2a56394a964a6b3ba63a243324093b8b398b9a7b3a69364ba63a6434031))).map Grid.toRows)
private def box11135_4_gram5_run0 : Option (Grid 12) := box11135_4_gram5_run0Rows.map Grid.ofRows
private theorem box11135_4_gram5_run0_eq : (box11135_4_gram4_left.bind (run row11135Orientation.signs 29 0xb6a4a6b3b6a3b4a3b463a643b432b398a3b7b9a7b6a7b4a774a6b3a6b2a56394a964a6b3ba63a243324093b8b398b9a7b3a69364ba63a6434031)) = box11135_4_gram5_run0 := by decide +kernel

private theorem box11135_4_gram5_run : box11135_4_gram4_left.bind (run row11135Orientation.signs 29 0xb6a4a6b3b6a3b4a3b463a643b432b398a3b7b9a7b6a7b4a774a6b3a6b2a56394a964a6b3ba63a243324093b8b398b9a7b3a69364ba63a6434031) = box11135_4_gram5_run0 :=
  box11135_4_gram5_run0_eq

def box11135_4_gram5 : Tree 12 := .close 29 0xb6a4a6b3b6a3b4a3b463a643b432b398a3b7b9a7b6a7b4a774a6b3a6b2a56394a964a6b3ba63a243324093b8b398b9a7b3a69364ba63a6434031
private theorem box11135_4_gram5_checked : box11135_4_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11135_4_gram5_run (by decide +kernel)

private def box11135_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram4_right.bind (run row11135Orientation.signs 32 0xa3b2ba32b398b9a7a2b5b265b26365b2b342ba329340b398b9a7b4a7a273ba63b263904393629062b342634260427432603272613240743093b8b398b9a7b4a7b376b2659264ba6372634263a243214365b2936263427042743232409264726342639243324093644031))).map Grid.toRows)
private def box11135_4_gram6_run0 : Option (Grid 12) := box11135_4_gram6_run0Rows.map Grid.ofRows
private theorem box11135_4_gram6_run0_eq : (box11135_4_gram4_right.bind (run row11135Orientation.signs 32 0xa3b2ba32b398b9a7a2b5b265b26365b2b342ba329340b398b9a7b4a7a273ba63b263904393629062b342634260427432603272613240743093b8b398b9a7b4a7b376b2659264ba6372634263a243214365b2936263427042743232409264726342639243324093644031)) = box11135_4_gram6_run0 := by decide +kernel

private def box11135_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram6_run0.bind (run row11135Orientation.signs 21 0xa3b2ba32b398b9a7a2b5b265b26365b2b342ba329340b398b9a7b4a7a273ba63b263904393629062b342))).map Grid.toRows)
private def box11135_4_gram6_run32 : Option (Grid 12) := box11135_4_gram6_run32Rows.map Grid.ofRows
private theorem box11135_4_gram6_run32_eq : (box11135_4_gram6_run0.bind (run row11135Orientation.signs 21 0xa3b2ba32b398b9a7a2b5b265b26365b2b342ba329340b398b9a7b4a7a273ba63b263904393629062b342)) = box11135_4_gram6_run32 := by decide +kernel

private theorem box11135_4_gram6_run : box11135_4_gram4_right.bind (run row11135Orientation.signs 53 0xa3b2ba32b398b9a7a2b5b265b26365b2b342ba329340b398b9a7b4a7a273ba63b263904393629062b342634260427432603272613240743093b8b398b9a7b4a7b376b2659264ba6372634263a243214365b2936263427042743232409264726342639243324093644031) = box11135_4_gram6_run32 :=
  run_from_eq row11135Orientation.signs 32 21 0xa3b2ba32b398b9a7a2b5b265b26365b2b342ba329340b398b9a7b4a7a273ba63b263904393629062b342634260427432603272613240743093b8b398b9a7b4a7b376b2659264ba6372634263a243214365b2936263427042743232409264726342639243324093644031 box11135_4_gram6_run0_eq (box11135_4_gram6_run32_eq)

def box11135_4_gram6 : Tree 12 := .close 53 0xa3b2ba32b398b9a7a2b5b265b26365b2b342ba329340b398b9a7b4a7a273ba63b263904393629062b342634260427432603272613240743093b8b398b9a7b4a7b376b2659264ba6372634263a243214365b2936263427042743232409264726342639243324093644031
private theorem box11135_4_gram6_checked : box11135_4_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box11135_4_gram6_run (by decide +kernel)

def box11135_4_gram4 : Tree 12 := .split 3 0xb496b376a673 3 4 (59293035863653) box11135_4_gram5 box11135_4_gram6
private theorem box11135_4_gram4_checked : box11135_4_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_4_gram4_run box11135_4_gram4_left_eq box11135_4_gram4_right_eq box11135_4_gram5_checked box11135_4_gram6_checked

def box11135_4_gram2 : Tree 12 := .split 1 0x3210 3 6 (68282247473649) box11135_4_gram3 box11135_4_gram4
private theorem box11135_4_gram2_checked : box11135_4_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_4_gram2_run box11135_4_gram2_left_eq box11135_4_gram2_right_eq box11135_4_gram3_checked box11135_4_gram4_checked

private def box11135_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_4_gram7_run0 : Option (Grid 12) := box11135_4_gram7_run0Rows.map Grid.ofRows
private theorem box11135_4_gram7_run0_eq : (box11135_4_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_4_gram7_run0 := by decide +kernel

private theorem box11135_4_gram7_run : box11135_4_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_4_gram7_run0 :=
  box11135_4_gram7_run0_eq

def box11135_4_gram7 : Tree 12 := .close 1 0x3041
private theorem box11135_4_gram7_checked : box11135_4_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_4_gram7_run (by decide +kernel)

def box11135_4_gram1 : Tree 12 := .split 0 0x0 3 4 (100681131799397) box11135_4_gram2 box11135_4_gram7
private theorem box11135_4_gram1_checked : box11135_4_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_4_gram1_run box11135_4_gram1_left_eq box11135_4_gram1_right_eq box11135_4_gram2_checked box11135_4_gram7_checked

private def box11135_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361))).map Grid.toRows)
private def box11135_4_gram8_run0 : Option (Grid 12) := box11135_4_gram8_run0Rows.map Grid.ofRows
private theorem box11135_4_gram8_run0_eq : (box11135_4_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361)) = box11135_4_gram8_run0 := by decide +kernel

private theorem box11135_4_gram8_run : box11135_4_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361) = box11135_4_gram8_run0 :=
  box11135_4_gram8_run0_eq

private def box11135_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram8_run0 0 0 3 4 (71955237588824) false).map Grid.toRows)
private def box11135_4_gram8_left : Option (Grid 12) := box11135_4_gram8_leftRows.map Grid.ofRows
private theorem box11135_4_gram8_left_eq : splitChild? row11135Orientation.signs box11135_4_gram8_run0 0 0 3 4 (71955237588824) false = box11135_4_gram8_left := by decide +kernel

private def box11135_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram8_run0 0 0 3 4 (71955237588824) true).map Grid.toRows)
private def box11135_4_gram8_right : Option (Grid 12) := box11135_4_gram8_rightRows.map Grid.ofRows
private theorem box11135_4_gram8_right_eq : splitChild? row11135Orientation.signs box11135_4_gram8_run0 0 0 3 4 (71955237588824) true = box11135_4_gram8_right := by decide +kernel

private def box11135_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram8_left.bind (run row11135Orientation.signs 8 0x32102130321021303210213063943264))).map Grid.toRows)
private def box11135_4_gram9_run0 : Option (Grid 12) := box11135_4_gram9_run0Rows.map Grid.ofRows
private theorem box11135_4_gram9_run0_eq : (box11135_4_gram8_left.bind (run row11135Orientation.signs 8 0x32102130321021303210213063943264)) = box11135_4_gram9_run0 := by decide +kernel

private theorem box11135_4_gram9_run : box11135_4_gram8_left.bind (run row11135Orientation.signs 8 0x32102130321021303210213063943264) = box11135_4_gram9_run0 :=
  box11135_4_gram9_run0_eq

private def box11135_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram9_run0 0 0 3 6 (145573516399574) false).map Grid.toRows)
private def box11135_4_gram9_left : Option (Grid 12) := box11135_4_gram9_leftRows.map Grid.ofRows
private theorem box11135_4_gram9_left_eq : splitChild? row11135Orientation.signs box11135_4_gram9_run0 0 0 3 6 (145573516399574) false = box11135_4_gram9_left := by decide +kernel

private def box11135_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram9_run0 0 0 3 6 (145573516399574) true).map Grid.toRows)
private def box11135_4_gram9_right : Option (Grid 12) := box11135_4_gram9_rightRows.map Grid.ofRows
private theorem box11135_4_gram9_right_eq : splitChild? row11135Orientation.signs box11135_4_gram9_run0 0 0 3 6 (145573516399574) true = box11135_4_gram9_right := by decide +kernel

private theorem box11135_4_gram10_run : box11135_4_gram9_left.bind (run row11135Orientation.signs 0 0x0) = box11135_4_gram9_left :=
  run_from_zero row11135Orientation.signs 0 box11135_4_gram9_left

private def box11135_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram9_left 0 0 3 4 (44930088758367) false).map Grid.toRows)
private def box11135_4_gram10_left : Option (Grid 12) := box11135_4_gram10_leftRows.map Grid.ofRows
private theorem box11135_4_gram10_left_eq : splitChild? row11135Orientation.signs box11135_4_gram9_left 0 0 3 4 (44930088758367) false = box11135_4_gram10_left := by decide +kernel

private def box11135_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram9_left 0 0 3 4 (44930088758367) true).map Grid.toRows)
private def box11135_4_gram10_right : Option (Grid 12) := box11135_4_gram10_rightRows.map Grid.ofRows
private theorem box11135_4_gram10_right_eq : splitChild? row11135Orientation.signs box11135_4_gram9_left 0 0 3 4 (44930088758367) true = box11135_4_gram10_right := by decide +kernel

private def box11135_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram10_left.bind (run row11135Orientation.signs 7 0x74327263a2433240213032644031))).map Grid.toRows)
private def box11135_4_gram11_run0 : Option (Grid 12) := box11135_4_gram11_run0Rows.map Grid.ofRows
private theorem box11135_4_gram11_run0_eq : (box11135_4_gram10_left.bind (run row11135Orientation.signs 7 0x74327263a2433240213032644031)) = box11135_4_gram11_run0 := by decide +kernel

private theorem box11135_4_gram11_run : box11135_4_gram10_left.bind (run row11135Orientation.signs 7 0x74327263a2433240213032644031) = box11135_4_gram11_run0 :=
  box11135_4_gram11_run0_eq

private def box11135_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram11_run0 0 0 3 6 (129820017803199) false).map Grid.toRows)
private def box11135_4_gram11_left : Option (Grid 12) := box11135_4_gram11_leftRows.map Grid.ofRows
private theorem box11135_4_gram11_left_eq : splitChild? row11135Orientation.signs box11135_4_gram11_run0 0 0 3 6 (129820017803199) false = box11135_4_gram11_left := by decide +kernel

private def box11135_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram11_run0 0 0 3 6 (129820017803199) true).map Grid.toRows)
private def box11135_4_gram11_right : Option (Grid 12) := box11135_4_gram11_rightRows.map Grid.ofRows
private theorem box11135_4_gram11_right_eq : splitChild? row11135Orientation.signs box11135_4_gram11_run0 0 0 3 6 (129820017803199) true = box11135_4_gram11_right := by decide +kernel

private def box11135_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram11_left.bind (run row11135Orientation.signs 19 0x321032b621b6b2a5b183ba63b143b342b398b9a7b4a7b2a5a9649364ba637463a2638163a643))).map Grid.toRows)
private def box11135_4_gram12_run0 : Option (Grid 12) := box11135_4_gram12_run0Rows.map Grid.ofRows
private theorem box11135_4_gram12_run0_eq : (box11135_4_gram11_left.bind (run row11135Orientation.signs 19 0x321032b621b6b2a5b183ba63b143b342b398b9a7b4a7b2a5a9649364ba637463a2638163a643)) = box11135_4_gram12_run0 := by decide +kernel

private theorem box11135_4_gram12_run : box11135_4_gram11_left.bind (run row11135Orientation.signs 19 0x321032b621b6b2a5b183ba63b143b342b398b9a7b4a7b2a5a9649364ba637463a2638163a643) = box11135_4_gram12_run0 :=
  box11135_4_gram12_run0_eq

def box11135_4_gram12 : Tree 12 := .close 19 0x321032b621b6b2a5b183ba63b143b342b398b9a7b4a7b2a5a9649364ba637463a2638163a643
private theorem box11135_4_gram12_checked : box11135_4_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box11135_4_gram12_run (by decide +kernel)

private def box11135_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram11_right.bind (run row11135Orientation.signs 11 0x321053622130321065b253422130b386936432644263))).map Grid.toRows)
private def box11135_4_gram13_run0 : Option (Grid 12) := box11135_4_gram13_run0Rows.map Grid.ofRows
private theorem box11135_4_gram13_run0_eq : (box11135_4_gram11_right.bind (run row11135Orientation.signs 11 0x321053622130321065b253422130b386936432644263)) = box11135_4_gram13_run0 := by decide +kernel

private theorem box11135_4_gram13_run : box11135_4_gram11_right.bind (run row11135Orientation.signs 11 0x321053622130321065b253422130b386936432644263) = box11135_4_gram13_run0 :=
  box11135_4_gram13_run0_eq

private def box11135_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram13_run0 0 0 3 4 (31417514343138) false).map Grid.toRows)
private def box11135_4_gram13_left : Option (Grid 12) := box11135_4_gram13_leftRows.map Grid.ofRows
private theorem box11135_4_gram13_left_eq : splitChild? row11135Orientation.signs box11135_4_gram13_run0 0 0 3 4 (31417514343138) false = box11135_4_gram13_left := by decide +kernel

private def box11135_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_4_gram13_run0 0 0 3 4 (31417514343138) true).map Grid.toRows)
private def box11135_4_gram13_right : Option (Grid 12) := box11135_4_gram13_rightRows.map Grid.ofRows
private theorem box11135_4_gram13_right_eq : splitChild? row11135Orientation.signs box11135_4_gram13_run0 0 0 3 4 (31417514343138) true = box11135_4_gram13_right := by decide +kernel

private def box11135_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram13_left.bind (run row11135Orientation.signs 26 0x21b7b2a5b183ba637263b152b3425142b2612130b398b9a7b4a7b2a59364326454a3b183ba637463546342638163a943a643a243))).map Grid.toRows)
private def box11135_4_gram14_run0 : Option (Grid 12) := box11135_4_gram14_run0Rows.map Grid.ofRows
private theorem box11135_4_gram14_run0_eq : (box11135_4_gram13_left.bind (run row11135Orientation.signs 26 0x21b7b2a5b183ba637263b152b3425142b2612130b398b9a7b4a7b2a59364326454a3b183ba637463546342638163a943a643a243)) = box11135_4_gram14_run0 := by decide +kernel

private theorem box11135_4_gram14_run : box11135_4_gram13_left.bind (run row11135Orientation.signs 26 0x21b7b2a5b183ba637263b152b3425142b2612130b398b9a7b4a7b2a59364326454a3b183ba637463546342638163a943a643a243) = box11135_4_gram14_run0 :=
  box11135_4_gram14_run0_eq

def box11135_4_gram14 : Tree 12 := .close 26 0x21b7b2a5b183ba637263b152b3425142b2612130b398b9a7b4a7b2a59364326454a3b183ba637463546342638163a943a643a243
private theorem box11135_4_gram14_checked : box11135_4_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box11135_4_gram14_run (by decide +kernel)

private def box11135_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram13_right.bind (run row11135Orientation.signs 1 0x3241))).map Grid.toRows)
private def box11135_4_gram15_run0 : Option (Grid 12) := box11135_4_gram15_run0Rows.map Grid.ofRows
private theorem box11135_4_gram15_run0_eq : (box11135_4_gram13_right.bind (run row11135Orientation.signs 1 0x3241)) = box11135_4_gram15_run0 := by decide +kernel

private theorem box11135_4_gram15_run : box11135_4_gram13_right.bind (run row11135Orientation.signs 1 0x3241) = box11135_4_gram15_run0 :=
  box11135_4_gram15_run0_eq

def box11135_4_gram15 : Tree 12 := .close 1 0x3241
private theorem box11135_4_gram15_checked : box11135_4_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box11135_4_gram15_run (by decide +kernel)

def box11135_4_gram13 : Tree 12 := .split 11 0x321053622130321065b253422130b386936432644263 3 4 (31417514343138) box11135_4_gram14 box11135_4_gram15
private theorem box11135_4_gram13_checked : box11135_4_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box11135_4_gram13_run box11135_4_gram13_left_eq box11135_4_gram13_right_eq box11135_4_gram14_checked box11135_4_gram15_checked

def box11135_4_gram11 : Tree 12 := .split 7 0x74327263a2433240213032644031 3 6 (129820017803199) box11135_4_gram12 box11135_4_gram13
private theorem box11135_4_gram11_checked : box11135_4_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box11135_4_gram11_run box11135_4_gram11_left_eq box11135_4_gram11_right_eq box11135_4_gram12_checked box11135_4_gram13_checked

private def box11135_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_4_gram16_run0 : Option (Grid 12) := box11135_4_gram16_run0Rows.map Grid.ofRows
private theorem box11135_4_gram16_run0_eq : (box11135_4_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_4_gram16_run0 := by decide +kernel

private theorem box11135_4_gram16_run : box11135_4_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_4_gram16_run0 :=
  box11135_4_gram16_run0_eq

def box11135_4_gram16 : Tree 12 := .close 3 0x432032644031
private theorem box11135_4_gram16_checked : box11135_4_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_4_gram16_run (by decide +kernel)

def box11135_4_gram10 : Tree 12 := .split 0 0x0 3 4 (44930088758367) box11135_4_gram11 box11135_4_gram16
private theorem box11135_4_gram10_checked : box11135_4_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box11135_4_gram10_run box11135_4_gram10_left_eq box11135_4_gram10_right_eq box11135_4_gram11_checked box11135_4_gram16_checked

private def box11135_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram9_right.bind (run row11135Orientation.signs 32 0xb25454a3426354b25362436263425342b26132416521b42142306130213051203210b4a7b186b265869461943264ba93b483a94365b243629162506251426032b2619241324140317421432121308496b986b38693643264b18360838463726391638163436232618631))).map Grid.toRows)
private def box11135_4_gram17_run0 : Option (Grid 12) := box11135_4_gram17_run0Rows.map Grid.ofRows
private theorem box11135_4_gram17_run0_eq : (box11135_4_gram9_right.bind (run row11135Orientation.signs 32 0xb25454a3426354b25362436263425342b26132416521b42142306130213051203210b4a7b186b265869461943264ba93b483a94365b243629162506251426032b2619241324140317421432121308496b986b38693643264b18360838463726391638163436232618631)) = box11135_4_gram17_run0 := by decide +kernel

private def box11135_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram17_run0.bind (run row11135Orientation.signs 21 0xb25454a3426354b25362436263425342b26132416521b42142306130213051203210b4a7b186b2658694))).map Grid.toRows)
private def box11135_4_gram17_run32 : Option (Grid 12) := box11135_4_gram17_run32Rows.map Grid.ofRows
private theorem box11135_4_gram17_run32_eq : (box11135_4_gram17_run0.bind (run row11135Orientation.signs 21 0xb25454a3426354b25362436263425342b26132416521b42142306130213051203210b4a7b186b2658694)) = box11135_4_gram17_run32 := by decide +kernel

private theorem box11135_4_gram17_run : box11135_4_gram9_right.bind (run row11135Orientation.signs 53 0xb25454a3426354b25362436263425342b26132416521b42142306130213051203210b4a7b186b265869461943264ba93b483a94365b243629162506251426032b2619241324140317421432121308496b986b38693643264b18360838463726391638163436232618631) = box11135_4_gram17_run32 :=
  run_from_eq row11135Orientation.signs 32 21 0xb25454a3426354b25362436263425342b26132416521b42142306130213051203210b4a7b186b265869461943264ba93b483a94365b243629162506251426032b2619241324140317421432121308496b986b38693643264b18360838463726391638163436232618631 box11135_4_gram17_run0_eq (box11135_4_gram17_run32_eq)

def box11135_4_gram17 : Tree 12 := .close 53 0xb25454a3426354b25362436263425342b26132416521b42142306130213051203210b4a7b186b265869461943264ba93b483a94365b243629162506251426032b2619241324140317421432121308496b986b38693643264b18360838463726391638163436232618631
private theorem box11135_4_gram17_checked : box11135_4_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box11135_4_gram17_run (by decide +kernel)

def box11135_4_gram9 : Tree 12 := .split 8 0x32102130321021303210213063943264 3 6 (145573516399574) box11135_4_gram10 box11135_4_gram17
private theorem box11135_4_gram9_checked : box11135_4_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box11135_4_gram9_run box11135_4_gram9_left_eq box11135_4_gram9_right_eq box11135_4_gram10_checked box11135_4_gram17_checked

private def box11135_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_4_gram8_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_4_gram18_run0 : Option (Grid 12) := box11135_4_gram18_run0Rows.map Grid.ofRows
private theorem box11135_4_gram18_run0_eq : (box11135_4_gram8_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_4_gram18_run0 := by decide +kernel

private theorem box11135_4_gram18_run : box11135_4_gram8_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_4_gram18_run0 :=
  box11135_4_gram18_run0_eq

def box11135_4_gram18 : Tree 12 := .close 2 0x31203264
private theorem box11135_4_gram18_checked : box11135_4_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box11135_4_gram18_run (by decide +kernel)

def box11135_4_gram8 : Tree 12 := .split 2 0xb3864361 3 4 (71955237588824) box11135_4_gram9 box11135_4_gram18
private theorem box11135_4_gram8_checked : box11135_4_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_4_gram8_run box11135_4_gram8_left_eq box11135_4_gram8_right_eq box11135_4_gram9_checked box11135_4_gram18_checked

def box11135_4_gram0 : Tree 12 := .split 0 0x0 3 6 (114066519206825) box11135_4_gram1 box11135_4_gram8
private theorem box11135_4_gram0_checked : box11135_4_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_4_start = true :=
  Tree.checkToFrom_split_eq box11135_4_gram0_run box11135_4_gram0_left_eq box11135_4_gram0_right_eq box11135_4_gram1_checked box11135_4_gram8_checked

def box11135_4 : CoherenceTree 12 := .box box11135_4_gram0

theorem box11135_4_checked : box11135_4.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11135_4_gram0)
    box11135_4_start_eq box11135_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
