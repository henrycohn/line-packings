module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11156_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11156_7_start : Option (Grid 12) := box11156_7_startRows.map Grid.ofRows
private theorem box11156_7_start_eq : (some (angleStart row11156Pattern row11156Cuts (206373934487043, 206743370393976))) = box11156_7_start := by decide +kernel

private def box11156_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_start.bind (run row11156Orientation.signs 1 0xa042))).map Grid.toRows)
private def box11156_7_gram0_run0 : Option (Grid 12) := box11156_7_gram0_run0Rows.map Grid.ofRows
private theorem box11156_7_gram0_run0_eq : (box11156_7_start.bind (run row11156Orientation.signs 1 0xa042)) = box11156_7_gram0_run0 := by decide +kernel

private theorem box11156_7_gram0_run : box11156_7_start.bind (run row11156Orientation.signs 1 0xa042) = box11156_7_gram0_run0 :=
  box11156_7_gram0_run0_eq

private def box11156_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram0_run0 0 0 3 6 (113944985933378) false).map Grid.toRows)
private def box11156_7_gram0_left : Option (Grid 12) := box11156_7_gram0_leftRows.map Grid.ofRows
private theorem box11156_7_gram0_left_eq : splitChild? row11156Orientation.signs box11156_7_gram0_run0 0 0 3 6 (113944985933378) false = box11156_7_gram0_left := by decide +kernel

private def box11156_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram0_run0 0 0 3 6 (113944985933378) true).map Grid.toRows)
private def box11156_7_gram0_right : Option (Grid 12) := box11156_7_gram0_rightRows.map Grid.ofRows
private theorem box11156_7_gram0_right_eq : splitChild? row11156Orientation.signs box11156_7_gram0_run0 0 0 3 6 (113944985933378) true = box11156_7_gram0_right := by decide +kernel

private theorem box11156_7_gram1_run : box11156_7_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_7_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_7_gram0_left

private def box11156_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram0_left 0 0 3 4 (102186561241324) false).map Grid.toRows)
private def box11156_7_gram1_left : Option (Grid 12) := box11156_7_gram1_leftRows.map Grid.ofRows
private theorem box11156_7_gram1_left_eq : splitChild? row11156Orientation.signs box11156_7_gram0_left 0 0 3 4 (102186561241324) false = box11156_7_gram1_left := by decide +kernel

private def box11156_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram0_left 0 0 3 4 (102186561241324) true).map Grid.toRows)
private def box11156_7_gram1_right : Option (Grid 12) := box11156_7_gram1_rightRows.map Grid.ofRows
private theorem box11156_7_gram1_right_eq : splitChild? row11156Orientation.signs box11156_7_gram0_left 0 0 3 4 (102186561241324) true = box11156_7_gram1_right := by decide +kernel

private def box11156_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram1_left.bind (run row11156Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11156_7_gram2_run0 : Option (Grid 12) := box11156_7_gram2_run0Rows.map Grid.ofRows
private theorem box11156_7_gram2_run0_eq : (box11156_7_gram1_left.bind (run row11156Orientation.signs 1 0x3210)) = box11156_7_gram2_run0 := by decide +kernel

private theorem box11156_7_gram2_run : box11156_7_gram1_left.bind (run row11156Orientation.signs 1 0x3210) = box11156_7_gram2_run0 :=
  box11156_7_gram2_run0_eq

private def box11156_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram2_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box11156_7_gram2_left : Option (Grid 12) := box11156_7_gram2_leftRows.map Grid.ofRows
private theorem box11156_7_gram2_left_eq : splitChild? row11156Orientation.signs box11156_7_gram2_run0 0 0 3 6 (67545793703079) false = box11156_7_gram2_left := by decide +kernel

private def box11156_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram2_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box11156_7_gram2_right : Option (Grid 12) := box11156_7_gram2_rightRows.map Grid.ofRows
private theorem box11156_7_gram2_right_eq : splitChild? row11156Orientation.signs box11156_7_gram2_run0 0 0 3 6 (67545793703079) true = box11156_7_gram2_right := by decide +kernel

private theorem box11156_7_gram3_run : box11156_7_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_7_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_7_gram2_left

private def box11156_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram2_left 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11156_7_gram3_left : Option (Grid 12) := box11156_7_gram3_leftRows.map Grid.ofRows
private theorem box11156_7_gram3_left_eq : splitChild? row11156Orientation.signs box11156_7_gram2_left 0 0 3 4 (61666581357052) false = box11156_7_gram3_left := by decide +kernel

private def box11156_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram2_left 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11156_7_gram3_right : Option (Grid 12) := box11156_7_gram3_rightRows.map Grid.ofRows
private theorem box11156_7_gram3_right_eq : splitChild? row11156Orientation.signs box11156_7_gram2_left 0 0 3 4 (61666581357052) true = box11156_7_gram3_right := by decide +kernel

private theorem box11156_7_gram4_run : box11156_7_gram3_left.bind (run row11156Orientation.signs 0 0x0) = box11156_7_gram3_left :=
  run_from_zero row11156Orientation.signs 0 box11156_7_gram3_left

private def box11156_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram3_left 0 0 3 6 (44346197587929) false).map Grid.toRows)
private def box11156_7_gram4_left : Option (Grid 12) := box11156_7_gram4_leftRows.map Grid.ofRows
private theorem box11156_7_gram4_left_eq : splitChild? row11156Orientation.signs box11156_7_gram3_left 0 0 3 6 (44346197587929) false = box11156_7_gram4_left := by decide +kernel

private def box11156_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram3_left 0 0 3 6 (44346197587929) true).map Grid.toRows)
private def box11156_7_gram4_right : Option (Grid 12) := box11156_7_gram4_rightRows.map Grid.ofRows
private theorem box11156_7_gram4_right_eq : splitChild? row11156Orientation.signs box11156_7_gram3_left 0 0 3 6 (44346197587929) true = box11156_7_gram4_right := by decide +kernel

private def box11156_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram4_left.bind (run row11156Orientation.signs 32 0x54bab4a5b4322130321054bab4a5a25442632163b432321054bab4a52163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a5426321632130321054ba2163b4322130321042632163213032102163326021409364406360326031))).map Grid.toRows)
private def box11156_7_gram5_run0 : Option (Grid 12) := box11156_7_gram5_run0Rows.map Grid.ofRows
private theorem box11156_7_gram5_run0_eq : (box11156_7_gram4_left.bind (run row11156Orientation.signs 32 0x54bab4a5b4322130321054bab4a5a25442632163b432321054bab4a52163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a5426321632130321054ba2163b4322130321042632163213032102163326021409364406360326031)) = box11156_7_gram5_run0 := by decide +kernel

private def box11156_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram5_run0.bind (run row11156Orientation.signs 22 0x54bab4a5b4322130321054bab4a5a25442632163b432321054bab4a52163b4322130321054bab4a542632163))).map Grid.toRows)
private def box11156_7_gram5_run32 : Option (Grid 12) := box11156_7_gram5_run32Rows.map Grid.ofRows
private theorem box11156_7_gram5_run32_eq : (box11156_7_gram5_run0.bind (run row11156Orientation.signs 22 0x54bab4a5b4322130321054bab4a5a25442632163b432321054bab4a52163b4322130321054bab4a542632163)) = box11156_7_gram5_run32 := by decide +kernel

private theorem box11156_7_gram5_run : box11156_7_gram4_left.bind (run row11156Orientation.signs 54 0x54bab4a5b4322130321054bab4a5a25442632163b432321054bab4a52163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a5426321632130321054ba2163b4322130321042632163213032102163326021409364406360326031) = box11156_7_gram5_run32 :=
  run_from_eq row11156Orientation.signs 32 22 0x54bab4a5b4322130321054bab4a5a25442632163b432321054bab4a52163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a5426321632130321054ba2163b4322130321042632163213032102163326021409364406360326031 box11156_7_gram5_run0_eq (box11156_7_gram5_run32_eq)

private def box11156_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram5_run32 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11156_7_gram5_left : Option (Grid 12) := box11156_7_gram5_leftRows.map Grid.ofRows
private theorem box11156_7_gram5_left_eq : splitChild? row11156Orientation.signs box11156_7_gram5_run32 0 0 3 4 (41406591414916) false = box11156_7_gram5_left := by decide +kernel

private def box11156_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram5_run32 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11156_7_gram5_right : Option (Grid 12) := box11156_7_gram5_rightRows.map Grid.ofRows
private theorem box11156_7_gram5_right_eq : splitChild? row11156Orientation.signs box11156_7_gram5_run32 0 0 3 4 (41406591414916) true = box11156_7_gram5_right := by decide +kernel

private def box11156_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram5_left.bind (run row11156Orientation.signs 9 0xa398a3b5538493648493b342534293413210))).map Grid.toRows)
private def box11156_7_gram6_run0 : Option (Grid 12) := box11156_7_gram6_run0Rows.map Grid.ofRows
private theorem box11156_7_gram6_run0_eq : (box11156_7_gram5_left.bind (run row11156Orientation.signs 9 0xa398a3b5538493648493b342534293413210)) = box11156_7_gram6_run0 := by decide +kernel

private theorem box11156_7_gram6_run : box11156_7_gram5_left.bind (run row11156Orientation.signs 9 0xa398a3b5538493648493b342534293413210) = box11156_7_gram6_run0 :=
  box11156_7_gram6_run0_eq

def box11156_7_gram6 : Tree 12 := .close 9 0xa398a3b5538493648493b342534293413210
private theorem box11156_7_gram6_checked : box11156_7_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box11156_7_gram6_run (by decide +kernel)

private def box11156_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram5_right.bind (run row11156Orientation.signs 13 0x50a4a084548380438490534090a8a0989043a042504290414031))).map Grid.toRows)
private def box11156_7_gram7_run0 : Option (Grid 12) := box11156_7_gram7_run0Rows.map Grid.ofRows
private theorem box11156_7_gram7_run0_eq : (box11156_7_gram5_right.bind (run row11156Orientation.signs 13 0x50a4a084548380438490534090a8a0989043a042504290414031)) = box11156_7_gram7_run0 := by decide +kernel

private theorem box11156_7_gram7_run : box11156_7_gram5_right.bind (run row11156Orientation.signs 13 0x50a4a084548380438490534090a8a0989043a042504290414031) = box11156_7_gram7_run0 :=
  box11156_7_gram7_run0_eq

def box11156_7_gram7 : Tree 12 := .close 13 0x50a4a084548380438490534090a8a0989043a042504290414031
private theorem box11156_7_gram7_checked : box11156_7_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram7_run (by decide +kernel)

def box11156_7_gram5 : Tree 12 := .split 54 0x54bab4a5b4322130321054bab4a5a25442632163b432321054bab4a52163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a5426321632130321054ba2163b4322130321042632163213032102163326021409364406360326031 3 4 (41406591414916) box11156_7_gram6 box11156_7_gram7
private theorem box11156_7_gram5_checked : box11156_7_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram5_run box11156_7_gram5_left_eq box11156_7_gram5_right_eq box11156_7_gram6_checked box11156_7_gram7_checked

private def box11156_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram4_right.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_7_gram8_run0 : Option (Grid 12) := box11156_7_gram8_run0Rows.map Grid.ofRows
private theorem box11156_7_gram8_run0_eq : (box11156_7_gram4_right.bind (run row11156Orientation.signs 1 0x9364)) = box11156_7_gram8_run0 := by decide +kernel

private theorem box11156_7_gram8_run : box11156_7_gram4_right.bind (run row11156Orientation.signs 1 0x9364) = box11156_7_gram8_run0 :=
  box11156_7_gram8_run0_eq

private def box11156_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram8_run0 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11156_7_gram8_left : Option (Grid 12) := box11156_7_gram8_leftRows.map Grid.ofRows
private theorem box11156_7_gram8_left_eq : splitChild? row11156Orientation.signs box11156_7_gram8_run0 0 0 3 4 (41406591414916) false = box11156_7_gram8_left := by decide +kernel

private def box11156_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram8_run0 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11156_7_gram8_right : Option (Grid 12) := box11156_7_gram8_rightRows.map Grid.ofRows
private theorem box11156_7_gram8_right_eq : splitChild? row11156Orientation.signs box11156_7_gram8_run0 0 0 3 4 (41406591414916) true = box11156_7_gram8_right := by decide +kernel

private def box11156_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram8_left.bind (run row11156Orientation.signs 25 0x86a486a3a6838463a361a63186a9a163a943a643a398a310a198a098619484938193914390439031a3949364914381434031))).map Grid.toRows)
private def box11156_7_gram9_run0 : Option (Grid 12) := box11156_7_gram9_run0Rows.map Grid.ofRows
private theorem box11156_7_gram9_run0_eq : (box11156_7_gram8_left.bind (run row11156Orientation.signs 25 0x86a486a3a6838463a361a63186a9a163a943a643a398a310a198a098619484938193914390439031a3949364914381434031)) = box11156_7_gram9_run0 := by decide +kernel

private theorem box11156_7_gram9_run : box11156_7_gram8_left.bind (run row11156Orientation.signs 25 0x86a486a3a6838463a361a63186a9a163a943a643a398a310a198a098619484938193914390439031a3949364914381434031) = box11156_7_gram9_run0 :=
  box11156_7_gram9_run0_eq

def box11156_7_gram9 : Tree 12 := .close 25 0x86a486a3a6838463a361a63186a9a163a943a643a398a310a198a098619484938193914390439031a3949364914381434031
private theorem box11156_7_gram9_checked : box11156_7_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box11156_7_gram9_run (by decide +kernel)

private def box11156_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram8_right.bind (run row11156Orientation.signs 10 0x946393a8a341a340a140a0989364904390414031))).map Grid.toRows)
private def box11156_7_gram10_run0 : Option (Grid 12) := box11156_7_gram10_run0Rows.map Grid.ofRows
private theorem box11156_7_gram10_run0_eq : (box11156_7_gram8_right.bind (run row11156Orientation.signs 10 0x946393a8a341a340a140a0989364904390414031)) = box11156_7_gram10_run0 := by decide +kernel

private theorem box11156_7_gram10_run : box11156_7_gram8_right.bind (run row11156Orientation.signs 10 0x946393a8a341a340a140a0989364904390414031) = box11156_7_gram10_run0 :=
  box11156_7_gram10_run0_eq

def box11156_7_gram10 : Tree 12 := .close 10 0x946393a8a341a340a140a0989364904390414031
private theorem box11156_7_gram10_checked : box11156_7_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram10_run (by decide +kernel)

def box11156_7_gram8 : Tree 12 := .split 1 0x9364 3 4 (41406591414916) box11156_7_gram9 box11156_7_gram10
private theorem box11156_7_gram8_checked : box11156_7_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_7_gram8_run box11156_7_gram8_left_eq box11156_7_gram8_right_eq box11156_7_gram9_checked box11156_7_gram10_checked

def box11156_7_gram4 : Tree 12 := .split 0 0x0 3 6 (44346197587929) box11156_7_gram5 box11156_7_gram8
private theorem box11156_7_gram4_checked : box11156_7_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram4_run box11156_7_gram4_left_eq box11156_7_gram4_right_eq box11156_7_gram5_checked box11156_7_gram8_checked

private def box11156_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram3_right.bind (run row11156Orientation.signs 3 0x324093644031))).map Grid.toRows)
private def box11156_7_gram11_run0 : Option (Grid 12) := box11156_7_gram11_run0Rows.map Grid.ofRows
private theorem box11156_7_gram11_run0_eq : (box11156_7_gram3_right.bind (run row11156Orientation.signs 3 0x324093644031)) = box11156_7_gram11_run0 := by decide +kernel

private theorem box11156_7_gram11_run : box11156_7_gram3_right.bind (run row11156Orientation.signs 3 0x324093644031) = box11156_7_gram11_run0 :=
  box11156_7_gram11_run0_eq

private def box11156_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram11_run0 0 0 3 6 (44346197587929) false).map Grid.toRows)
private def box11156_7_gram11_left : Option (Grid 12) := box11156_7_gram11_leftRows.map Grid.ofRows
private theorem box11156_7_gram11_left_eq : splitChild? row11156Orientation.signs box11156_7_gram11_run0 0 0 3 6 (44346197587929) false = box11156_7_gram11_left := by decide +kernel

private def box11156_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram11_run0 0 0 3 6 (44346197587929) true).map Grid.toRows)
private def box11156_7_gram11_right : Option (Grid 12) := box11156_7_gram11_rightRows.map Grid.ofRows
private theorem box11156_7_gram11_right_eq : splitChild? row11156Orientation.signs box11156_7_gram11_run0 0 0 3 6 (44346197587929) true = box11156_7_gram11_right := by decide +kernel

private def box11156_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram11_left.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_7_gram12_run0 : Option (Grid 12) := box11156_7_gram12_run0Rows.map Grid.ofRows
private theorem box11156_7_gram12_run0_eq : (box11156_7_gram11_left.bind (run row11156Orientation.signs 1 0x9364)) = box11156_7_gram12_run0 := by decide +kernel

private theorem box11156_7_gram12_run : box11156_7_gram11_left.bind (run row11156Orientation.signs 1 0x9364) = box11156_7_gram12_run0 :=
  box11156_7_gram12_run0_eq

private def box11156_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram12_run0 0 0 3 4 (81926571299188) false).map Grid.toRows)
private def box11156_7_gram12_left : Option (Grid 12) := box11156_7_gram12_leftRows.map Grid.ofRows
private theorem box11156_7_gram12_left_eq : splitChild? row11156Orientation.signs box11156_7_gram12_run0 0 0 3 4 (81926571299188) false = box11156_7_gram12_left := by decide +kernel

private def box11156_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram12_run0 0 0 3 4 (81926571299188) true).map Grid.toRows)
private def box11156_7_gram12_right : Option (Grid 12) := box11156_7_gram12_rightRows.map Grid.ofRows
private theorem box11156_7_gram12_right_eq : splitChild? row11156Orientation.signs box11156_7_gram12_run0 0 0 3 4 (81926571299188) true = box11156_7_gram12_right := by decide +kernel

private def box11156_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram12_left.bind (run row11156Orientation.signs 19 0x80545483804353425042849054bab4a542639043b432324054ba93644263b432904140313240))).map Grid.toRows)
private def box11156_7_gram13_run0 : Option (Grid 12) := box11156_7_gram13_run0Rows.map Grid.ofRows
private theorem box11156_7_gram13_run0_eq : (box11156_7_gram12_left.bind (run row11156Orientation.signs 19 0x80545483804353425042849054bab4a542639043b432324054ba93644263b432904140313240)) = box11156_7_gram13_run0 := by decide +kernel

private theorem box11156_7_gram13_run : box11156_7_gram12_left.bind (run row11156Orientation.signs 19 0x80545483804353425042849054bab4a542639043b432324054ba93644263b432904140313240) = box11156_7_gram13_run0 :=
  box11156_7_gram13_run0_eq

def box11156_7_gram13 : Tree 12 := .close 19 0x80545483804353425042849054bab4a542639043b432324054ba93644263b432904140313240
private theorem box11156_7_gram13_checked : box11156_7_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box11156_7_gram13_run (by decide +kernel)

private def box11156_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram12_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031))).map Grid.toRows)
private def box11156_7_gram14_run0 : Option (Grid 12) := box11156_7_gram14_run0Rows.map Grid.ofRows
private theorem box11156_7_gram14_run0_eq : (box11156_7_gram12_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031)) = box11156_7_gram14_run0 := by decide +kernel

private theorem box11156_7_gram14_run : box11156_7_gram12_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031) = box11156_7_gram14_run0 :=
  box11156_7_gram14_run0_eq

def box11156_7_gram14 : Tree 12 := .close 9 0xa398a341a340a140a0989364904390414031
private theorem box11156_7_gram14_checked : box11156_7_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram14_run (by decide +kernel)

def box11156_7_gram12 : Tree 12 := .split 1 0x9364 3 4 (81926571299188) box11156_7_gram13 box11156_7_gram14
private theorem box11156_7_gram12_checked : box11156_7_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram12_run box11156_7_gram12_left_eq box11156_7_gram12_right_eq box11156_7_gram13_checked box11156_7_gram14_checked

private def box11156_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram11_right.bind (run row11156Orientation.signs 5 0x92439362924393626031))).map Grid.toRows)
private def box11156_7_gram15_run0 : Option (Grid 12) := box11156_7_gram15_run0Rows.map Grid.ofRows
private theorem box11156_7_gram15_run0_eq : (box11156_7_gram11_right.bind (run row11156Orientation.signs 5 0x92439362924393626031)) = box11156_7_gram15_run0 := by decide +kernel

private theorem box11156_7_gram15_run : box11156_7_gram11_right.bind (run row11156Orientation.signs 5 0x92439362924393626031) = box11156_7_gram15_run0 :=
  box11156_7_gram15_run0_eq

private def box11156_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram15_run0 0 0 3 4 (81926571299188) false).map Grid.toRows)
private def box11156_7_gram15_left : Option (Grid 12) := box11156_7_gram15_leftRows.map Grid.ofRows
private theorem box11156_7_gram15_left_eq : splitChild? row11156Orientation.signs box11156_7_gram15_run0 0 0 3 4 (81926571299188) false = box11156_7_gram15_left := by decide +kernel

private def box11156_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram15_run0 0 0 3 4 (81926571299188) true).map Grid.toRows)
private def box11156_7_gram15_right : Option (Grid 12) := box11156_7_gram15_rightRows.map Grid.ofRows
private theorem box11156_7_gram15_right_eq : splitChild? row11156Orientation.signs box11156_7_gram15_run0 0 0 3 4 (81926571299188) true = box11156_7_gram15_right := by decide +kernel

private def box11156_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram15_left.bind (run row11156Orientation.signs 16 0xa341a130a398a0989043a341a340a140a0989364904390626032a04190414031))).map Grid.toRows)
private def box11156_7_gram16_run0 : Option (Grid 12) := box11156_7_gram16_run0Rows.map Grid.ofRows
private theorem box11156_7_gram16_run0_eq : (box11156_7_gram15_left.bind (run row11156Orientation.signs 16 0xa341a130a398a0989043a341a340a140a0989364904390626032a04190414031)) = box11156_7_gram16_run0 := by decide +kernel

private theorem box11156_7_gram16_run : box11156_7_gram15_left.bind (run row11156Orientation.signs 16 0xa341a130a398a0989043a341a340a140a0989364904390626032a04190414031) = box11156_7_gram16_run0 :=
  box11156_7_gram16_run0_eq

def box11156_7_gram16 : Tree 12 := .close 16 0xa341a130a398a0989043a341a340a140a0989364904390626032a04190414031
private theorem box11156_7_gram16_checked : box11156_7_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box11156_7_gram16_run (by decide +kernel)

private def box11156_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram15_right.bind (run row11156Orientation.signs 18 0xa394938484a3a983a3418490a14090a8a398a098936490439062a3426032a04190414031))).map Grid.toRows)
private def box11156_7_gram17_run0 : Option (Grid 12) := box11156_7_gram17_run0Rows.map Grid.ofRows
private theorem box11156_7_gram17_run0_eq : (box11156_7_gram15_right.bind (run row11156Orientation.signs 18 0xa394938484a3a983a3418490a14090a8a398a098936490439062a3426032a04190414031)) = box11156_7_gram17_run0 := by decide +kernel

private theorem box11156_7_gram17_run : box11156_7_gram15_right.bind (run row11156Orientation.signs 18 0xa394938484a3a983a3418490a14090a8a398a098936490439062a3426032a04190414031) = box11156_7_gram17_run0 :=
  box11156_7_gram17_run0_eq

def box11156_7_gram17 : Tree 12 := .close 18 0xa394938484a3a983a3418490a14090a8a398a098936490439062a3426032a04190414031
private theorem box11156_7_gram17_checked : box11156_7_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram17_run (by decide +kernel)

def box11156_7_gram15 : Tree 12 := .split 5 0x92439362924393626031 3 4 (81926571299188) box11156_7_gram16 box11156_7_gram17
private theorem box11156_7_gram15_checked : box11156_7_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box11156_7_gram15_run box11156_7_gram15_left_eq box11156_7_gram15_right_eq box11156_7_gram16_checked box11156_7_gram17_checked

def box11156_7_gram11 : Tree 12 := .split 3 0x324093644031 3 6 (44346197587929) box11156_7_gram12 box11156_7_gram15
private theorem box11156_7_gram11_checked : box11156_7_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_7_gram11_run box11156_7_gram11_left_eq box11156_7_gram11_right_eq box11156_7_gram12_checked box11156_7_gram15_checked

def box11156_7_gram3 : Tree 12 := .split 0 0x0 3 4 (61666581357052) box11156_7_gram4 box11156_7_gram11
private theorem box11156_7_gram3_checked : box11156_7_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram3_run box11156_7_gram3_left_eq box11156_7_gram3_right_eq box11156_7_gram4_checked box11156_7_gram11_checked

private theorem box11156_7_gram18_run : box11156_7_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_7_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_7_gram2_right

private def box11156_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram2_right 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11156_7_gram18_left : Option (Grid 12) := box11156_7_gram18_leftRows.map Grid.ofRows
private theorem box11156_7_gram18_left_eq : splitChild? row11156Orientation.signs box11156_7_gram2_right 0 0 3 4 (61666581357052) false = box11156_7_gram18_left := by decide +kernel

private def box11156_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram2_right 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11156_7_gram18_right : Option (Grid 12) := box11156_7_gram18_rightRows.map Grid.ofRows
private theorem box11156_7_gram18_right_eq : splitChild? row11156Orientation.signs box11156_7_gram2_right 0 0 3 4 (61666581357052) true = box11156_7_gram18_right := by decide +kernel

private theorem box11156_7_gram19_run : box11156_7_gram18_left.bind (run row11156Orientation.signs 0 0x0) = box11156_7_gram18_left :=
  run_from_zero row11156Orientation.signs 0 box11156_7_gram18_left

private def box11156_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram18_left 0 0 3 6 (90745389818228) false).map Grid.toRows)
private def box11156_7_gram19_left : Option (Grid 12) := box11156_7_gram19_leftRows.map Grid.ofRows
private theorem box11156_7_gram19_left_eq : splitChild? row11156Orientation.signs box11156_7_gram18_left 0 0 3 6 (90745389818228) false = box11156_7_gram19_left := by decide +kernel

private def box11156_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram18_left 0 0 3 6 (90745389818228) true).map Grid.toRows)
private def box11156_7_gram19_right : Option (Grid 12) := box11156_7_gram19_rightRows.map Grid.ofRows
private theorem box11156_7_gram19_right_eq : splitChild? row11156Orientation.signs box11156_7_gram18_left 0 0 3 6 (90745389818228) true = box11156_7_gram19_right := by decide +kernel

private theorem box11156_7_gram20_run : box11156_7_gram19_left.bind (run row11156Orientation.signs 0 0x0) = box11156_7_gram19_left :=
  run_from_zero row11156Orientation.signs 0 box11156_7_gram19_left

private def box11156_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram19_left 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11156_7_gram20_left : Option (Grid 12) := box11156_7_gram20_leftRows.map Grid.ofRows
private theorem box11156_7_gram20_left_eq : splitChild? row11156Orientation.signs box11156_7_gram19_left 0 0 3 4 (41406591414916) false = box11156_7_gram20_left := by decide +kernel

private def box11156_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram19_left 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11156_7_gram20_right : Option (Grid 12) := box11156_7_gram20_rightRows.map Grid.ofRows
private theorem box11156_7_gram20_right_eq : splitChild? row11156Orientation.signs box11156_7_gram19_left 0 0 3 4 (41406591414916) true = box11156_7_gram20_right := by decide +kernel

private def box11156_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram20_left.bind (run row11156Orientation.signs 7 0xa098904332409364a34190414031))).map Grid.toRows)
private def box11156_7_gram21_run0 : Option (Grid 12) := box11156_7_gram21_run0Rows.map Grid.ofRows
private theorem box11156_7_gram21_run0_eq : (box11156_7_gram20_left.bind (run row11156Orientation.signs 7 0xa098904332409364a34190414031)) = box11156_7_gram21_run0 := by decide +kernel

private theorem box11156_7_gram21_run : box11156_7_gram20_left.bind (run row11156Orientation.signs 7 0xa098904332409364a34190414031) = box11156_7_gram21_run0 :=
  box11156_7_gram21_run0_eq

private def box11156_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram21_run0 0 0 3 6 (79145591760653) false).map Grid.toRows)
private def box11156_7_gram21_left : Option (Grid 12) := box11156_7_gram21_leftRows.map Grid.ofRows
private theorem box11156_7_gram21_left_eq : splitChild? row11156Orientation.signs box11156_7_gram21_run0 0 0 3 6 (79145591760653) false = box11156_7_gram21_left := by decide +kernel

private def box11156_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram21_run0 0 0 3 6 (79145591760653) true).map Grid.toRows)
private def box11156_7_gram21_right : Option (Grid 12) := box11156_7_gram21_rightRows.map Grid.ofRows
private theorem box11156_7_gram21_right_eq : splitChild? row11156Orientation.signs box11156_7_gram21_run0 0 0 3 6 (79145591760653) true = box11156_7_gram21_right := by decide +kernel

private def box11156_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram21_left.bind (run row11156Orientation.signs 32 0xb37575a453847583b3425342324054bab4a6b4a5b2a542a5a254a76387638463a263a643a36154ba87a986a9b6a7b4a6b673a763a163a643b3423260a398a340a084a674a7648493746360317430b4a5936454637063614360436031))).map Grid.toRows)
private def box11156_7_gram22_run0 : Option (Grid 12) := box11156_7_gram22_run0Rows.map Grid.ofRows
private theorem box11156_7_gram22_run0_eq : (box11156_7_gram21_left.bind (run row11156Orientation.signs 32 0xb37575a453847583b3425342324054bab4a6b4a5b2a542a5a254a76387638463a263a643a36154ba87a986a9b6a7b4a6b673a763a163a643b3423260a398a340a084a674a7648493746360317430b4a5936454637063614360436031)) = box11156_7_gram22_run0 := by decide +kernel

private def box11156_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram22_run0.bind (run row11156Orientation.signs 14 0xb37575a453847583b3425342324054bab4a6b4a5b2a542a5a254a763))).map Grid.toRows)
private def box11156_7_gram22_run32 : Option (Grid 12) := box11156_7_gram22_run32Rows.map Grid.ofRows
private theorem box11156_7_gram22_run32_eq : (box11156_7_gram22_run0.bind (run row11156Orientation.signs 14 0xb37575a453847583b3425342324054bab4a6b4a5b2a542a5a254a763)) = box11156_7_gram22_run32 := by decide +kernel

private theorem box11156_7_gram22_run : box11156_7_gram21_left.bind (run row11156Orientation.signs 46 0xb37575a453847583b3425342324054bab4a6b4a5b2a542a5a254a76387638463a263a643a36154ba87a986a9b6a7b4a6b673a763a163a643b3423260a398a340a084a674a7648493746360317430b4a5936454637063614360436031) = box11156_7_gram22_run32 :=
  run_from_eq row11156Orientation.signs 32 14 0xb37575a453847583b3425342324054bab4a6b4a5b2a542a5a254a76387638463a263a643a36154ba87a986a9b6a7b4a6b673a763a163a643b3423260a398a340a084a674a7648493746360317430b4a5936454637063614360436031 box11156_7_gram22_run0_eq (box11156_7_gram22_run32_eq)

def box11156_7_gram22 : Tree 12 := .close 46 0xb37575a453847583b3425342324054bab4a6b4a5b2a542a5a254a76387638463a263a643a36154ba87a986a9b6a7b4a6b673a763a163a643b3423260a398a340a084a674a7648493746360317430b4a5936454637063614360436031
private theorem box11156_7_gram22_checked : box11156_7_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box11156_7_gram22_run (by decide +kernel)

private def box11156_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram21_right.bind (run row11156Orientation.signs 32 0x80b7b085b87380738763706360b25062b342b04265ba86a9b2a5b0a5b3a4a254b673b073a643a24350435062b342a36165ba54bab4a65386b4a5b2a5b3a45384a254b6738463a163b34254ba86a9b4a653a6b4a5b2a5b3a4a254b673b342876154bab4a681a6b4a58163a643a243a36154ba86a9b4a6a643a143a398a3406194a084a6748493b67374639143b3427430b4a59364546371637063654360436031))).map Grid.toRows)
private def box11156_7_gram23_run0 : Option (Grid 12) := box11156_7_gram23_run0Rows.map Grid.ofRows
private theorem box11156_7_gram23_run0_eq : (box11156_7_gram21_right.bind (run row11156Orientation.signs 32 0x80b7b085b87380738763706360b25062b342b04265ba86a9b2a5b0a5b3a4a254b673b073a643a24350435062b342a36165ba54bab4a65386b4a5b2a5b3a45384a254b6738463a163b34254ba86a9b4a653a6b4a5b2a5b3a4a254b673b342876154bab4a681a6b4a58163a643a243a36154ba86a9b4a6a643a143a398a3406194a084a6748493b67374639143b3427430b4a59364546371637063654360436031)) = box11156_7_gram23_run0 := by decide +kernel

private def box11156_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram23_run0.bind (run row11156Orientation.signs 32 0x80b7b085b87380738763706360b25062b342b04265ba86a9b2a5b0a5b3a4a254b673b073a643a24350435062b342a36165ba54bab4a65386b4a5b2a5b3a45384a254b6738463a163b34254ba86a9b4a653a6b4a5b2a5b3a4a254b673b3428761))).map Grid.toRows)
private def box11156_7_gram23_run32 : Option (Grid 12) := box11156_7_gram23_run32Rows.map Grid.ofRows
private theorem box11156_7_gram23_run32_eq : (box11156_7_gram23_run0.bind (run row11156Orientation.signs 32 0x80b7b085b87380738763706360b25062b342b04265ba86a9b2a5b0a5b3a4a254b673b073a643a24350435062b342a36165ba54bab4a65386b4a5b2a5b3a45384a254b6738463a163b34254ba86a9b4a653a6b4a5b2a5b3a4a254b673b3428761)) = box11156_7_gram23_run32 := by decide +kernel

private def box11156_7_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram23_run32.bind (run row11156Orientation.signs 16 0x80b7b085b87380738763706360b25062b342b04265ba86a9b2a5b0a5b3a4a254))).map Grid.toRows)
private def box11156_7_gram23_run64 : Option (Grid 12) := box11156_7_gram23_run64Rows.map Grid.ofRows
private theorem box11156_7_gram23_run64_eq : (box11156_7_gram23_run32.bind (run row11156Orientation.signs 16 0x80b7b085b87380738763706360b25062b342b04265ba86a9b2a5b0a5b3a4a254)) = box11156_7_gram23_run64 := by decide +kernel

private theorem box11156_7_gram23_run : box11156_7_gram21_right.bind (run row11156Orientation.signs 80 0x80b7b085b87380738763706360b25062b342b04265ba86a9b2a5b0a5b3a4a254b673b073a643a24350435062b342a36165ba54bab4a65386b4a5b2a5b3a45384a254b6738463a163b34254ba86a9b4a653a6b4a5b2a5b3a4a254b673b342876154bab4a681a6b4a58163a643a243a36154ba86a9b4a6a643a143a398a3406194a084a6748493b67374639143b3427430b4a59364546371637063654360436031) = box11156_7_gram23_run64 :=
  run_from_eq row11156Orientation.signs 32 48 0x80b7b085b87380738763706360b25062b342b04265ba86a9b2a5b0a5b3a4a254b673b073a643a24350435062b342a36165ba54bab4a65386b4a5b2a5b3a45384a254b6738463a163b34254ba86a9b4a653a6b4a5b2a5b3a4a254b673b342876154bab4a681a6b4a58163a643a243a36154ba86a9b4a6a643a143a398a3406194a084a6748493b67374639143b3427430b4a59364546371637063654360436031 box11156_7_gram23_run0_eq (run_from_eq row11156Orientation.signs 32 16 0x80b7b085b87380738763706360b25062b342b04265ba86a9b2a5b0a5b3a4a254b673b073a643a24350435062b342a36165ba54bab4a65386b4a5b2a5b3a45384a254b6738463a163b34254ba86a9b4a653a6b4a5b2a5b3a4a254b673b3428761 box11156_7_gram23_run32_eq (box11156_7_gram23_run64_eq))

def box11156_7_gram23 : Tree 12 := .close 80 0x80b7b085b87380738763706360b25062b342b04265ba86a9b2a5b0a5b3a4a254b673b073a643a24350435062b342a36165ba54bab4a65386b4a5b2a5b3a45384a254b6738463a163b34254ba86a9b4a653a6b4a5b2a5b3a4a254b673b342876154bab4a681a6b4a58163a643a243a36154ba86a9b4a6a643a143a398a3406194a084a6748493b67374639143b3427430b4a59364546371637063654360436031
private theorem box11156_7_gram23_checked : box11156_7_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram23_run (by decide +kernel)

def box11156_7_gram21 : Tree 12 := .split 7 0xa098904332409364a34190414031 3 6 (79145591760653) box11156_7_gram22 box11156_7_gram23
private theorem box11156_7_gram21_checked : box11156_7_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram21_run box11156_7_gram21_left_eq box11156_7_gram21_right_eq box11156_7_gram22_checked box11156_7_gram23_checked

private def box11156_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram20_right.bind (run row11156Orientation.signs 14 0xb372b342b376b4a5b6737263b63254bab342b4323240b4a554634031))).map Grid.toRows)
private def box11156_7_gram24_run0 : Option (Grid 12) := box11156_7_gram24_run0Rows.map Grid.ofRows
private theorem box11156_7_gram24_run0_eq : (box11156_7_gram20_right.bind (run row11156Orientation.signs 14 0xb372b342b376b4a5b6737263b63254bab342b4323240b4a554634031)) = box11156_7_gram24_run0 := by decide +kernel

private theorem box11156_7_gram24_run : box11156_7_gram20_right.bind (run row11156Orientation.signs 14 0xb372b342b376b4a5b6737263b63254bab342b4323240b4a554634031) = box11156_7_gram24_run0 :=
  box11156_7_gram24_run0_eq

def box11156_7_gram24 : Tree 12 := .close 14 0xb372b342b376b4a5b6737263b63254bab342b4323240b4a554634031
private theorem box11156_7_gram24_checked : box11156_7_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram24_run (by decide +kernel)

def box11156_7_gram20 : Tree 12 := .split 0 0x0 3 4 (41406591414916) box11156_7_gram21 box11156_7_gram24
private theorem box11156_7_gram20_checked : box11156_7_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram20_run box11156_7_gram20_left_eq box11156_7_gram20_right_eq box11156_7_gram21_checked box11156_7_gram24_checked

private theorem box11156_7_gram25_run : box11156_7_gram19_right.bind (run row11156Orientation.signs 0 0x0) = box11156_7_gram19_right :=
  run_from_zero row11156Orientation.signs 0 box11156_7_gram19_right

private def box11156_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram19_right 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11156_7_gram25_left : Option (Grid 12) := box11156_7_gram25_leftRows.map Grid.ofRows
private theorem box11156_7_gram25_left_eq : splitChild? row11156Orientation.signs box11156_7_gram19_right 0 0 3 4 (41406591414916) false = box11156_7_gram25_left := by decide +kernel

private def box11156_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram19_right 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11156_7_gram25_right : Option (Grid 12) := box11156_7_gram25_rightRows.map Grid.ofRows
private theorem box11156_7_gram25_right_eq : splitChild? row11156Orientation.signs box11156_7_gram19_right 0 0 3 4 (41406591414916) true = box11156_7_gram25_right := by decide +kernel

private def box11156_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram25_left.bind (run row11156Orientation.signs 5 0x74327263904132404031))).map Grid.toRows)
private def box11156_7_gram26_run0 : Option (Grid 12) := box11156_7_gram26_run0Rows.map Grid.ofRows
private theorem box11156_7_gram26_run0_eq : (box11156_7_gram25_left.bind (run row11156Orientation.signs 5 0x74327263904132404031)) = box11156_7_gram26_run0 := by decide +kernel

private theorem box11156_7_gram26_run : box11156_7_gram25_left.bind (run row11156Orientation.signs 5 0x74327263904132404031) = box11156_7_gram26_run0 :=
  box11156_7_gram26_run0_eq

private def box11156_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram26_run0 0 0 3 6 (102345187875803) false).map Grid.toRows)
private def box11156_7_gram26_left : Option (Grid 12) := box11156_7_gram26_leftRows.map Grid.ofRows
private theorem box11156_7_gram26_left_eq : splitChild? row11156Orientation.signs box11156_7_gram26_run0 0 0 3 6 (102345187875803) false = box11156_7_gram26_left := by decide +kernel

private def box11156_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram26_run0 0 0 3 6 (102345187875803) true).map Grid.toRows)
private def box11156_7_gram26_right : Option (Grid 12) := box11156_7_gram26_rightRows.map Grid.ofRows
private theorem box11156_7_gram26_right_eq : splitChild? row11156Orientation.signs box11156_7_gram26_run0 0 0 3 6 (102345187875803) true = box11156_7_gram26_right := by decide +kernel

private def box11156_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram26_left.bind (run row11156Orientation.signs 8 0xa340a084a09884939043b4a593645463))).map Grid.toRows)
private def box11156_7_gram27_run0 : Option (Grid 12) := box11156_7_gram27_run0Rows.map Grid.ofRows
private theorem box11156_7_gram27_run0_eq : (box11156_7_gram26_left.bind (run row11156Orientation.signs 8 0xa340a084a09884939043b4a593645463)) = box11156_7_gram27_run0 := by decide +kernel

private theorem box11156_7_gram27_run : box11156_7_gram26_left.bind (run row11156Orientation.signs 8 0xa340a084a09884939043b4a593645463) = box11156_7_gram27_run0 :=
  box11156_7_gram27_run0_eq

private def box11156_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram27_run0 0 0 3 4 (31276596443848) false).map Grid.toRows)
private def box11156_7_gram27_left : Option (Grid 12) := box11156_7_gram27_leftRows.map Grid.ofRows
private theorem box11156_7_gram27_left_eq : splitChild? row11156Orientation.signs box11156_7_gram27_run0 0 0 3 4 (31276596443848) false = box11156_7_gram27_left := by decide +kernel

private def box11156_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram27_run0 0 0 3 4 (31276596443848) true).map Grid.toRows)
private def box11156_7_gram27_right : Option (Grid 12) := box11156_7_gram27_rightRows.map Grid.ofRows
private theorem box11156_7_gram27_right_eq : splitChild? row11156Orientation.signs box11156_7_gram27_run0 0 0 3 4 (31276596443848) true = box11156_7_gram27_right := by decide +kernel

private def box11156_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram27_left.bind (run row11156Orientation.signs 32 0xb873b372b36272b17261213032b6b1a6b2a5b3a4a254b483b1837183b873b673b342b63254bab4a6b4a5b2a5b3a4a2548763a643a2438761a36154ba86a9b4a6a16484938193b673a643b3423240a398a67493647463716381436143a3414031))).map Grid.toRows)
private def box11156_7_gram28_run0 : Option (Grid 12) := box11156_7_gram28_run0Rows.map Grid.ofRows
private theorem box11156_7_gram28_run0_eq : (box11156_7_gram27_left.bind (run row11156Orientation.signs 32 0xb873b372b36272b17261213032b6b1a6b2a5b3a4a254b483b1837183b873b673b342b63254bab4a6b4a5b2a5b3a4a2548763a643a2438761a36154ba86a9b4a6a16484938193b673a643b3423240a398a67493647463716381436143a3414031)) = box11156_7_gram28_run0 := by decide +kernel

private def box11156_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram28_run0.bind (run row11156Orientation.signs 16 0xb873b372b36272b17261213032b6b1a6b2a5b3a4a254b483b1837183b873b673))).map Grid.toRows)
private def box11156_7_gram28_run32 : Option (Grid 12) := box11156_7_gram28_run32Rows.map Grid.ofRows
private theorem box11156_7_gram28_run32_eq : (box11156_7_gram28_run0.bind (run row11156Orientation.signs 16 0xb873b372b36272b17261213032b6b1a6b2a5b3a4a254b483b1837183b873b673)) = box11156_7_gram28_run32 := by decide +kernel

private theorem box11156_7_gram28_run : box11156_7_gram27_left.bind (run row11156Orientation.signs 48 0xb873b372b36272b17261213032b6b1a6b2a5b3a4a254b483b1837183b873b673b342b63254bab4a6b4a5b2a5b3a4a2548763a643a2438761a36154ba86a9b4a6a16484938193b673a643b3423240a398a67493647463716381436143a3414031) = box11156_7_gram28_run32 :=
  run_from_eq row11156Orientation.signs 32 16 0xb873b372b36272b17261213032b6b1a6b2a5b3a4a254b483b1837183b873b673b342b63254bab4a6b4a5b2a5b3a4a2548763a643a2438761a36154ba86a9b4a6a16484938193b673a643b3423240a398a67493647463716381436143a3414031 box11156_7_gram28_run0_eq (box11156_7_gram28_run32_eq)

def box11156_7_gram28 : Tree 12 := .close 48 0xb873b372b36272b17261213032b6b1a6b2a5b3a4a254b483b1837183b873b673b342b63254bab4a6b4a5b2a5b3a4a2548763a643a2438761a36154ba86a9b4a6a16484938193b673a643b3423240a398a67493647463716381436143a3414031
private theorem box11156_7_gram28_checked : box11156_7_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box11156_7_gram28_run (by decide +kernel)

private def box11156_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram27_right.bind (run row11156Orientation.signs 10 0x42a54263a243a3413240a140a39893644031a340))).map Grid.toRows)
private def box11156_7_gram29_run0 : Option (Grid 12) := box11156_7_gram29_run0Rows.map Grid.ofRows
private theorem box11156_7_gram29_run0_eq : (box11156_7_gram27_right.bind (run row11156Orientation.signs 10 0x42a54263a243a3413240a140a39893644031a340)) = box11156_7_gram29_run0 := by decide +kernel

private theorem box11156_7_gram29_run : box11156_7_gram27_right.bind (run row11156Orientation.signs 10 0x42a54263a243a3413240a140a39893644031a340) = box11156_7_gram29_run0 :=
  box11156_7_gram29_run0_eq

def box11156_7_gram29 : Tree 12 := .close 10 0x42a54263a243a3413240a140a39893644031a340
private theorem box11156_7_gram29_checked : box11156_7_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram29_run (by decide +kernel)

def box11156_7_gram27 : Tree 12 := .split 8 0xa340a084a09884939043b4a593645463 3 4 (31276596443848) box11156_7_gram28 box11156_7_gram29
private theorem box11156_7_gram27_checked : box11156_7_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram27_run box11156_7_gram27_left_eq box11156_7_gram27_right_eq box11156_7_gram28_checked box11156_7_gram29_checked

private def box11156_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram26_right.bind (run row11156Orientation.signs 2 0xb4a55463))).map Grid.toRows)
private def box11156_7_gram30_run0 : Option (Grid 12) := box11156_7_gram30_run0Rows.map Grid.ofRows
private theorem box11156_7_gram30_run0_eq : (box11156_7_gram26_right.bind (run row11156Orientation.signs 2 0xb4a55463)) = box11156_7_gram30_run0 := by decide +kernel

private theorem box11156_7_gram30_run : box11156_7_gram26_right.bind (run row11156Orientation.signs 2 0xb4a55463) = box11156_7_gram30_run0 :=
  box11156_7_gram30_run0_eq

private def box11156_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram30_run0 0 0 3 4 (31276596443848) false).map Grid.toRows)
private def box11156_7_gram30_left : Option (Grid 12) := box11156_7_gram30_leftRows.map Grid.ofRows
private theorem box11156_7_gram30_left_eq : splitChild? row11156Orientation.signs box11156_7_gram30_run0 0 0 3 4 (31276596443848) false = box11156_7_gram30_left := by decide +kernel

private def box11156_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram30_run0 0 0 3 4 (31276596443848) true).map Grid.toRows)
private def box11156_7_gram30_right : Option (Grid 12) := box11156_7_gram30_rightRows.map Grid.ofRows
private theorem box11156_7_gram30_right_eq : splitChild? row11156Orientation.signs box11156_7_gram30_run0 0 0 3 4 (31276596443848) true = box11156_7_gram30_right := by decide +kernel

private def box11156_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram30_left.bind (run row11156Orientation.signs 32 0x65ba54bab8a6b476b4a5b2a5b685a254b673b34265ba54bab8a6b476b4a5b2a5b685a254b673b34254bab8a6b476b4a5b2a5b685a254b6735463b34265bab8a6b4a5b6735463b34265bab4a5b685546365bab8a6b673b342b4a5546365bab673b342b4a5546365ba86a9a643a2437261a3986194a364b673b1439143b3423240a674a764936474636543a3414031))).map Grid.toRows)
private def box11156_7_gram31_run0 : Option (Grid 12) := box11156_7_gram31_run0Rows.map Grid.ofRows
private theorem box11156_7_gram31_run0_eq : (box11156_7_gram30_left.bind (run row11156Orientation.signs 32 0x65ba54bab8a6b476b4a5b2a5b685a254b673b34265ba54bab8a6b476b4a5b2a5b685a254b673b34254bab8a6b476b4a5b2a5b685a254b6735463b34265bab8a6b4a5b6735463b34265bab4a5b685546365bab8a6b673b342b4a5546365bab673b342b4a5546365ba86a9a643a2437261a3986194a364b673b1439143b3423240a674a764936474636543a3414031)) = box11156_7_gram31_run0 := by decide +kernel

private def box11156_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram31_run0.bind (run row11156Orientation.signs 32 0x65ba54bab8a6b476b4a5b2a5b685a254b673b34265ba54bab8a6b476b4a5b2a5b685a254b673b34254bab8a6b476b4a5b2a5b685a254b6735463b34265bab8a6b4a5b6735463b34265bab4a5b685))).map Grid.toRows)
private def box11156_7_gram31_run32 : Option (Grid 12) := box11156_7_gram31_run32Rows.map Grid.ofRows
private theorem box11156_7_gram31_run32_eq : (box11156_7_gram31_run0.bind (run row11156Orientation.signs 32 0x65ba54bab8a6b476b4a5b2a5b685a254b673b34265ba54bab8a6b476b4a5b2a5b685a254b673b34254bab8a6b476b4a5b2a5b685a254b6735463b34265bab8a6b4a5b6735463b34265bab4a5b685)) = box11156_7_gram31_run32 := by decide +kernel

private def box11156_7_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram31_run32.bind (run row11156Orientation.signs 7 0x65ba54bab8a6b476b4a5b2a5b685))).map Grid.toRows)
private def box11156_7_gram31_run64 : Option (Grid 12) := box11156_7_gram31_run64Rows.map Grid.ofRows
private theorem box11156_7_gram31_run64_eq : (box11156_7_gram31_run32.bind (run row11156Orientation.signs 7 0x65ba54bab8a6b476b4a5b2a5b685)) = box11156_7_gram31_run64 := by decide +kernel

private theorem box11156_7_gram31_run : box11156_7_gram30_left.bind (run row11156Orientation.signs 71 0x65ba54bab8a6b476b4a5b2a5b685a254b673b34265ba54bab8a6b476b4a5b2a5b685a254b673b34254bab8a6b476b4a5b2a5b685a254b6735463b34265bab8a6b4a5b6735463b34265bab4a5b685546365bab8a6b673b342b4a5546365bab673b342b4a5546365ba86a9a643a2437261a3986194a364b673b1439143b3423240a674a764936474636543a3414031) = box11156_7_gram31_run64 :=
  run_from_eq row11156Orientation.signs 32 39 0x65ba54bab8a6b476b4a5b2a5b685a254b673b34265ba54bab8a6b476b4a5b2a5b685a254b673b34254bab8a6b476b4a5b2a5b685a254b6735463b34265bab8a6b4a5b6735463b34265bab4a5b685546365bab8a6b673b342b4a5546365bab673b342b4a5546365ba86a9a643a2437261a3986194a364b673b1439143b3423240a674a764936474636543a3414031 box11156_7_gram31_run0_eq (run_from_eq row11156Orientation.signs 32 7 0x65ba54bab8a6b476b4a5b2a5b685a254b673b34265ba54bab8a6b476b4a5b2a5b685a254b673b34254bab8a6b476b4a5b2a5b685a254b6735463b34265bab8a6b4a5b6735463b34265bab4a5b685 box11156_7_gram31_run32_eq (box11156_7_gram31_run64_eq))

private def box11156_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram31_run64 0 0 3 6 (108145086904590) false).map Grid.toRows)
private def box11156_7_gram31_left : Option (Grid 12) := box11156_7_gram31_leftRows.map Grid.ofRows
private theorem box11156_7_gram31_left_eq : splitChild? row11156Orientation.signs box11156_7_gram31_run64 0 0 3 6 (108145086904590) false = box11156_7_gram31_left := by decide +kernel

private def box11156_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram31_run64 0 0 3 6 (108145086904590) true).map Grid.toRows)
private def box11156_7_gram31_right : Option (Grid 12) := box11156_7_gram31_rightRows.map Grid.ofRows
private theorem box11156_7_gram31_right_eq : splitChild? row11156Orientation.signs box11156_7_gram31_run64 0 0 3 6 (108145086904590) true = box11156_7_gram31_right := by decide +kernel

private def box11156_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram31_left.bind (run row11156Orientation.signs 26 0xb152b1425142b132b2717261213054ba42b732b732b6b1a6b476b376b4a5b2a5b68551a4a164a254b673746372637163a643b342))).map Grid.toRows)
private def box11156_7_gram32_run0 : Option (Grid 12) := box11156_7_gram32_run0Rows.map Grid.ofRows
private theorem box11156_7_gram32_run0_eq : (box11156_7_gram31_left.bind (run row11156Orientation.signs 26 0xb152b1425142b132b2717261213054ba42b732b732b6b1a6b476b376b4a5b2a5b68551a4a164a254b673746372637163a643b342)) = box11156_7_gram32_run0 := by decide +kernel

private theorem box11156_7_gram32_run : box11156_7_gram31_left.bind (run row11156Orientation.signs 26 0xb152b1425142b132b2717261213054ba42b732b732b6b1a6b476b376b4a5b2a5b68551a4a164a254b673746372637163a643b342) = box11156_7_gram32_run0 :=
  box11156_7_gram32_run0_eq

def box11156_7_gram32 : Tree 12 := .close 26 0xb152b1425142b132b2717261213054ba42b732b732b6b1a6b476b376b4a5b2a5b68551a4a164a254b673746372637163a643b342
private theorem box11156_7_gram32_checked : box11156_7_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box11156_7_gram32_run (by decide +kernel)

private def box11156_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram31_right.bind (run row11156Orientation.signs 12 0x32b732b6b376b2a5b685a254b673726342636543b3423261))).map Grid.toRows)
private def box11156_7_gram33_run0 : Option (Grid 12) := box11156_7_gram33_run0Rows.map Grid.ofRows
private theorem box11156_7_gram33_run0_eq : (box11156_7_gram31_right.bind (run row11156Orientation.signs 12 0x32b732b6b376b2a5b685a254b673726342636543b3423261)) = box11156_7_gram33_run0 := by decide +kernel

private theorem box11156_7_gram33_run : box11156_7_gram31_right.bind (run row11156Orientation.signs 12 0x32b732b6b376b2a5b685a254b673726342636543b3423261) = box11156_7_gram33_run0 :=
  box11156_7_gram33_run0_eq

def box11156_7_gram33 : Tree 12 := .close 12 0x32b732b6b376b2a5b685a254b673726342636543b3423261
private theorem box11156_7_gram33_checked : box11156_7_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram33_run (by decide +kernel)

def box11156_7_gram31 : Tree 12 := .split 71 0x65ba54bab8a6b476b4a5b2a5b685a254b673b34265ba54bab8a6b476b4a5b2a5b685a254b673b34254bab8a6b476b4a5b2a5b685a254b6735463b34265bab8a6b4a5b6735463b34265bab4a5b685546365bab8a6b673b342b4a5546365bab673b342b4a5546365ba86a9a643a2437261a3986194a364b673b1439143b3423240a674a764936474636543a3414031 3 6 (108145086904590) box11156_7_gram32 box11156_7_gram33
private theorem box11156_7_gram31_checked : box11156_7_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram31_run box11156_7_gram31_left_eq box11156_7_gram31_right_eq box11156_7_gram32_checked box11156_7_gram33_checked

private def box11156_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram30_right.bind (run row11156Orientation.signs 8 0xb2737263b3423240b4a5326454634031))).map Grid.toRows)
private def box11156_7_gram34_run0 : Option (Grid 12) := box11156_7_gram34_run0Rows.map Grid.ofRows
private theorem box11156_7_gram34_run0_eq : (box11156_7_gram30_right.bind (run row11156Orientation.signs 8 0xb2737263b3423240b4a5326454634031)) = box11156_7_gram34_run0 := by decide +kernel

private theorem box11156_7_gram34_run : box11156_7_gram30_right.bind (run row11156Orientation.signs 8 0xb2737263b3423240b4a5326454634031) = box11156_7_gram34_run0 :=
  box11156_7_gram34_run0_eq

def box11156_7_gram34 : Tree 12 := .close 8 0xb2737263b3423240b4a5326454634031
private theorem box11156_7_gram34_checked : box11156_7_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram34_run (by decide +kernel)

def box11156_7_gram30 : Tree 12 := .split 2 0xb4a55463 3 4 (31276596443848) box11156_7_gram31 box11156_7_gram34
private theorem box11156_7_gram30_checked : box11156_7_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box11156_7_gram30_run box11156_7_gram30_left_eq box11156_7_gram30_right_eq box11156_7_gram31_checked box11156_7_gram34_checked

def box11156_7_gram26 : Tree 12 := .split 5 0x74327263904132404031 3 6 (102345187875803) box11156_7_gram27 box11156_7_gram30
private theorem box11156_7_gram26_checked : box11156_7_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram26_run box11156_7_gram26_left_eq box11156_7_gram26_right_eq box11156_7_gram27_checked box11156_7_gram30_checked

private def box11156_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram25_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_7_gram35_run0 : Option (Grid 12) := box11156_7_gram35_run0Rows.map Grid.ofRows
private theorem box11156_7_gram35_run0_eq : (box11156_7_gram25_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031)) = box11156_7_gram35_run0 := by decide +kernel

private theorem box11156_7_gram35_run : box11156_7_gram25_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031) = box11156_7_gram35_run0 :=
  box11156_7_gram35_run0_eq

def box11156_7_gram35 : Tree 12 := .close 7 0x32b77263b3423240b4a554634031
private theorem box11156_7_gram35_checked : box11156_7_gram35.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram35_run (by decide +kernel)

def box11156_7_gram25 : Tree 12 := .split 0 0x0 3 4 (41406591414916) box11156_7_gram26 box11156_7_gram35
private theorem box11156_7_gram25_checked : box11156_7_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box11156_7_gram25_run box11156_7_gram25_left_eq box11156_7_gram25_right_eq box11156_7_gram26_checked box11156_7_gram35_checked

def box11156_7_gram19 : Tree 12 := .split 0 0x0 3 6 (90745389818228) box11156_7_gram20 box11156_7_gram25
private theorem box11156_7_gram19_checked : box11156_7_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram19_run box11156_7_gram19_left_eq box11156_7_gram19_right_eq box11156_7_gram20_checked box11156_7_gram25_checked

private def box11156_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram18_right.bind (run row11156Orientation.signs 4 0x9243324093644031))).map Grid.toRows)
private def box11156_7_gram36_run0 : Option (Grid 12) := box11156_7_gram36_run0Rows.map Grid.ofRows
private theorem box11156_7_gram36_run0_eq : (box11156_7_gram18_right.bind (run row11156Orientation.signs 4 0x9243324093644031)) = box11156_7_gram36_run0 := by decide +kernel

private theorem box11156_7_gram36_run : box11156_7_gram18_right.bind (run row11156Orientation.signs 4 0x9243324093644031) = box11156_7_gram36_run0 :=
  box11156_7_gram36_run0_eq

private def box11156_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram36_run0 0 0 3 6 (90614418554116) false).map Grid.toRows)
private def box11156_7_gram36_left : Option (Grid 12) := box11156_7_gram36_leftRows.map Grid.ofRows
private theorem box11156_7_gram36_left_eq : splitChild? row11156Orientation.signs box11156_7_gram36_run0 0 0 3 6 (90614418554116) false = box11156_7_gram36_left := by decide +kernel

private def box11156_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram36_run0 0 0 3 6 (90614418554116) true).map Grid.toRows)
private def box11156_7_gram36_right : Option (Grid 12) := box11156_7_gram36_rightRows.map Grid.ofRows
private theorem box11156_7_gram36_right_eq : splitChild? row11156Orientation.signs box11156_7_gram36_run0 0 0 3 6 (90614418554116) true = box11156_7_gram36_right := by decide +kernel

private def box11156_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram36_left.bind (run row11156Orientation.signs 14 0xa09880438490a340a09890439362906260426032b4a5926454634263))).map Grid.toRows)
private def box11156_7_gram37_run0 : Option (Grid 12) := box11156_7_gram37_run0Rows.map Grid.ofRows
private theorem box11156_7_gram37_run0_eq : (box11156_7_gram36_left.bind (run row11156Orientation.signs 14 0xa09880438490a340a09890439362906260426032b4a5926454634263)) = box11156_7_gram37_run0 := by decide +kernel

private theorem box11156_7_gram37_run : box11156_7_gram36_left.bind (run row11156Orientation.signs 14 0xa09880438490a340a09890439362906260426032b4a5926454634263) = box11156_7_gram37_run0 :=
  box11156_7_gram37_run0_eq

private def box11156_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram37_run0 0 0 3 4 (81926571299188) false).map Grid.toRows)
private def box11156_7_gram37_left : Option (Grid 12) := box11156_7_gram37_leftRows.map Grid.ofRows
private theorem box11156_7_gram37_left_eq : splitChild? row11156Orientation.signs box11156_7_gram37_run0 0 0 3 4 (81926571299188) false = box11156_7_gram37_left := by decide +kernel

private def box11156_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram37_run0 0 0 3 4 (81926571299188) true).map Grid.toRows)
private def box11156_7_gram37_right : Option (Grid 12) := box11156_7_gram37_rightRows.map Grid.ofRows
private theorem box11156_7_gram37_right_eq : splitChild? row11156Orientation.signs box11156_7_gram37_run0 0 0 3 4 (81926571299188) true = box11156_7_gram37_right := by decide +kernel

private def box11156_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram37_left.bind (run row11156Orientation.signs 22 0xb2a3b2737263a243b372b3427261a3413240a140a398b3769364b673726342632143b342b632a04140313240))).map Grid.toRows)
private def box11156_7_gram38_run0 : Option (Grid 12) := box11156_7_gram38_run0Rows.map Grid.ofRows
private theorem box11156_7_gram38_run0_eq : (box11156_7_gram37_left.bind (run row11156Orientation.signs 22 0xb2a3b2737263a243b372b3427261a3413240a140a398b3769364b673726342632143b342b632a04140313240)) = box11156_7_gram38_run0 := by decide +kernel

private theorem box11156_7_gram38_run : box11156_7_gram37_left.bind (run row11156Orientation.signs 22 0xb2a3b2737263a243b372b3427261a3413240a140a398b3769364b673726342632143b342b632a04140313240) = box11156_7_gram38_run0 :=
  box11156_7_gram38_run0_eq

def box11156_7_gram38 : Tree 12 := .close 22 0xb2a3b2737263a243b372b3427261a3413240a140a398b3769364b673726342632143b342b632a04140313240
private theorem box11156_7_gram38_checked : box11156_7_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box11156_7_gram38_run (by decide +kernel)

private def box11156_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram37_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_7_gram39_run0 : Option (Grid 12) := box11156_7_gram39_run0Rows.map Grid.ofRows
private theorem box11156_7_gram39_run0_eq : (box11156_7_gram37_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_7_gram39_run0 := by decide +kernel

private theorem box11156_7_gram39_run : box11156_7_gram37_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_7_gram39_run0 :=
  box11156_7_gram39_run0_eq

def box11156_7_gram39 : Tree 12 := .close 3 0x432032644031
private theorem box11156_7_gram39_checked : box11156_7_gram39.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram39_run (by decide +kernel)

def box11156_7_gram37 : Tree 12 := .split 14 0xa09880438490a340a09890439362906260426032b4a5926454634263 3 4 (81926571299188) box11156_7_gram38 box11156_7_gram39
private theorem box11156_7_gram37_checked : box11156_7_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram37_run box11156_7_gram37_left_eq box11156_7_gram37_right_eq box11156_7_gram38_checked box11156_7_gram39_checked

private def box11156_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram36_right.bind (run row11156Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11156_7_gram40_run0 : Option (Grid 12) := box11156_7_gram40_run0Rows.map Grid.ofRows
private theorem box11156_7_gram40_run0_eq : (box11156_7_gram36_right.bind (run row11156Orientation.signs 4 0x3120326421434362)) = box11156_7_gram40_run0 := by decide +kernel

private theorem box11156_7_gram40_run : box11156_7_gram36_right.bind (run row11156Orientation.signs 4 0x3120326421434362) = box11156_7_gram40_run0 :=
  box11156_7_gram40_run0_eq

def box11156_7_gram40 : Tree 12 := .close 4 0x3120326421434362
private theorem box11156_7_gram40_checked : box11156_7_gram40.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram40_run (by decide +kernel)

def box11156_7_gram36 : Tree 12 := .split 4 0x9243324093644031 3 6 (90614418554116) box11156_7_gram37 box11156_7_gram40
private theorem box11156_7_gram36_checked : box11156_7_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box11156_7_gram36_run box11156_7_gram36_left_eq box11156_7_gram36_right_eq box11156_7_gram37_checked box11156_7_gram40_checked

def box11156_7_gram18 : Tree 12 := .split 0 0x0 3 4 (61666581357052) box11156_7_gram19 box11156_7_gram36
private theorem box11156_7_gram18_checked : box11156_7_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_7_gram18_run box11156_7_gram18_left_eq box11156_7_gram18_right_eq box11156_7_gram19_checked box11156_7_gram36_checked

def box11156_7_gram2 : Tree 12 := .split 1 0x3210 3 6 (67545793703079) box11156_7_gram3 box11156_7_gram18
private theorem box11156_7_gram2_checked : box11156_7_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram2_run box11156_7_gram2_left_eq box11156_7_gram2_right_eq box11156_7_gram3_checked box11156_7_gram18_checked

private def box11156_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram1_right.bind (run row11156Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11156_7_gram41_run0 : Option (Grid 12) := box11156_7_gram41_run0Rows.map Grid.ofRows
private theorem box11156_7_gram41_run0_eq : (box11156_7_gram1_right.bind (run row11156Orientation.signs 1 0x3041)) = box11156_7_gram41_run0 := by decide +kernel

private theorem box11156_7_gram41_run : box11156_7_gram1_right.bind (run row11156Orientation.signs 1 0x3041) = box11156_7_gram41_run0 :=
  box11156_7_gram41_run0_eq

def box11156_7_gram41 : Tree 12 := .close 1 0x3041
private theorem box11156_7_gram41_checked : box11156_7_gram41.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram41_run (by decide +kernel)

def box11156_7_gram1 : Tree 12 := .split 0 0x0 3 4 (102186561241324) box11156_7_gram2 box11156_7_gram41
private theorem box11156_7_gram1_checked : box11156_7_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram1_run box11156_7_gram1_left_eq box11156_7_gram1_right_eq box11156_7_gram2_checked box11156_7_gram41_checked

private theorem box11156_7_gram42_run : box11156_7_gram0_right.bind (run row11156Orientation.signs 0 0x0) = box11156_7_gram0_right :=
  run_from_zero row11156Orientation.signs 0 box11156_7_gram0_right

private def box11156_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram0_right 0 0 3 4 (64221144213910) false).map Grid.toRows)
private def box11156_7_gram42_left : Option (Grid 12) := box11156_7_gram42_leftRows.map Grid.ofRows
private theorem box11156_7_gram42_left_eq : splitChild? row11156Orientation.signs box11156_7_gram0_right 0 0 3 4 (64221144213910) false = box11156_7_gram42_left := by decide +kernel

private def box11156_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram0_right 0 0 3 4 (64221144213910) true).map Grid.toRows)
private def box11156_7_gram42_right : Option (Grid 12) := box11156_7_gram42_rightRows.map Grid.ofRows
private theorem box11156_7_gram42_right_eq : splitChild? row11156Orientation.signs box11156_7_gram0_right 0 0 3 4 (64221144213910) true = box11156_7_gram42_right := by decide +kernel

private def box11156_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram42_left.bind (run row11156Orientation.signs 7 0x7261321021303210213063943264))).map Grid.toRows)
private def box11156_7_gram43_run0 : Option (Grid 12) := box11156_7_gram43_run0Rows.map Grid.ofRows
private theorem box11156_7_gram43_run0_eq : (box11156_7_gram42_left.bind (run row11156Orientation.signs 7 0x7261321021303210213063943264)) = box11156_7_gram43_run0 := by decide +kernel

private theorem box11156_7_gram43_run : box11156_7_gram42_left.bind (run row11156Orientation.signs 7 0x7261321021303210213063943264) = box11156_7_gram43_run0 :=
  box11156_7_gram43_run0_eq

private def box11156_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram43_run0 0 0 3 6 (141806789947963) false).map Grid.toRows)
private def box11156_7_gram43_left : Option (Grid 12) := box11156_7_gram43_leftRows.map Grid.ofRows
private theorem box11156_7_gram43_left_eq : splitChild? row11156Orientation.signs box11156_7_gram43_run0 0 0 3 6 (141806789947963) false = box11156_7_gram43_left := by decide +kernel

private def box11156_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram43_run0 0 0 3 6 (141806789947963) true).map Grid.toRows)
private def box11156_7_gram43_right : Option (Grid 12) := box11156_7_gram43_rightRows.map Grid.ofRows
private theorem box11156_7_gram43_right_eq : splitChild? row11156Orientation.signs box11156_7_gram43_run0 0 0 3 6 (141806789947963) true = box11156_7_gram43_right := by decide +kernel

private theorem box11156_7_gram44_run : box11156_7_gram43_left.bind (run row11156Orientation.signs 0 0x0) = box11156_7_gram43_left :=
  run_from_zero row11156Orientation.signs 0 box11156_7_gram43_left

private def box11156_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram43_left 0 0 3 4 (42683872843345) false).map Grid.toRows)
private def box11156_7_gram44_left : Option (Grid 12) := box11156_7_gram44_leftRows.map Grid.ofRows
private theorem box11156_7_gram44_left_eq : splitChild? row11156Orientation.signs box11156_7_gram43_left 0 0 3 4 (42683872843345) false = box11156_7_gram44_left := by decide +kernel

private def box11156_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram43_left 0 0 3 4 (42683872843345) true).map Grid.toRows)
private def box11156_7_gram44_right : Option (Grid 12) := box11156_7_gram44_rightRows.map Grid.ofRows
private theorem box11156_7_gram44_right_eq : splitChild? row11156Orientation.signs box11156_7_gram43_left 0 0 3 4 (42683872843345) true = box11156_7_gram44_right := by decide +kernel

private def box11156_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram44_left.bind (run row11156Orientation.signs 5 0x74327263324032644031))).map Grid.toRows)
private def box11156_7_gram45_run0 : Option (Grid 12) := box11156_7_gram45_run0Rows.map Grid.ofRows
private theorem box11156_7_gram45_run0_eq : (box11156_7_gram44_left.bind (run row11156Orientation.signs 5 0x74327263324032644031)) = box11156_7_gram45_run0 := by decide +kernel

private theorem box11156_7_gram45_run : box11156_7_gram44_left.bind (run row11156Orientation.signs 5 0x74327263324032644031) = box11156_7_gram45_run0 :=
  box11156_7_gram45_run0_eq

private def box11156_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram45_run0 0 0 3 6 (127875887940670) false).map Grid.toRows)
private def box11156_7_gram45_left : Option (Grid 12) := box11156_7_gram45_leftRows.map Grid.ofRows
private theorem box11156_7_gram45_left_eq : splitChild? row11156Orientation.signs box11156_7_gram45_run0 0 0 3 6 (127875887940670) false = box11156_7_gram45_left := by decide +kernel

private def box11156_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram45_run0 0 0 3 6 (127875887940670) true).map Grid.toRows)
private def box11156_7_gram45_right : Option (Grid 12) := box11156_7_gram45_rightRows.map Grid.ofRows
private theorem box11156_7_gram45_right_eq : splitChild? row11156Orientation.signs box11156_7_gram45_run0 0 0 3 6 (127875887940670) true = box11156_7_gram45_right := by decide +kernel

private def box11156_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram45_left.bind (run row11156Orientation.signs 2 0xb4a55463))).map Grid.toRows)
private def box11156_7_gram46_run0 : Option (Grid 12) := box11156_7_gram46_run0Rows.map Grid.ofRows
private theorem box11156_7_gram46_run0_eq : (box11156_7_gram45_left.bind (run row11156Orientation.signs 2 0xb4a55463)) = box11156_7_gram46_run0 := by decide +kernel

private theorem box11156_7_gram46_run : box11156_7_gram45_left.bind (run row11156Orientation.signs 2 0xb4a55463) = box11156_7_gram46_run0 :=
  box11156_7_gram46_run0_eq

private def box11156_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram46_run0 0 0 3 4 (31915237158062) false).map Grid.toRows)
private def box11156_7_gram46_left : Option (Grid 12) := box11156_7_gram46_leftRows.map Grid.ofRows
private theorem box11156_7_gram46_left_eq : splitChild? row11156Orientation.signs box11156_7_gram46_run0 0 0 3 4 (31915237158062) false = box11156_7_gram46_left := by decide +kernel

private def box11156_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram46_run0 0 0 3 4 (31915237158062) true).map Grid.toRows)
private def box11156_7_gram46_right : Option (Grid 12) := box11156_7_gram46_rightRows.map Grid.ofRows
private theorem box11156_7_gram46_right_eq : splitChild? row11156Orientation.signs box11156_7_gram46_run0 0 0 3 4 (31915237158062) true = box11156_7_gram46_right := by decide +kernel

private def box11156_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram46_left.bind (run row11156Orientation.signs 7 0x8493b342324093646543a3414031))).map Grid.toRows)
private def box11156_7_gram47_run0 : Option (Grid 12) := box11156_7_gram47_run0Rows.map Grid.ofRows
private theorem box11156_7_gram47_run0_eq : (box11156_7_gram46_left.bind (run row11156Orientation.signs 7 0x8493b342324093646543a3414031)) = box11156_7_gram47_run0 := by decide +kernel

private theorem box11156_7_gram47_run : box11156_7_gram46_left.bind (run row11156Orientation.signs 7 0x8493b342324093646543a3414031) = box11156_7_gram47_run0 :=
  box11156_7_gram47_run0_eq

private def box11156_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram47_run0 0 0 3 6 (120910436937024) false).map Grid.toRows)
private def box11156_7_gram47_left : Option (Grid 12) := box11156_7_gram47_leftRows.map Grid.ofRows
private theorem box11156_7_gram47_left_eq : splitChild? row11156Orientation.signs box11156_7_gram47_run0 0 0 3 6 (120910436937024) false = box11156_7_gram47_left := by decide +kernel

private def box11156_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_7_gram47_run0 0 0 3 6 (120910436937024) true).map Grid.toRows)
private def box11156_7_gram47_right : Option (Grid 12) := box11156_7_gram47_rightRows.map Grid.ofRows
private theorem box11156_7_gram47_right_eq : splitChild? row11156Orientation.signs box11156_7_gram47_run0 0 0 3 6 (120910436937024) true = box11156_7_gram47_right := by decide +kernel

private def box11156_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram47_left.bind (run row11156Orientation.signs 29 0x32b6b376b2a5a254b673a243b362b63254ba32b6b476b376b685a3848643a398b8a6a684a3648493b673b342b4a5a67493647463546342638643))).map Grid.toRows)
private def box11156_7_gram48_run0 : Option (Grid 12) := box11156_7_gram48_run0Rows.map Grid.ofRows
private theorem box11156_7_gram48_run0_eq : (box11156_7_gram47_left.bind (run row11156Orientation.signs 29 0x32b6b376b2a5a254b673a243b362b63254ba32b6b476b376b685a3848643a398b8a6a684a3648493b673b342b4a5a67493647463546342638643)) = box11156_7_gram48_run0 := by decide +kernel

private theorem box11156_7_gram48_run : box11156_7_gram47_left.bind (run row11156Orientation.signs 29 0x32b6b376b2a5a254b673a243b362b63254ba32b6b476b376b685a3848643a398b8a6a684a3648493b673b342b4a5a67493647463546342638643) = box11156_7_gram48_run0 :=
  box11156_7_gram48_run0_eq

def box11156_7_gram48 : Tree 12 := .close 29 0x32b6b376b2a5a254b673a243b362b63254ba32b6b476b376b685a3848643a398b8a6a684a3648493b673b342b4a5a67493647463546342638643
private theorem box11156_7_gram48_checked : box11156_7_gram48.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box11156_7_gram48_run (by decide +kernel)

private def box11156_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram47_right.bind (run row11156Orientation.signs 25 0xb2737263b372b362321032b7b376b685b6737263b342213032b7b8a6b4a5a684a6743264b673846374635463726386436543))).map Grid.toRows)
private def box11156_7_gram49_run0 : Option (Grid 12) := box11156_7_gram49_run0Rows.map Grid.ofRows
private theorem box11156_7_gram49_run0_eq : (box11156_7_gram47_right.bind (run row11156Orientation.signs 25 0xb2737263b372b362321032b7b376b685b6737263b342213032b7b8a6b4a5a684a6743264b673846374635463726386436543)) = box11156_7_gram49_run0 := by decide +kernel

private theorem box11156_7_gram49_run : box11156_7_gram47_right.bind (run row11156Orientation.signs 25 0xb2737263b372b362321032b7b376b685b6737263b342213032b7b8a6b4a5a684a6743264b673846374635463726386436543) = box11156_7_gram49_run0 :=
  box11156_7_gram49_run0_eq

def box11156_7_gram49 : Tree 12 := .close 25 0xb2737263b372b362321032b7b376b685b6737263b342213032b7b8a6b4a5a684a6743264b673846374635463726386436543
private theorem box11156_7_gram49_checked : box11156_7_gram49.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram49_run (by decide +kernel)

def box11156_7_gram47 : Tree 12 := .split 7 0x8493b342324093646543a3414031 3 6 (120910436937024) box11156_7_gram48 box11156_7_gram49
private theorem box11156_7_gram47_checked : box11156_7_gram47.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram47_run box11156_7_gram47_left_eq box11156_7_gram47_right_eq box11156_7_gram48_checked box11156_7_gram49_checked

private def box11156_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram46_right.bind (run row11156Orientation.signs 15 0xb763b643b372b3426342b4323240423043203264b6737263b34240313240))).map Grid.toRows)
private def box11156_7_gram50_run0 : Option (Grid 12) := box11156_7_gram50_run0Rows.map Grid.ofRows
private theorem box11156_7_gram50_run0_eq : (box11156_7_gram46_right.bind (run row11156Orientation.signs 15 0xb763b643b372b3426342b4323240423043203264b6737263b34240313240)) = box11156_7_gram50_run0 := by decide +kernel

private theorem box11156_7_gram50_run : box11156_7_gram46_right.bind (run row11156Orientation.signs 15 0xb763b643b372b3426342b4323240423043203264b6737263b34240313240) = box11156_7_gram50_run0 :=
  box11156_7_gram50_run0_eq

def box11156_7_gram50 : Tree 12 := .close 15 0xb763b643b372b3426342b4323240423043203264b6737263b34240313240
private theorem box11156_7_gram50_checked : box11156_7_gram50.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram50_run (by decide +kernel)

def box11156_7_gram46 : Tree 12 := .split 2 0xb4a55463 3 4 (31915237158062) box11156_7_gram47 box11156_7_gram50
private theorem box11156_7_gram46_checked : box11156_7_gram46.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram46_run box11156_7_gram46_left_eq box11156_7_gram46_right_eq box11156_7_gram47_checked box11156_7_gram50_checked

private def box11156_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram45_right.bind (run row11156Orientation.signs 19 0xb183b873b372b172b142b1322130321032b7b2737263b342213032102130b4a5326454638163))).map Grid.toRows)
private def box11156_7_gram51_run0 : Option (Grid 12) := box11156_7_gram51_run0Rows.map Grid.ofRows
private theorem box11156_7_gram51_run0_eq : (box11156_7_gram45_right.bind (run row11156Orientation.signs 19 0xb183b873b372b172b142b1322130321032b7b2737263b342213032102130b4a5326454638163)) = box11156_7_gram51_run0 := by decide +kernel

private theorem box11156_7_gram51_run : box11156_7_gram45_right.bind (run row11156Orientation.signs 19 0xb183b873b372b172b142b1322130321032b7b2737263b342213032102130b4a5326454638163) = box11156_7_gram51_run0 :=
  box11156_7_gram51_run0_eq

def box11156_7_gram51 : Tree 12 := .close 19 0xb183b873b372b172b142b1322130321032b7b2737263b342213032102130b4a5326454638163
private theorem box11156_7_gram51_checked : box11156_7_gram51.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram51_run (by decide +kernel)

def box11156_7_gram45 : Tree 12 := .split 5 0x74327263324032644031 3 6 (127875887940670) box11156_7_gram46 box11156_7_gram51
private theorem box11156_7_gram45_checked : box11156_7_gram45.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram45_run box11156_7_gram45_left_eq box11156_7_gram45_right_eq box11156_7_gram46_checked box11156_7_gram51_checked

private def box11156_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram44_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_7_gram52_run0 : Option (Grid 12) := box11156_7_gram52_run0Rows.map Grid.ofRows
private theorem box11156_7_gram52_run0_eq : (box11156_7_gram44_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_7_gram52_run0 := by decide +kernel

private theorem box11156_7_gram52_run : box11156_7_gram44_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_7_gram52_run0 :=
  box11156_7_gram52_run0_eq

def box11156_7_gram52 : Tree 12 := .close 3 0x432032644031
private theorem box11156_7_gram52_checked : box11156_7_gram52.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram52_run (by decide +kernel)

def box11156_7_gram44 : Tree 12 := .split 0 0x0 3 4 (42683872843345) box11156_7_gram45 box11156_7_gram52
private theorem box11156_7_gram44_checked : box11156_7_gram44.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram44_run box11156_7_gram44_left_eq box11156_7_gram44_right_eq box11156_7_gram45_checked box11156_7_gram52_checked

private def box11156_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram43_right.bind (run row11156Orientation.signs 18 0xb2737263b372b34263424321423021303210326472633241403143212130b4a532645463))).map Grid.toRows)
private def box11156_7_gram53_run0 : Option (Grid 12) := box11156_7_gram53_run0Rows.map Grid.ofRows
private theorem box11156_7_gram53_run0_eq : (box11156_7_gram43_right.bind (run row11156Orientation.signs 18 0xb2737263b372b34263424321423021303210326472633241403143212130b4a532645463)) = box11156_7_gram53_run0 := by decide +kernel

private theorem box11156_7_gram53_run : box11156_7_gram43_right.bind (run row11156Orientation.signs 18 0xb2737263b372b34263424321423021303210326472633241403143212130b4a532645463) = box11156_7_gram53_run0 :=
  box11156_7_gram53_run0_eq

def box11156_7_gram53 : Tree 12 := .close 18 0xb2737263b372b34263424321423021303210326472633241403143212130b4a532645463
private theorem box11156_7_gram53_checked : box11156_7_gram53.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram53_run (by decide +kernel)

def box11156_7_gram43 : Tree 12 := .split 7 0x7261321021303210213063943264 3 6 (141806789947963) box11156_7_gram44 box11156_7_gram53
private theorem box11156_7_gram43_checked : box11156_7_gram43.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box11156_7_gram43_run box11156_7_gram43_left_eq box11156_7_gram43_right_eq box11156_7_gram44_checked box11156_7_gram53_checked

private def box11156_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_7_gram42_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_7_gram54_run0 : Option (Grid 12) := box11156_7_gram54_run0Rows.map Grid.ofRows
private theorem box11156_7_gram54_run0_eq : (box11156_7_gram42_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_7_gram54_run0 := by decide +kernel

private theorem box11156_7_gram54_run : box11156_7_gram42_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_7_gram54_run0 :=
  box11156_7_gram54_run0_eq

def box11156_7_gram54 : Tree 12 := .close 3 0x432032644031
private theorem box11156_7_gram54_checked : box11156_7_gram54.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box11156_7_gram54_run (by decide +kernel)

def box11156_7_gram42 : Tree 12 := .split 0 0x0 3 4 (64221144213910) box11156_7_gram43 box11156_7_gram54
private theorem box11156_7_gram42_checked : box11156_7_gram42.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_7_gram42_run box11156_7_gram42_left_eq box11156_7_gram42_right_eq box11156_7_gram43_checked box11156_7_gram54_checked

def box11156_7_gram0 : Tree 12 := .split 1 0xa042 3 6 (113944985933378) box11156_7_gram1 box11156_7_gram42
private theorem box11156_7_gram0_checked : box11156_7_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_7_start = true :=
  Tree.checkToFrom_split_eq box11156_7_gram0_run box11156_7_gram0_left_eq box11156_7_gram0_right_eq box11156_7_gram1_checked box11156_7_gram42_checked

def box11156_7 : CoherenceTree 12 := .box box11156_7_gram0

theorem box11156_7_checked : box11156_7.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11156_7_gram0)
    box11156_7_start_eq box11156_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
