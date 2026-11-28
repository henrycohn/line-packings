module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11156_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11156_1_start : Option (Grid 12) := box11156_1_startRows.map Grid.ofRows
private theorem box11156_1_start_eq : (some (angleStart row11156Pattern row11156Cuts (204157319045446, 204526754952379))) = box11156_1_start := by decide +kernel

private def box11156_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_start.bind (run row11156Orientation.signs 4 0x321087a9a1972140))).map Grid.toRows)
private def box11156_1_gram0_run0 : Option (Grid 12) := box11156_1_gram0_run0Rows.map Grid.ofRows
private theorem box11156_1_gram0_run0_eq : (box11156_1_start.bind (run row11156Orientation.signs 4 0x321087a9a1972140)) = box11156_1_gram0_run0 := by decide +kernel

private theorem box11156_1_gram0_run : box11156_1_start.bind (run row11156Orientation.signs 4 0x321087a9a1972140) = box11156_1_gram0_run0 :=
  box11156_1_gram0_run0_eq

private def box11156_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram0_run0 0 0 3 6 (109603744591009) false).map Grid.toRows)
private def box11156_1_gram0_left : Option (Grid 12) := box11156_1_gram0_leftRows.map Grid.ofRows
private theorem box11156_1_gram0_left_eq : splitChild? row11156Orientation.signs box11156_1_gram0_run0 0 0 3 6 (109603744591009) false = box11156_1_gram0_left := by decide +kernel

private def box11156_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram0_run0 0 0 3 6 (109603744591009) true).map Grid.toRows)
private def box11156_1_gram0_right : Option (Grid 12) := box11156_1_gram0_rightRows.map Grid.ofRows
private theorem box11156_1_gram0_right_eq : splitChild? row11156Orientation.signs box11156_1_gram0_run0 0 0 3 6 (109603744591009) true = box11156_1_gram0_right := by decide +kernel

private theorem box11156_1_gram1_run : box11156_1_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_1_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_1_gram0_left

private def box11156_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram0_left 0 0 3 4 (99146760894470) false).map Grid.toRows)
private def box11156_1_gram1_left : Option (Grid 12) := box11156_1_gram1_leftRows.map Grid.ofRows
private theorem box11156_1_gram1_left_eq : splitChild? row11156Orientation.signs box11156_1_gram0_left 0 0 3 4 (99146760894470) false = box11156_1_gram1_left := by decide +kernel

private def box11156_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram0_left 0 0 3 4 (99146760894470) true).map Grid.toRows)
private def box11156_1_gram1_right : Option (Grid 12) := box11156_1_gram1_rightRows.map Grid.ofRows
private theorem box11156_1_gram1_right_eq : splitChild? row11156Orientation.signs box11156_1_gram0_left 0 0 3 4 (99146760894470) true = box11156_1_gram1_right := by decide +kernel

private theorem box11156_1_gram2_run : box11156_1_gram1_left.bind (run row11156Orientation.signs 0 0x0) = box11156_1_gram1_left :=
  run_from_zero row11156Orientation.signs 0 box11156_1_gram1_left

private def box11156_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram1_left 0 0 3 6 (62142239410324) false).map Grid.toRows)
private def box11156_1_gram2_left : Option (Grid 12) := box11156_1_gram2_leftRows.map Grid.ofRows
private theorem box11156_1_gram2_left_eq : splitChild? row11156Orientation.signs box11156_1_gram1_left 0 0 3 6 (62142239410324) false = box11156_1_gram2_left := by decide +kernel

private def box11156_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram1_left 0 0 3 6 (62142239410324) true).map Grid.toRows)
private def box11156_1_gram2_right : Option (Grid 12) := box11156_1_gram2_rightRows.map Grid.ofRows
private theorem box11156_1_gram2_right_eq : splitChild? row11156Orientation.signs box11156_1_gram1_left 0 0 3 6 (62142239410324) true = box11156_1_gram2_right := by decide +kernel

private def box11156_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram2_left.bind (run row11156Orientation.signs 2 0x70636031))).map Grid.toRows)
private def box11156_1_gram3_run0 : Option (Grid 12) := box11156_1_gram3_run0Rows.map Grid.ofRows
private theorem box11156_1_gram3_run0_eq : (box11156_1_gram2_left.bind (run row11156Orientation.signs 2 0x70636031)) = box11156_1_gram3_run0 := by decide +kernel

private theorem box11156_1_gram3_run : box11156_1_gram2_left.bind (run row11156Orientation.signs 2 0x70636031) = box11156_1_gram3_run0 :=
  box11156_1_gram3_run0_eq

private def box11156_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram3_run0 0 0 3 4 (56913747562055) false).map Grid.toRows)
private def box11156_1_gram3_left : Option (Grid 12) := box11156_1_gram3_leftRows.map Grid.ofRows
private theorem box11156_1_gram3_left_eq : splitChild? row11156Orientation.signs box11156_1_gram3_run0 0 0 3 4 (56913747562055) false = box11156_1_gram3_left := by decide +kernel

private def box11156_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram3_run0 0 0 3 4 (56913747562055) true).map Grid.toRows)
private def box11156_1_gram3_right : Option (Grid 12) := box11156_1_gram3_rightRows.map Grid.ofRows
private theorem box11156_1_gram3_right_eq : splitChild? row11156Orientation.signs box11156_1_gram3_run0 0 0 3 4 (56913747562055) true = box11156_1_gram3_right := by decide +kernel

private def box11156_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram3_left.bind (run row11156Orientation.signs 3 0x213032404031))).map Grid.toRows)
private def box11156_1_gram4_run0 : Option (Grid 12) := box11156_1_gram4_run0Rows.map Grid.ofRows
private theorem box11156_1_gram4_run0_eq : (box11156_1_gram3_left.bind (run row11156Orientation.signs 3 0x213032404031)) = box11156_1_gram4_run0 := by decide +kernel

private theorem box11156_1_gram4_run : box11156_1_gram3_left.bind (run row11156Orientation.signs 3 0x213032404031) = box11156_1_gram4_run0 :=
  box11156_1_gram4_run0_eq

private def box11156_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram4_run0 0 0 3 6 (38411486819982) false).map Grid.toRows)
private def box11156_1_gram4_left : Option (Grid 12) := box11156_1_gram4_leftRows.map Grid.ofRows
private theorem box11156_1_gram4_left_eq : splitChild? row11156Orientation.signs box11156_1_gram4_run0 0 0 3 6 (38411486819982) false = box11156_1_gram4_left := by decide +kernel

private def box11156_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram4_run0 0 0 3 6 (38411486819982) true).map Grid.toRows)
private def box11156_1_gram4_right : Option (Grid 12) := box11156_1_gram4_rightRows.map Grid.ofRows
private theorem box11156_1_gram4_right_eq : splitChild? row11156Orientation.signs box11156_1_gram4_run0 0 0 3 6 (38411486819982) true = box11156_1_gram4_right := by decide +kernel

private def box11156_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram4_left.bind (run row11156Orientation.signs 29 0xb873b853b3425342321054ba87a95398a7b5b4a5958375834263216375b25342b4322130321054ba726342632163b43221303210936442632163))).map Grid.toRows)
private def box11156_1_gram5_run0 : Option (Grid 12) := box11156_1_gram5_run0Rows.map Grid.ofRows
private theorem box11156_1_gram5_run0_eq : (box11156_1_gram4_left.bind (run row11156Orientation.signs 29 0xb873b853b3425342321054ba87a95398a7b5b4a5958375834263216375b25342b4322130321054ba726342632163b43221303210936442632163)) = box11156_1_gram5_run0 := by decide +kernel

private theorem box11156_1_gram5_run : box11156_1_gram4_left.bind (run row11156Orientation.signs 29 0xb873b853b3425342321054ba87a95398a7b5b4a5958375834263216375b25342b4322130321054ba726342632163b43221303210936442632163) = box11156_1_gram5_run0 :=
  box11156_1_gram5_run0_eq

def box11156_1_gram5 : Tree 12 := .close 29 0xb873b853b3425342321054ba87a95398a7b5b4a5958375834263216375b25342b4322130321054ba726342632163b43221303210936442632163
private theorem box11156_1_gram5_checked : box11156_1_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box11156_1_gram5_run (by decide +kernel)

private def box11156_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram4_right.bind (run row11156Orientation.signs 32 0x40b5b4a550b4b073b3425042403154ba439884b5b4a5b8734263b342b432321054bab4a542632163b4322130321054bab4a542632163b4322130321054ba42632163b4322130321093642163))).map Grid.toRows)
private def box11156_1_gram6_run0 : Option (Grid 12) := box11156_1_gram6_run0Rows.map Grid.ofRows
private theorem box11156_1_gram6_run0_eq : (box11156_1_gram4_right.bind (run row11156Orientation.signs 32 0x40b5b4a550b4b073b3425042403154ba439884b5b4a5b8734263b342b432321054bab4a542632163b4322130321054bab4a542632163b4322130321054ba42632163b4322130321093642163)) = box11156_1_gram6_run0 := by decide +kernel

private def box11156_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram6_run0.bind (run row11156Orientation.signs 6 0x40b5b4a550b4b073b3425042))).map Grid.toRows)
private def box11156_1_gram6_run32 : Option (Grid 12) := box11156_1_gram6_run32Rows.map Grid.ofRows
private theorem box11156_1_gram6_run32_eq : (box11156_1_gram6_run0.bind (run row11156Orientation.signs 6 0x40b5b4a550b4b073b3425042)) = box11156_1_gram6_run32 := by decide +kernel

private theorem box11156_1_gram6_run : box11156_1_gram4_right.bind (run row11156Orientation.signs 38 0x40b5b4a550b4b073b3425042403154ba439884b5b4a5b8734263b342b432321054bab4a542632163b4322130321054bab4a542632163b4322130321054ba42632163b4322130321093642163) = box11156_1_gram6_run32 :=
  run_from_eq row11156Orientation.signs 32 6 0x40b5b4a550b4b073b3425042403154ba439884b5b4a5b8734263b342b432321054bab4a542632163b4322130321054bab4a542632163b4322130321054ba42632163b4322130321093642163 box11156_1_gram6_run0_eq (box11156_1_gram6_run32_eq)

def box11156_1_gram6 : Tree 12 := .close 38 0x40b5b4a550b4b073b3425042403154ba439884b5b4a5b8734263b342b432321054bab4a542632163b4322130321054bab4a542632163b4322130321054ba42632163b4322130321093642163
private theorem box11156_1_gram6_checked : box11156_1_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box11156_1_gram6_run (by decide +kernel)

def box11156_1_gram4 : Tree 12 := .split 3 0x213032404031 3 6 (38411486819982) box11156_1_gram5 box11156_1_gram6
private theorem box11156_1_gram4_checked : box11156_1_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_1_gram4_run box11156_1_gram4_left_eq box11156_1_gram4_right_eq box11156_1_gram5_checked box11156_1_gram6_checked

private def box11156_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram3_right.bind (run row11156Orientation.signs 31 0xa983a943a34193a8a3984398a3b2a1b2b342b142b132b4508450b14054baa3b5b4a5a254b073b3425342504254bab4a5213054bab43232409364a3414031))).map Grid.toRows)
private def box11156_1_gram7_run0 : Option (Grid 12) := box11156_1_gram7_run0Rows.map Grid.ofRows
private theorem box11156_1_gram7_run0_eq : (box11156_1_gram3_right.bind (run row11156Orientation.signs 31 0xa983a943a34193a8a3984398a3b2a1b2b342b142b132b4508450b14054baa3b5b4a5a254b073b3425342504254bab4a5213054bab43232409364a3414031)) = box11156_1_gram7_run0 := by decide +kernel

private theorem box11156_1_gram7_run : box11156_1_gram3_right.bind (run row11156Orientation.signs 31 0xa983a943a34193a8a3984398a3b2a1b2b342b142b132b4508450b14054baa3b5b4a5a254b073b3425342504254bab4a5213054bab43232409364a3414031) = box11156_1_gram7_run0 :=
  box11156_1_gram7_run0_eq

def box11156_1_gram7 : Tree 12 := .close 31 0xa983a943a34193a8a3984398a3b2a1b2b342b142b132b4508450b14054baa3b5b4a5a254b073b3425342504254bab4a5213054bab43232409364a3414031
private theorem box11156_1_gram7_checked : box11156_1_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box11156_1_gram7_run (by decide +kernel)

def box11156_1_gram3 : Tree 12 := .split 2 0x70636031 3 4 (56913747562055) box11156_1_gram4 box11156_1_gram7
private theorem box11156_1_gram3_checked : box11156_1_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_1_gram3_run box11156_1_gram3_left_eq box11156_1_gram3_right_eq box11156_1_gram4_checked box11156_1_gram7_checked

private theorem box11156_1_gram8_run : box11156_1_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_1_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_1_gram2_right

private def box11156_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram2_right 0 0 3 4 (56913747562055) false).map Grid.toRows)
private def box11156_1_gram8_left : Option (Grid 12) := box11156_1_gram8_leftRows.map Grid.ofRows
private theorem box11156_1_gram8_left_eq : splitChild? row11156Orientation.signs box11156_1_gram2_right 0 0 3 4 (56913747562055) false = box11156_1_gram8_left := by decide +kernel

private def box11156_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram2_right 0 0 3 4 (56913747562055) true).map Grid.toRows)
private def box11156_1_gram8_right : Option (Grid 12) := box11156_1_gram8_rightRows.map Grid.ofRows
private theorem box11156_1_gram8_right_eq : splitChild? row11156Orientation.signs box11156_1_gram2_right 0 0 3 4 (56913747562055) true = box11156_1_gram8_right := by decide +kernel

private theorem box11156_1_gram9_run : box11156_1_gram8_left.bind (run row11156Orientation.signs 0 0x0) = box11156_1_gram8_left :=
  run_from_zero row11156Orientation.signs 0 box11156_1_gram8_left

private def box11156_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram8_left 0 0 3 6 (85872992000666) false).map Grid.toRows)
private def box11156_1_gram9_left : Option (Grid 12) := box11156_1_gram9_leftRows.map Grid.ofRows
private theorem box11156_1_gram9_left_eq : splitChild? row11156Orientation.signs box11156_1_gram8_left 0 0 3 6 (85872992000666) false = box11156_1_gram9_left := by decide +kernel

private def box11156_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram8_left 0 0 3 6 (85872992000666) true).map Grid.toRows)
private def box11156_1_gram9_right : Option (Grid 12) := box11156_1_gram9_rightRows.map Grid.ofRows
private theorem box11156_1_gram9_right_eq : splitChild? row11156Orientation.signs box11156_1_gram8_left 0 0 3 6 (85872992000666) true = box11156_1_gram9_right := by decide +kernel

private def box11156_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram9_left.bind (run row11156Orientation.signs 2 0x91439364))).map Grid.toRows)
private def box11156_1_gram10_run0 : Option (Grid 12) := box11156_1_gram10_run0Rows.map Grid.ofRows
private theorem box11156_1_gram10_run0_eq : (box11156_1_gram9_left.bind (run row11156Orientation.signs 2 0x91439364)) = box11156_1_gram10_run0 := by decide +kernel

private theorem box11156_1_gram10_run : box11156_1_gram9_left.bind (run row11156Orientation.signs 2 0x91439364) = box11156_1_gram10_run0 :=
  box11156_1_gram10_run0_eq

private def box11156_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram10_run0 0 0 3 4 (35797240895847) false).map Grid.toRows)
private def box11156_1_gram10_left : Option (Grid 12) := box11156_1_gram10_leftRows.map Grid.ofRows
private theorem box11156_1_gram10_left_eq : splitChild? row11156Orientation.signs box11156_1_gram10_run0 0 0 3 4 (35797240895847) false = box11156_1_gram10_left := by decide +kernel

private def box11156_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram10_run0 0 0 3 4 (35797240895847) true).map Grid.toRows)
private def box11156_1_gram10_right : Option (Grid 12) := box11156_1_gram10_rightRows.map Grid.ofRows
private theorem box11156_1_gram10_right_eq : splitChild? row11156Orientation.signs box11156_1_gram10_run0 0 0 3 4 (35797240895847) true = box11156_1_gram10_right := by decide +kernel

private def box11156_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram10_left.bind (run row11156Orientation.signs 25 0x32b6b376b673b342b6323240b4a5b2a5b3a4a25440a3a243a04354baa398b432a3803240a09893649043a042a34190414031))).map Grid.toRows)
private def box11156_1_gram11_run0 : Option (Grid 12) := box11156_1_gram11_run0Rows.map Grid.ofRows
private theorem box11156_1_gram11_run0_eq : (box11156_1_gram10_left.bind (run row11156Orientation.signs 25 0x32b6b376b673b342b6323240b4a5b2a5b3a4a25440a3a243a04354baa398b432a3803240a09893649043a042a34190414031)) = box11156_1_gram11_run0 := by decide +kernel

private theorem box11156_1_gram11_run : box11156_1_gram10_left.bind (run row11156Orientation.signs 25 0x32b6b376b673b342b6323240b4a5b2a5b3a4a25440a3a243a04354baa398b432a3803240a09893649043a042a34190414031) = box11156_1_gram11_run0 :=
  box11156_1_gram11_run0_eq

def box11156_1_gram11 : Tree 12 := .close 25 0x32b6b376b673b342b6323240b4a5b2a5b3a4a25440a3a243a04354baa398b432a3803240a09893649043a042a34190414031
private theorem box11156_1_gram11_checked : box11156_1_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box11156_1_gram11_run (by decide +kernel)

private def box11156_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram10_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_1_gram12_run0 : Option (Grid 12) := box11156_1_gram12_run0Rows.map Grid.ofRows
private theorem box11156_1_gram12_run0_eq : (box11156_1_gram10_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031)) = box11156_1_gram12_run0 := by decide +kernel

private theorem box11156_1_gram12_run : box11156_1_gram10_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031) = box11156_1_gram12_run0 :=
  box11156_1_gram12_run0_eq

def box11156_1_gram12 : Tree 12 := .close 7 0x32b77263b3423240b4a554634031
private theorem box11156_1_gram12_checked : box11156_1_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box11156_1_gram12_run (by decide +kernel)

def box11156_1_gram10 : Tree 12 := .split 2 0x91439364 3 4 (35797240895847) box11156_1_gram11 box11156_1_gram12
private theorem box11156_1_gram10_checked : box11156_1_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box11156_1_gram10_run box11156_1_gram10_left_eq box11156_1_gram10_right_eq box11156_1_gram11_checked box11156_1_gram12_checked

private theorem box11156_1_gram13_run : box11156_1_gram9_right.bind (run row11156Orientation.signs 0 0x0) = box11156_1_gram9_right :=
  run_from_zero row11156Orientation.signs 0 box11156_1_gram9_right

private def box11156_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram9_right 0 0 3 4 (35797240895847) false).map Grid.toRows)
private def box11156_1_gram13_left : Option (Grid 12) := box11156_1_gram13_leftRows.map Grid.ofRows
private theorem box11156_1_gram13_left_eq : splitChild? row11156Orientation.signs box11156_1_gram9_right 0 0 3 4 (35797240895847) false = box11156_1_gram13_left := by decide +kernel

private def box11156_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram9_right 0 0 3 4 (35797240895847) true).map Grid.toRows)
private def box11156_1_gram13_right : Option (Grid 12) := box11156_1_gram13_rightRows.map Grid.ofRows
private theorem box11156_1_gram13_right_eq : splitChild? row11156Orientation.signs box11156_1_gram9_right 0 0 3 4 (35797240895847) true = box11156_1_gram13_right := by decide +kernel

private def box11156_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram13_left.bind (run row11156Orientation.signs 20 0x321032b621b6b183b873b673b3727261213032b6b673b342b4a554bab4a554bab432324081434031))).map Grid.toRows)
private def box11156_1_gram14_run0 : Option (Grid 12) := box11156_1_gram14_run0Rows.map Grid.ofRows
private theorem box11156_1_gram14_run0_eq : (box11156_1_gram13_left.bind (run row11156Orientation.signs 20 0x321032b621b6b183b873b673b3727261213032b6b673b342b4a554bab4a554bab432324081434031)) = box11156_1_gram14_run0 := by decide +kernel

private theorem box11156_1_gram14_run : box11156_1_gram13_left.bind (run row11156Orientation.signs 20 0x321032b621b6b183b873b673b3727261213032b6b673b342b4a554bab4a554bab432324081434031) = box11156_1_gram14_run0 :=
  box11156_1_gram14_run0_eq

def box11156_1_gram14 : Tree 12 := .close 20 0x321032b621b6b183b873b673b3727261213032b6b673b342b4a554bab4a554bab432324081434031
private theorem box11156_1_gram14_checked : box11156_1_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box11156_1_gram14_run (by decide +kernel)

private def box11156_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram13_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031))).map Grid.toRows)
private def box11156_1_gram15_run0 : Option (Grid 12) := box11156_1_gram15_run0Rows.map Grid.ofRows
private theorem box11156_1_gram15_run0_eq : (box11156_1_gram13_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031)) = box11156_1_gram15_run0 := by decide +kernel

private theorem box11156_1_gram15_run : box11156_1_gram13_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031) = box11156_1_gram15_run0 :=
  box11156_1_gram15_run0_eq

def box11156_1_gram15 : Tree 12 := .close 7 0xb2737263b3423240b4a554634031
private theorem box11156_1_gram15_checked : box11156_1_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box11156_1_gram15_run (by decide +kernel)

def box11156_1_gram13 : Tree 12 := .split 0 0x0 3 4 (35797240895847) box11156_1_gram14 box11156_1_gram15
private theorem box11156_1_gram13_checked : box11156_1_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box11156_1_gram13_run box11156_1_gram13_left_eq box11156_1_gram13_right_eq box11156_1_gram14_checked box11156_1_gram15_checked

def box11156_1_gram9 : Tree 12 := .split 0 0x0 3 6 (85872992000666) box11156_1_gram10 box11156_1_gram13
private theorem box11156_1_gram9_checked : box11156_1_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box11156_1_gram9_run box11156_1_gram9_left_eq box11156_1_gram9_right_eq box11156_1_gram10_checked box11156_1_gram13_checked

private def box11156_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram8_right.bind (run row11156Orientation.signs 21 0xb172b142b132213032b7b376b4a5b673b273b342b14254bab4a554ba7263b632b4323240b4a554634031))).map Grid.toRows)
private def box11156_1_gram16_run0 : Option (Grid 12) := box11156_1_gram16_run0Rows.map Grid.ofRows
private theorem box11156_1_gram16_run0_eq : (box11156_1_gram8_right.bind (run row11156Orientation.signs 21 0xb172b142b132213032b7b376b4a5b673b273b342b14254bab4a554ba7263b632b4323240b4a554634031)) = box11156_1_gram16_run0 := by decide +kernel

private theorem box11156_1_gram16_run : box11156_1_gram8_right.bind (run row11156Orientation.signs 21 0xb172b142b132213032b7b376b4a5b673b273b342b14254bab4a554ba7263b632b4323240b4a554634031) = box11156_1_gram16_run0 :=
  box11156_1_gram16_run0_eq

def box11156_1_gram16 : Tree 12 := .close 21 0xb172b142b132213032b7b376b4a5b673b273b342b14254bab4a554ba7263b632b4323240b4a554634031
private theorem box11156_1_gram16_checked : box11156_1_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box11156_1_gram16_run (by decide +kernel)

def box11156_1_gram8 : Tree 12 := .split 0 0x0 3 4 (56913747562055) box11156_1_gram9 box11156_1_gram16
private theorem box11156_1_gram8_checked : box11156_1_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_1_gram8_run box11156_1_gram8_left_eq box11156_1_gram8_right_eq box11156_1_gram9_checked box11156_1_gram16_checked

def box11156_1_gram2 : Tree 12 := .split 0 0x0 3 6 (62142239410324) box11156_1_gram3 box11156_1_gram8
private theorem box11156_1_gram2_checked : box11156_1_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_1_gram2_run box11156_1_gram2_left_eq box11156_1_gram2_right_eq box11156_1_gram3_checked box11156_1_gram8_checked

private def box11156_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram1_right.bind (run row11156Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11156_1_gram17_run0 : Option (Grid 12) := box11156_1_gram17_run0Rows.map Grid.ofRows
private theorem box11156_1_gram17_run0_eq : (box11156_1_gram1_right.bind (run row11156Orientation.signs 1 0x3041)) = box11156_1_gram17_run0 := by decide +kernel

private theorem box11156_1_gram17_run : box11156_1_gram1_right.bind (run row11156Orientation.signs 1 0x3041) = box11156_1_gram17_run0 :=
  box11156_1_gram17_run0_eq

def box11156_1_gram17 : Tree 12 := .close 1 0x3041
private theorem box11156_1_gram17_checked : box11156_1_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box11156_1_gram17_run (by decide +kernel)

def box11156_1_gram1 : Tree 12 := .split 0 0x0 3 4 (99146760894470) box11156_1_gram2 box11156_1_gram17
private theorem box11156_1_gram1_checked : box11156_1_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_1_gram1_run box11156_1_gram1_left_eq box11156_1_gram1_right_eq box11156_1_gram2_checked box11156_1_gram17_checked

private theorem box11156_1_gram18_run : box11156_1_gram0_right.bind (run row11156Orientation.signs 0 0x0) = box11156_1_gram0_right :=
  run_from_zero row11156Orientation.signs 0 box11156_1_gram0_right

private def box11156_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram0_right 0 0 3 4 (73321252201997) false).map Grid.toRows)
private def box11156_1_gram18_left : Option (Grid 12) := box11156_1_gram18_leftRows.map Grid.ofRows
private theorem box11156_1_gram18_left_eq : splitChild? row11156Orientation.signs box11156_1_gram0_right 0 0 3 4 (73321252201997) false = box11156_1_gram18_left := by decide +kernel

private def box11156_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram0_right 0 0 3 4 (73321252201997) true).map Grid.toRows)
private def box11156_1_gram18_right : Option (Grid 12) := box11156_1_gram18_rightRows.map Grid.ofRows
private theorem box11156_1_gram18_right_eq : splitChild? row11156Orientation.signs box11156_1_gram0_right 0 0 3 4 (73321252201997) true = box11156_1_gram18_right := by decide +kernel

private def box11156_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram18_left.bind (run row11156Orientation.signs 3 0x324063944031))).map Grid.toRows)
private def box11156_1_gram19_run0 : Option (Grid 12) := box11156_1_gram19_run0Rows.map Grid.ofRows
private theorem box11156_1_gram19_run0_eq : (box11156_1_gram18_left.bind (run row11156Orientation.signs 3 0x324063944031)) = box11156_1_gram19_run0 := by decide +kernel

private theorem box11156_1_gram19_run : box11156_1_gram18_left.bind (run row11156Orientation.signs 3 0x324063944031) = box11156_1_gram19_run0 :=
  box11156_1_gram19_run0_eq

private def box11156_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram19_run0 0 0 3 6 (146000885043815) false).map Grid.toRows)
private def box11156_1_gram19_left : Option (Grid 12) := box11156_1_gram19_leftRows.map Grid.ofRows
private theorem box11156_1_gram19_left_eq : splitChild? row11156Orientation.signs box11156_1_gram19_run0 0 0 3 6 (146000885043815) false = box11156_1_gram19_left := by decide +kernel

private def box11156_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram19_run0 0 0 3 6 (146000885043815) true).map Grid.toRows)
private def box11156_1_gram19_right : Option (Grid 12) := box11156_1_gram19_rightRows.map Grid.ofRows
private theorem box11156_1_gram19_right_eq : splitChild? row11156Orientation.signs box11156_1_gram19_run0 0 0 3 6 (146000885043815) true = box11156_1_gram19_right := by decide +kernel

private theorem box11156_1_gram20_run : box11156_1_gram19_left.bind (run row11156Orientation.signs 0 0x0) = box11156_1_gram19_left :=
  run_from_zero row11156Orientation.signs 0 box11156_1_gram19_left

private def box11156_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram19_left 0 0 3 4 (44000993215818) false).map Grid.toRows)
private def box11156_1_gram20_left : Option (Grid 12) := box11156_1_gram20_leftRows.map Grid.ofRows
private theorem box11156_1_gram20_left_eq : splitChild? row11156Orientation.signs box11156_1_gram19_left 0 0 3 4 (44000993215818) false = box11156_1_gram20_left := by decide +kernel

private def box11156_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram19_left 0 0 3 4 (44000993215818) true).map Grid.toRows)
private def box11156_1_gram20_right : Option (Grid 12) := box11156_1_gram20_rightRows.map Grid.ofRows
private theorem box11156_1_gram20_right_eq : splitChild? row11156Orientation.signs box11156_1_gram19_left 0 0 3 4 (44000993215818) true = box11156_1_gram20_right := by decide +kernel

private def box11156_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram20_left.bind (run row11156Orientation.signs 12 0xb4a554bab4a554bab4a554bab4a554bab432324032644031))).map Grid.toRows)
private def box11156_1_gram21_run0 : Option (Grid 12) := box11156_1_gram21_run0Rows.map Grid.ofRows
private theorem box11156_1_gram21_run0_eq : (box11156_1_gram20_left.bind (run row11156Orientation.signs 12 0xb4a554bab4a554bab4a554bab4a554bab432324032644031)) = box11156_1_gram21_run0 := by decide +kernel

private theorem box11156_1_gram21_run : box11156_1_gram20_left.bind (run row11156Orientation.signs 12 0xb4a554bab4a554bab4a554bab4a554bab432324032644031) = box11156_1_gram21_run0 :=
  box11156_1_gram21_run0_eq

private def box11156_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram21_run0 0 0 3 6 (127802314817412) false).map Grid.toRows)
private def box11156_1_gram21_left : Option (Grid 12) := box11156_1_gram21_leftRows.map Grid.ofRows
private theorem box11156_1_gram21_left_eq : splitChild? row11156Orientation.signs box11156_1_gram21_run0 0 0 3 6 (127802314817412) false = box11156_1_gram21_left := by decide +kernel

private def box11156_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_1_gram21_run0 0 0 3 6 (127802314817412) true).map Grid.toRows)
private def box11156_1_gram21_right : Option (Grid 12) := box11156_1_gram21_rightRows.map Grid.ofRows
private theorem box11156_1_gram21_right_eq : splitChild? row11156Orientation.signs box11156_1_gram21_run0 0 0 3 6 (127802314817412) true = box11156_1_gram21_right := by decide +kernel

private def box11156_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram21_left.bind (run row11156Orientation.signs 16 0x312032b621b6b183b873b673b372b362b673b362b673b362b67372638163b342))).map Grid.toRows)
private def box11156_1_gram22_run0 : Option (Grid 12) := box11156_1_gram22_run0Rows.map Grid.ofRows
private theorem box11156_1_gram22_run0_eq : (box11156_1_gram21_left.bind (run row11156Orientation.signs 16 0x312032b621b6b183b873b673b372b362b673b362b673b362b67372638163b342)) = box11156_1_gram22_run0 := by decide +kernel

private theorem box11156_1_gram22_run : box11156_1_gram21_left.bind (run row11156Orientation.signs 16 0x312032b621b6b183b873b673b372b362b673b362b673b362b67372638163b342) = box11156_1_gram22_run0 :=
  box11156_1_gram22_run0_eq

def box11156_1_gram22 : Tree 12 := .close 16 0x312032b621b6b183b873b673b372b362b673b362b673b362b67372638163b342
private theorem box11156_1_gram22_checked : box11156_1_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box11156_1_gram22_run (by decide +kernel)

private def box11156_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram21_right.bind (run row11156Orientation.signs 12 0x21b6b183b873b673b372b362726121303264b6738163b342))).map Grid.toRows)
private def box11156_1_gram23_run0 : Option (Grid 12) := box11156_1_gram23_run0Rows.map Grid.ofRows
private theorem box11156_1_gram23_run0_eq : (box11156_1_gram21_right.bind (run row11156Orientation.signs 12 0x21b6b183b873b673b372b362726121303264b6738163b342)) = box11156_1_gram23_run0 := by decide +kernel

private theorem box11156_1_gram23_run : box11156_1_gram21_right.bind (run row11156Orientation.signs 12 0x21b6b183b873b673b372b362726121303264b6738163b342) = box11156_1_gram23_run0 :=
  box11156_1_gram23_run0_eq

def box11156_1_gram23 : Tree 12 := .close 12 0x21b6b183b873b673b372b362726121303264b6738163b342
private theorem box11156_1_gram23_checked : box11156_1_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box11156_1_gram23_run (by decide +kernel)

def box11156_1_gram21 : Tree 12 := .split 12 0xb4a554bab4a554bab4a554bab4a554bab432324032644031 3 6 (127802314817412) box11156_1_gram22 box11156_1_gram23
private theorem box11156_1_gram21_checked : box11156_1_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box11156_1_gram21_run box11156_1_gram21_left_eq box11156_1_gram21_right_eq box11156_1_gram22_checked box11156_1_gram23_checked

private def box11156_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram20_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_1_gram24_run0 : Option (Grid 12) := box11156_1_gram24_run0Rows.map Grid.ofRows
private theorem box11156_1_gram24_run0_eq : (box11156_1_gram20_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_1_gram24_run0 := by decide +kernel

private theorem box11156_1_gram24_run : box11156_1_gram20_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_1_gram24_run0 :=
  box11156_1_gram24_run0_eq

def box11156_1_gram24 : Tree 12 := .close 3 0x432032644031
private theorem box11156_1_gram24_checked : box11156_1_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box11156_1_gram24_run (by decide +kernel)

def box11156_1_gram20 : Tree 12 := .split 0 0x0 3 4 (44000993215818) box11156_1_gram21 box11156_1_gram24
private theorem box11156_1_gram20_checked : box11156_1_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box11156_1_gram20_run box11156_1_gram20_left_eq box11156_1_gram20_right_eq box11156_1_gram21_checked box11156_1_gram24_checked

private def box11156_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram19_right.bind (run row11156Orientation.signs 25 0xb172b142b432b13271327261324143214230213032103264b2734362b342726132414031432142302130b4a5326454634362))).map Grid.toRows)
private def box11156_1_gram25_run0 : Option (Grid 12) := box11156_1_gram25_run0Rows.map Grid.ofRows
private theorem box11156_1_gram25_run0_eq : (box11156_1_gram19_right.bind (run row11156Orientation.signs 25 0xb172b142b432b13271327261324143214230213032103264b2734362b342726132414031432142302130b4a5326454634362)) = box11156_1_gram25_run0 := by decide +kernel

private theorem box11156_1_gram25_run : box11156_1_gram19_right.bind (run row11156Orientation.signs 25 0xb172b142b432b13271327261324143214230213032103264b2734362b342726132414031432142302130b4a5326454634362) = box11156_1_gram25_run0 :=
  box11156_1_gram25_run0_eq

def box11156_1_gram25 : Tree 12 := .close 25 0xb172b142b432b13271327261324143214230213032103264b2734362b342726132414031432142302130b4a5326454634362
private theorem box11156_1_gram25_checked : box11156_1_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box11156_1_gram25_run (by decide +kernel)

def box11156_1_gram19 : Tree 12 := .split 3 0x324063944031 3 6 (146000885043815) box11156_1_gram20 box11156_1_gram25
private theorem box11156_1_gram19_checked : box11156_1_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box11156_1_gram19_run box11156_1_gram19_left_eq box11156_1_gram19_right_eq box11156_1_gram20_checked box11156_1_gram25_checked

private def box11156_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_1_gram18_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_1_gram26_run0 : Option (Grid 12) := box11156_1_gram26_run0Rows.map Grid.ofRows
private theorem box11156_1_gram26_run0_eq : (box11156_1_gram18_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_1_gram26_run0 := by decide +kernel

private theorem box11156_1_gram26_run : box11156_1_gram18_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_1_gram26_run0 :=
  box11156_1_gram26_run0_eq

def box11156_1_gram26 : Tree 12 := .close 3 0x432032644031
private theorem box11156_1_gram26_checked : box11156_1_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box11156_1_gram26_run (by decide +kernel)

def box11156_1_gram18 : Tree 12 := .split 0 0x0 3 4 (73321252201997) box11156_1_gram19 box11156_1_gram26
private theorem box11156_1_gram18_checked : box11156_1_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_1_gram18_run box11156_1_gram18_left_eq box11156_1_gram18_right_eq box11156_1_gram19_checked box11156_1_gram26_checked

def box11156_1_gram0 : Tree 12 := .split 4 0x321087a9a1972140 3 6 (109603744591009) box11156_1_gram1 box11156_1_gram18
private theorem box11156_1_gram0_checked : box11156_1_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_1_start = true :=
  Tree.checkToFrom_split_eq box11156_1_gram0_run box11156_1_gram0_left_eq box11156_1_gram0_right_eq box11156_1_gram1_checked box11156_1_gram18_checked

def box11156_1 : CoherenceTree 12 := .box box11156_1_gram0

theorem box11156_1_checked : box11156_1.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11156_1_gram0)
    box11156_1_start_eq box11156_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
