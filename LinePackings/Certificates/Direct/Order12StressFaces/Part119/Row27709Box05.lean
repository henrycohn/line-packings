module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27709_5_start : Option (Grid 12) := box27709_5_startRows.map Grid.ofRows
private theorem box27709_5_start_eq : (some (angleStart row27709Pattern row27709Cuts (207112806300908, 207482242207841))) = box27709_5_start := by decide +kernel

private def box27709_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_5_start.bind (run row27709Orientation.signs 13 0x21303210b1a521303210a1b5b1a52130321032a6985391535481))).map Grid.toRows)
private def box27709_5_gram0_run0 : Option (Grid 12) := box27709_5_gram0_run0Rows.map Grid.ofRows
private theorem box27709_5_gram0_run0_eq : (box27709_5_start.bind (run row27709Orientation.signs 13 0x21303210b1a521303210a1b5b1a52130321032a6985391535481)) = box27709_5_gram0_run0 := by decide +kernel

private theorem box27709_5_gram0_run : box27709_5_start.bind (run row27709Orientation.signs 13 0x21303210b1a521303210a1b5b1a52130321032a6985391535481) = box27709_5_gram0_run0 :=
  box27709_5_gram0_run0_eq

private def box27709_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_5_gram0_run0 0 0 1 9 (133557038315692) false).map Grid.toRows)
private def box27709_5_gram0_left : Option (Grid 12) := box27709_5_gram0_leftRows.map Grid.ofRows
private theorem box27709_5_gram0_left_eq : splitChild? row27709Orientation.signs box27709_5_gram0_run0 0 0 1 9 (133557038315692) false = box27709_5_gram0_left := by decide +kernel

private def box27709_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_5_gram0_run0 0 0 1 9 (133557038315692) true).map Grid.toRows)
private def box27709_5_gram0_right : Option (Grid 12) := box27709_5_gram0_rightRows.map Grid.ofRows
private theorem box27709_5_gram0_right_eq : splitChild? row27709Orientation.signs box27709_5_gram0_run0 0 0 1 9 (133557038315692) true = box27709_5_gram0_right := by decide +kernel

private def box27709_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_5_gram0_left.bind (run row27709Orientation.signs 2 0x91858193))).map Grid.toRows)
private def box27709_5_gram1_run0 : Option (Grid 12) := box27709_5_gram1_run0Rows.map Grid.ofRows
private theorem box27709_5_gram1_run0_eq : (box27709_5_gram0_left.bind (run row27709Orientation.signs 2 0x91858193)) = box27709_5_gram1_run0 := by decide +kernel

private theorem box27709_5_gram1_run : box27709_5_gram0_left.bind (run row27709Orientation.signs 2 0x91858193) = box27709_5_gram1_run0 :=
  box27709_5_gram1_run0_eq

private def box27709_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_5_gram1_run0 0 0 1 11 (88332934854650) false).map Grid.toRows)
private def box27709_5_gram1_left : Option (Grid 12) := box27709_5_gram1_leftRows.map Grid.ofRows
private theorem box27709_5_gram1_left_eq : splitChild? row27709Orientation.signs box27709_5_gram1_run0 0 0 1 11 (88332934854650) false = box27709_5_gram1_left := by decide +kernel

private def box27709_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_5_gram1_run0 0 0 1 11 (88332934854650) true).map Grid.toRows)
private def box27709_5_gram1_right : Option (Grid 12) := box27709_5_gram1_rightRows.map Grid.ofRows
private theorem box27709_5_gram1_right_eq : splitChild? row27709Orientation.signs box27709_5_gram1_run0 0 0 1 11 (88332934854650) true = box27709_5_gram1_right := by decide +kernel

private def box27709_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_5_gram1_left.bind (run row27709Orientation.signs 11 0x92b6b29692b6b29692b6b29692b6b29692b6b2a1a1b5))).map Grid.toRows)
private def box27709_5_gram2_run0 : Option (Grid 12) := box27709_5_gram2_run0Rows.map Grid.ofRows
private theorem box27709_5_gram2_run0_eq : (box27709_5_gram1_left.bind (run row27709Orientation.signs 11 0x92b6b29692b6b29692b6b29692b6b29692b6b2a1a1b5)) = box27709_5_gram2_run0 := by decide +kernel

private theorem box27709_5_gram2_run : box27709_5_gram1_left.bind (run row27709Orientation.signs 11 0x92b6b29692b6b29692b6b29692b6b29692b6b2a1a1b5) = box27709_5_gram2_run0 :=
  box27709_5_gram2_run0_eq

private def box27709_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_5_gram2_run0 0 0 1 9 (97903493248172) false).map Grid.toRows)
private def box27709_5_gram2_left : Option (Grid 12) := box27709_5_gram2_leftRows.map Grid.ofRows
private theorem box27709_5_gram2_left_eq : splitChild? row27709Orientation.signs box27709_5_gram2_run0 0 0 1 9 (97903493248172) false = box27709_5_gram2_left := by decide +kernel

private def box27709_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_5_gram2_run0 0 0 1 9 (97903493248172) true).map Grid.toRows)
private def box27709_5_gram2_right : Option (Grid 12) := box27709_5_gram2_rightRows.map Grid.ofRows
private theorem box27709_5_gram2_right_eq : splitChild? row27709Orientation.signs box27709_5_gram2_run0 0 0 1 9 (97903493248172) true = box27709_5_gram2_right := by decide +kernel

private def box27709_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_5_gram2_left.bind (run row27709Orientation.signs 2 0x98519831))).map Grid.toRows)
private def box27709_5_gram3_run0 : Option (Grid 12) := box27709_5_gram3_run0Rows.map Grid.ofRows
private theorem box27709_5_gram3_run0_eq : (box27709_5_gram2_left.bind (run row27709Orientation.signs 2 0x98519831)) = box27709_5_gram3_run0 := by decide +kernel

private theorem box27709_5_gram3_run : box27709_5_gram2_left.bind (run row27709Orientation.signs 2 0x98519831) = box27709_5_gram3_run0 :=
  box27709_5_gram3_run0_eq

def box27709_5_gram3 : Tree 12 := .close 2 0x98519831
private theorem box27709_5_gram3_checked : box27709_5_gram3.checkToFrom row27709Orientation.signs (fun _ => false) box27709_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27709_5_gram3_run (by decide +kernel)

private def box27709_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_5_gram2_right.bind (run row27709Orientation.signs 27 0xa1b5b1a5a162219092b6b296b196619461a26431219092b6b296619461a26192b2a1219092b6b296b2a1219092b6b2a1219043919031))).map Grid.toRows)
private def box27709_5_gram4_run0 : Option (Grid 12) := box27709_5_gram4_run0Rows.map Grid.ofRows
private theorem box27709_5_gram4_run0_eq : (box27709_5_gram2_right.bind (run row27709Orientation.signs 27 0xa1b5b1a5a162219092b6b296b196619461a26431219092b6b296619461a26192b2a1219092b6b296b2a1219092b6b2a1219043919031)) = box27709_5_gram4_run0 := by decide +kernel

private theorem box27709_5_gram4_run : box27709_5_gram2_right.bind (run row27709Orientation.signs 27 0xa1b5b1a5a162219092b6b296b196619461a26431219092b6b296619461a26192b2a1219092b6b296b2a1219092b6b2a1219043919031) = box27709_5_gram4_run0 :=
  box27709_5_gram4_run0_eq

def box27709_5_gram4 : Tree 12 := .close 27 0xa1b5b1a5a162219092b6b296b196619461a26431219092b6b296619461a26192b2a1219092b6b296b2a1219092b6b2a1219043919031
private theorem box27709_5_gram4_checked : box27709_5_gram4.checkToFrom row27709Orientation.signs (fun _ => false) box27709_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27709_5_gram4_run (by decide +kernel)

def box27709_5_gram2 : Tree 12 := .split 11 0x92b6b29692b6b29692b6b29692b6b29692b6b2a1a1b5 1 9 (97903493248172) box27709_5_gram3 box27709_5_gram4
private theorem box27709_5_gram2_checked : box27709_5_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27709_5_gram2_run box27709_5_gram2_left_eq box27709_5_gram2_right_eq box27709_5_gram3_checked box27709_5_gram4_checked

private def box27709_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_5_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841))).map Grid.toRows)
private def box27709_5_gram5_run0 : Option (Grid 12) := box27709_5_gram5_run0Rows.map Grid.ofRows
private theorem box27709_5_gram5_run0_eq : (box27709_5_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841)) = box27709_5_gram5_run0 := by decide +kernel

private theorem box27709_5_gram5_run : box27709_5_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841) = box27709_5_gram5_run0 :=
  box27709_5_gram5_run0_eq

def box27709_5_gram5 : Tree 12 := .close 7 0xb84181bab1a8a1b5b184b851b841
private theorem box27709_5_gram5_checked : box27709_5_gram5.checkToFrom row27709Orientation.signs (fun _ => false) box27709_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27709_5_gram5_run (by decide +kernel)

def box27709_5_gram1 : Tree 12 := .split 2 0x91858193 1 11 (88332934854650) box27709_5_gram2 box27709_5_gram5
private theorem box27709_5_gram1_checked : box27709_5_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27709_5_gram1_run box27709_5_gram1_left_eq box27709_5_gram1_right_eq box27709_5_gram2_checked box27709_5_gram5_checked

private def box27709_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_5_gram0_right.bind (run row27709Orientation.signs 4 0x61a2a1b5b1946193))).map Grid.toRows)
private def box27709_5_gram6_run0 : Option (Grid 12) := box27709_5_gram6_run0Rows.map Grid.ofRows
private theorem box27709_5_gram6_run0_eq : (box27709_5_gram0_right.bind (run row27709Orientation.signs 4 0x61a2a1b5b1946193)) = box27709_5_gram6_run0 := by decide +kernel

private theorem box27709_5_gram6_run : box27709_5_gram0_right.bind (run row27709Orientation.signs 4 0x61a2a1b5b1946193) = box27709_5_gram6_run0 :=
  box27709_5_gram6_run0_eq

private def box27709_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_5_gram6_run0 0 0 1 11 (67607496849088) false).map Grid.toRows)
private def box27709_5_gram6_left : Option (Grid 12) := box27709_5_gram6_leftRows.map Grid.ofRows
private theorem box27709_5_gram6_left_eq : splitChild? row27709Orientation.signs box27709_5_gram6_run0 0 0 1 11 (67607496849088) false = box27709_5_gram6_left := by decide +kernel

private def box27709_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_5_gram6_run0 0 0 1 11 (67607496849088) true).map Grid.toRows)
private def box27709_5_gram6_right : Option (Grid 12) := box27709_5_gram6_rightRows.map Grid.ofRows
private theorem box27709_5_gram6_right_eq : splitChild? row27709Orientation.signs box27709_5_gram6_run0 0 0 1 11 (67607496849088) true = box27709_5_gram6_right := by decide +kernel

private def box27709_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_5_gram6_left.bind (run row27709Orientation.signs 6 0xb29692b6b29692b6b2a1a1b5))).map Grid.toRows)
private def box27709_5_gram7_run0 : Option (Grid 12) := box27709_5_gram7_run0Rows.map Grid.ofRows
private theorem box27709_5_gram7_run0_eq : (box27709_5_gram6_left.bind (run row27709Orientation.signs 6 0xb29692b6b29692b6b2a1a1b5)) = box27709_5_gram7_run0 := by decide +kernel

private theorem box27709_5_gram7_run : box27709_5_gram6_left.bind (run row27709Orientation.signs 6 0xb29692b6b29692b6b2a1a1b5) = box27709_5_gram7_run0 :=
  box27709_5_gram7_run0_eq

private def box27709_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_5_gram7_run0 0 0 1 9 (169992173098842) false).map Grid.toRows)
private def box27709_5_gram7_left : Option (Grid 12) := box27709_5_gram7_leftRows.map Grid.ofRows
private theorem box27709_5_gram7_left_eq : splitChild? row27709Orientation.signs box27709_5_gram7_run0 0 0 1 9 (169992173098842) false = box27709_5_gram7_left := by decide +kernel

private def box27709_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_5_gram7_run0 0 0 1 9 (169992173098842) true).map Grid.toRows)
private def box27709_5_gram7_right : Option (Grid 12) := box27709_5_gram7_rightRows.map Grid.ofRows
private theorem box27709_5_gram7_right_eq : splitChild? row27709Orientation.signs box27709_5_gram7_run0 0 0 1 9 (169992173098842) true = box27709_5_gram7_right := by decide +kernel

private def box27709_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_5_gram7_left.bind (run row27709Orientation.signs 29 0x91323210219332912130321092b6b296b2a132912130321092b6b296b2a13291219092b6b296b2a1219092b6b296b2a1219092b6b2a190312190))).map Grid.toRows)
private def box27709_5_gram8_run0 : Option (Grid 12) := box27709_5_gram8_run0Rows.map Grid.ofRows
private theorem box27709_5_gram8_run0_eq : (box27709_5_gram7_left.bind (run row27709Orientation.signs 29 0x91323210219332912130321092b6b296b2a132912130321092b6b296b2a13291219092b6b296b2a1219092b6b296b2a1219092b6b2a190312190)) = box27709_5_gram8_run0 := by decide +kernel

private theorem box27709_5_gram8_run : box27709_5_gram7_left.bind (run row27709Orientation.signs 29 0x91323210219332912130321092b6b296b2a132912130321092b6b296b2a13291219092b6b296b2a1219092b6b296b2a1219092b6b2a190312190) = box27709_5_gram8_run0 :=
  box27709_5_gram8_run0_eq

def box27709_5_gram8 : Tree 12 := .close 29 0x91323210219332912130321092b6b296b2a132912130321092b6b296b2a13291219092b6b296b2a1219092b6b296b2a1219092b6b2a190312190
private theorem box27709_5_gram8_checked : box27709_5_gram8.checkToFrom row27709Orientation.signs (fun _ => false) box27709_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27709_5_gram8_run (by decide +kernel)

private def box27709_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_5_gram7_right.bind (run row27709Orientation.signs 21 0xa78171a8a1878193984171b481939841a1b5b19581939853915398419531531081939853509198419531))).map Grid.toRows)
private def box27709_5_gram9_run0 : Option (Grid 12) := box27709_5_gram9_run0Rows.map Grid.ofRows
private theorem box27709_5_gram9_run0_eq : (box27709_5_gram7_right.bind (run row27709Orientation.signs 21 0xa78171a8a1878193984171b481939841a1b5b19581939853915398419531531081939853509198419531)) = box27709_5_gram9_run0 := by decide +kernel

private theorem box27709_5_gram9_run : box27709_5_gram7_right.bind (run row27709Orientation.signs 21 0xa78171a8a1878193984171b481939841a1b5b19581939853915398419531531081939853509198419531) = box27709_5_gram9_run0 :=
  box27709_5_gram9_run0_eq

def box27709_5_gram9 : Tree 12 := .close 21 0xa78171a8a1878193984171b481939841a1b5b19581939853915398419531531081939853509198419531
private theorem box27709_5_gram9_checked : box27709_5_gram9.checkToFrom row27709Orientation.signs (fun _ => false) box27709_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27709_5_gram9_run (by decide +kernel)

def box27709_5_gram7 : Tree 12 := .split 6 0xb29692b6b29692b6b2a1a1b5 1 9 (169992173098842) box27709_5_gram8 box27709_5_gram9
private theorem box27709_5_gram7_checked : box27709_5_gram7.checkToFrom row27709Orientation.signs (fun _ => false) box27709_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27709_5_gram7_run box27709_5_gram7_left_eq box27709_5_gram7_right_eq box27709_5_gram8_checked box27709_5_gram9_checked

private def box27709_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_5_gram6_right.bind (run row27709Orientation.signs 19 0x6194619363a261a2a362a63264a1a271a451a3212130321091ba71ba61b971a821a6a1b561b5))).map Grid.toRows)
private def box27709_5_gram10_run0 : Option (Grid 12) := box27709_5_gram10_run0Rows.map Grid.ofRows
private theorem box27709_5_gram10_run0_eq : (box27709_5_gram6_right.bind (run row27709Orientation.signs 19 0x6194619363a261a2a362a63264a1a271a451a3212130321091ba71ba61b971a821a6a1b561b5)) = box27709_5_gram10_run0 := by decide +kernel

private theorem box27709_5_gram10_run : box27709_5_gram6_right.bind (run row27709Orientation.signs 19 0x6194619363a261a2a362a63264a1a271a451a3212130321091ba71ba61b971a821a6a1b561b5) = box27709_5_gram10_run0 :=
  box27709_5_gram10_run0_eq

def box27709_5_gram10 : Tree 12 := .close 19 0x6194619363a261a2a362a63264a1a271a451a3212130321091ba71ba61b971a821a6a1b561b5
private theorem box27709_5_gram10_checked : box27709_5_gram10.checkToFrom row27709Orientation.signs (fun _ => false) box27709_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27709_5_gram10_run (by decide +kernel)

def box27709_5_gram6 : Tree 12 := .split 4 0x61a2a1b5b1946193 1 11 (67607496849088) box27709_5_gram7 box27709_5_gram10
private theorem box27709_5_gram6_checked : box27709_5_gram6.checkToFrom row27709Orientation.signs (fun _ => false) box27709_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27709_5_gram6_run box27709_5_gram6_left_eq box27709_5_gram6_right_eq box27709_5_gram7_checked box27709_5_gram10_checked

def box27709_5_gram0 : Tree 12 := .split 13 0x21303210b1a521303210a1b5b1a52130321032a6985391535481 1 9 (133557038315692) box27709_5_gram1 box27709_5_gram6
private theorem box27709_5_gram0_checked : box27709_5_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_5_start = true :=
  Tree.checkToFrom_split_eq box27709_5_gram0_run box27709_5_gram0_left_eq box27709_5_gram0_right_eq box27709_5_gram1_checked box27709_5_gram6_checked

def box27709_5 : CoherenceTree 12 := .box box27709_5_gram0

theorem box27709_5_checked : box27709_5.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27709_5_gram0)
    box27709_5_start_eq box27709_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
