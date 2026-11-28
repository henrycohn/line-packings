module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27943_12_start : Option (Grid 12) := box27943_12_startRows.map Grid.ofRows
private theorem box27943_12_start_eq : (some (angleStart row27943Pattern row27943Cuts (208221114021707, 208590549928640))) = box27943_12_start := by decide +kernel

private def box27943_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_start.bind (run row27943Orientation.signs 6 0x21303210213032102130b781))).map Grid.toRows)
private def box27943_12_gram0_run0 : Option (Grid 12) := box27943_12_gram0_run0Rows.map Grid.ofRows
private theorem box27943_12_gram0_run0_eq : (box27943_12_start.bind (run row27943Orientation.signs 6 0x21303210213032102130b781)) = box27943_12_gram0_run0 := by decide +kernel

private theorem box27943_12_gram0_run : box27943_12_start.bind (run row27943Orientation.signs 6 0x21303210213032102130b781) = box27943_12_gram0_run0 :=
  box27943_12_gram0_run0_eq

private def box27943_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram0_run0 0 0 3 11 (-117589355706549) false).map Grid.toRows)
private def box27943_12_gram0_left : Option (Grid 12) := box27943_12_gram0_leftRows.map Grid.ofRows
private theorem box27943_12_gram0_left_eq : splitChild? row27943Orientation.signs box27943_12_gram0_run0 0 0 3 11 (-117589355706549) false = box27943_12_gram0_left := by decide +kernel

private def box27943_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram0_run0 0 0 3 11 (-117589355706549) true).map Grid.toRows)
private def box27943_12_gram0_right : Option (Grid 12) := box27943_12_gram0_rightRows.map Grid.ofRows
private theorem box27943_12_gram0_right_eq : splitChild? row27943Orientation.signs box27943_12_gram0_run0 0 0 3 11 (-117589355706549) true = box27943_12_gram0_right := by decide +kernel

private def box27943_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram0_left.bind (run row27943Orientation.signs 6 0xa031b1a3a15363a9a395a3b9))).map Grid.toRows)
private def box27943_12_gram1_run0 : Option (Grid 12) := box27943_12_gram1_run0Rows.map Grid.ofRows
private theorem box27943_12_gram1_run0_eq : (box27943_12_gram0_left.bind (run row27943Orientation.signs 6 0xa031b1a3a15363a9a395a3b9)) = box27943_12_gram1_run0 := by decide +kernel

private theorem box27943_12_gram1_run : box27943_12_gram0_left.bind (run row27943Orientation.signs 6 0xa031b1a3a15363a9a395a3b9) = box27943_12_gram1_run0 :=
  box27943_12_gram1_run0_eq

private def box27943_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram1_run0 0 0 1 11 (80680246286295) false).map Grid.toRows)
private def box27943_12_gram1_left : Option (Grid 12) := box27943_12_gram1_leftRows.map Grid.ofRows
private theorem box27943_12_gram1_left_eq : splitChild? row27943Orientation.signs box27943_12_gram1_run0 0 0 1 11 (80680246286295) false = box27943_12_gram1_left := by decide +kernel

private def box27943_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram1_run0 0 0 1 11 (80680246286295) true).map Grid.toRows)
private def box27943_12_gram1_right : Option (Grid 12) := box27943_12_gram1_rightRows.map Grid.ofRows
private theorem box27943_12_gram1_right_eq : splitChild? row27943Orientation.signs box27943_12_gram1_run0 0 0 1 11 (80680246286295) true = box27943_12_gram1_right := by decide +kernel

private def box27943_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram1_left.bind (run row27943Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box27943_12_gram2_run0 : Option (Grid 12) := box27943_12_gram2_run0Rows.map Grid.ofRows
private theorem box27943_12_gram2_run0_eq : (box27943_12_gram1_left.bind (run row27943Orientation.signs 1 0x85b1)) = box27943_12_gram2_run0 := by decide +kernel

private theorem box27943_12_gram2_run : box27943_12_gram1_left.bind (run row27943Orientation.signs 1 0x85b1) = box27943_12_gram2_run0 :=
  box27943_12_gram2_run0_eq

private def box27943_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram2_run0 0 0 3 11 (-163089952817595) false).map Grid.toRows)
private def box27943_12_gram2_left : Option (Grid 12) := box27943_12_gram2_leftRows.map Grid.ofRows
private theorem box27943_12_gram2_left_eq : splitChild? row27943Orientation.signs box27943_12_gram2_run0 0 0 3 11 (-163089952817595) false = box27943_12_gram2_left := by decide +kernel

private def box27943_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram2_run0 0 0 3 11 (-163089952817595) true).map Grid.toRows)
private def box27943_12_gram2_right : Option (Grid 12) := box27943_12_gram2_rightRows.map Grid.ofRows
private theorem box27943_12_gram2_right_eq : splitChild? row27943Orientation.signs box27943_12_gram2_run0 0 0 3 11 (-163089952817595) true = box27943_12_gram2_right := by decide +kernel

private theorem box27943_12_gram3_run : box27943_12_gram2_left.bind (run row27943Orientation.signs 0 0x0) = box27943_12_gram2_left :=
  run_from_zero row27943Orientation.signs 0 box27943_12_gram2_left

private def box27943_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram2_left 0 0 3 11 (-185840251373118) false).map Grid.toRows)
private def box27943_12_gram3_left : Option (Grid 12) := box27943_12_gram3_leftRows.map Grid.ofRows
private theorem box27943_12_gram3_left_eq : splitChild? row27943Orientation.signs box27943_12_gram2_left 0 0 3 11 (-185840251373118) false = box27943_12_gram3_left := by decide +kernel

private def box27943_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram2_left 0 0 3 11 (-185840251373118) true).map Grid.toRows)
private def box27943_12_gram3_right : Option (Grid 12) := box27943_12_gram3_rightRows.map Grid.ofRows
private theorem box27943_12_gram3_right_eq : splitChild? row27943Orientation.signs box27943_12_gram2_left 0 0 3 11 (-185840251373118) true = box27943_12_gram3_right := by decide +kernel

private def box27943_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram3_left.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_12_gram4_run0 : Option (Grid 12) := box27943_12_gram4_run0Rows.map Grid.ofRows
private theorem box27943_12_gram4_run0_eq : (box27943_12_gram3_left.bind (run row27943Orientation.signs 1 0xb031)) = box27943_12_gram4_run0 := by decide +kernel

private theorem box27943_12_gram4_run : box27943_12_gram3_left.bind (run row27943Orientation.signs 1 0xb031) = box27943_12_gram4_run0 :=
  box27943_12_gram4_run0_eq

def box27943_12_gram4 : Tree 12 := .close 1 0xb031
private theorem box27943_12_gram4_checked : box27943_12_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27943_12_gram4_run (by decide +kernel)

private def box27943_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram3_right.bind (run row27943Orientation.signs 12 0x63b9526363b1968161b5b19381939183b083809198b391b3))).map Grid.toRows)
private def box27943_12_gram5_run0 : Option (Grid 12) := box27943_12_gram5_run0Rows.map Grid.ofRows
private theorem box27943_12_gram5_run0_eq : (box27943_12_gram3_right.bind (run row27943Orientation.signs 12 0x63b9526363b1968161b5b19381939183b083809198b391b3)) = box27943_12_gram5_run0 := by decide +kernel

private theorem box27943_12_gram5_run : box27943_12_gram3_right.bind (run row27943Orientation.signs 12 0x63b9526363b1968161b5b19381939183b083809198b391b3) = box27943_12_gram5_run0 :=
  box27943_12_gram5_run0_eq

private def box27943_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram5_run0 0 0 1 11 (44255819257077) false).map Grid.toRows)
private def box27943_12_gram5_left : Option (Grid 12) := box27943_12_gram5_leftRows.map Grid.ofRows
private theorem box27943_12_gram5_left_eq : splitChild? row27943Orientation.signs box27943_12_gram5_run0 0 0 1 11 (44255819257077) false = box27943_12_gram5_left := by decide +kernel

private def box27943_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram5_run0 0 0 1 11 (44255819257077) true).map Grid.toRows)
private def box27943_12_gram5_right : Option (Grid 12) := box27943_12_gram5_rightRows.map Grid.ofRows
private theorem box27943_12_gram5_right_eq : splitChild? row27943Orientation.signs box27943_12_gram5_run0 0 0 1 11 (44255819257077) true = box27943_12_gram5_right := by decide +kernel

private def box27943_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram5_left.bind (run row27943Orientation.signs 12 0xa53232b15231213032a6a395a25363b153b152b132b121b0))).map Grid.toRows)
private def box27943_12_gram6_run0 : Option (Grid 12) := box27943_12_gram6_run0Rows.map Grid.ofRows
private theorem box27943_12_gram6_run0_eq : (box27943_12_gram5_left.bind (run row27943Orientation.signs 12 0xa53232b15231213032a6a395a25363b153b152b132b121b0)) = box27943_12_gram6_run0 := by decide +kernel

private theorem box27943_12_gram6_run : box27943_12_gram5_left.bind (run row27943Orientation.signs 12 0xa53232b15231213032a6a395a25363b153b152b132b121b0) = box27943_12_gram6_run0 :=
  box27943_12_gram6_run0_eq

def box27943_12_gram6 : Tree 12 := .close 12 0xa53232b15231213032a6a395a25363b153b152b132b121b0
private theorem box27943_12_gram6_checked : box27943_12_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27943_12_gram6_run (by decide +kernel)

private def box27943_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram5_right.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_12_gram7_run0 : Option (Grid 12) := box27943_12_gram7_run0Rows.map Grid.ofRows
private theorem box27943_12_gram7_run0_eq : (box27943_12_gram5_right.bind (run row27943Orientation.signs 1 0xb031)) = box27943_12_gram7_run0 := by decide +kernel

private theorem box27943_12_gram7_run : box27943_12_gram5_right.bind (run row27943Orientation.signs 1 0xb031) = box27943_12_gram7_run0 :=
  box27943_12_gram7_run0_eq

def box27943_12_gram7 : Tree 12 := .close 1 0xb031
private theorem box27943_12_gram7_checked : box27943_12_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram7_run (by decide +kernel)

def box27943_12_gram5 : Tree 12 := .split 12 0x63b9526363b1968161b5b19381939183b083809198b391b3 1 11 (44255819257077) box27943_12_gram6 box27943_12_gram7
private theorem box27943_12_gram5_checked : box27943_12_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27943_12_gram5_run box27943_12_gram5_left_eq box27943_12_gram5_right_eq box27943_12_gram6_checked box27943_12_gram7_checked

def box27943_12_gram3 : Tree 12 := .split 0 0x0 3 11 (-185840251373118) box27943_12_gram4 box27943_12_gram5
private theorem box27943_12_gram3_checked : box27943_12_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_12_gram3_run box27943_12_gram3_left_eq box27943_12_gram3_right_eq box27943_12_gram4_checked box27943_12_gram5_checked

private def box27943_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram2_right.bind (run row27943Orientation.signs 4 0xa895a89373b898b3))).map Grid.toRows)
private def box27943_12_gram8_run0 : Option (Grid 12) := box27943_12_gram8_run0Rows.map Grid.ofRows
private theorem box27943_12_gram8_run0_eq : (box27943_12_gram2_right.bind (run row27943Orientation.signs 4 0xa895a89373b898b3)) = box27943_12_gram8_run0 := by decide +kernel

private theorem box27943_12_gram8_run : box27943_12_gram2_right.bind (run row27943Orientation.signs 4 0xa895a89373b898b3) = box27943_12_gram8_run0 :=
  box27943_12_gram8_run0_eq

private def box27943_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram8_run0 0 0 1 11 (53634203885376) false).map Grid.toRows)
private def box27943_12_gram8_left : Option (Grid 12) := box27943_12_gram8_leftRows.map Grid.ofRows
private theorem box27943_12_gram8_left_eq : splitChild? row27943Orientation.signs box27943_12_gram8_run0 0 0 1 11 (53634203885376) false = box27943_12_gram8_left := by decide +kernel

private def box27943_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram8_run0 0 0 1 11 (53634203885376) true).map Grid.toRows)
private def box27943_12_gram8_right : Option (Grid 12) := box27943_12_gram8_rightRows.map Grid.ofRows
private theorem box27943_12_gram8_right_eq : splitChild? row27943Orientation.signs box27943_12_gram8_run0 0 0 1 11 (53634203885376) true = box27943_12_gram8_right := by decide +kernel

private theorem box27943_12_gram9_run : box27943_12_gram8_left.bind (run row27943Orientation.signs 0 0x0) = box27943_12_gram8_left :=
  run_from_zero row27943Orientation.signs 0 box27943_12_gram8_left

private def box27943_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram8_left 0 0 3 11 (-140339654262072) false).map Grid.toRows)
private def box27943_12_gram9_left : Option (Grid 12) := box27943_12_gram9_leftRows.map Grid.ofRows
private theorem box27943_12_gram9_left_eq : splitChild? row27943Orientation.signs box27943_12_gram8_left 0 0 3 11 (-140339654262072) false = box27943_12_gram9_left := by decide +kernel

private def box27943_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram8_left 0 0 3 11 (-140339654262072) true).map Grid.toRows)
private def box27943_12_gram9_right : Option (Grid 12) := box27943_12_gram9_rightRows.map Grid.ofRows
private theorem box27943_12_gram9_right_eq : splitChild? row27943Orientation.signs box27943_12_gram8_left 0 0 3 11 (-140339654262072) true = box27943_12_gram9_right := by decide +kernel

private def box27943_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram9_left.bind (run row27943Orientation.signs 5 0xb083809398b391b3b031))).map Grid.toRows)
private def box27943_12_gram10_run0 : Option (Grid 12) := box27943_12_gram10_run0Rows.map Grid.ofRows
private theorem box27943_12_gram10_run0_eq : (box27943_12_gram9_left.bind (run row27943Orientation.signs 5 0xb083809398b391b3b031)) = box27943_12_gram10_run0 := by decide +kernel

private theorem box27943_12_gram10_run : box27943_12_gram9_left.bind (run row27943Orientation.signs 5 0xb083809398b391b3b031) = box27943_12_gram10_run0 :=
  box27943_12_gram10_run0_eq

private def box27943_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram10_run0 0 0 1 11 (40111182684917) false).map Grid.toRows)
private def box27943_12_gram10_left : Option (Grid 12) := box27943_12_gram10_leftRows.map Grid.ofRows
private theorem box27943_12_gram10_left_eq : splitChild? row27943Orientation.signs box27943_12_gram10_run0 0 0 1 11 (40111182684917) false = box27943_12_gram10_left := by decide +kernel

private def box27943_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram10_run0 0 0 1 11 (40111182684917) true).map Grid.toRows)
private def box27943_12_gram10_right : Option (Grid 12) := box27943_12_gram10_rightRows.map Grid.ofRows
private theorem box27943_12_gram10_right_eq : splitChild? row27943Orientation.signs box27943_12_gram10_run0 0 0 1 11 (40111182684917) true = box27943_12_gram10_right := by decide +kernel

private def box27943_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram10_left.bind (run row27943Orientation.signs 32 0x32b973b892a5a395a26352b1b26153212130321032b992a5a26352b1b2612130321032b992a5a26352b1b2612130321032b992a5a263a25352b1b2612130321032b9928382b12130321032b992a692b39283a25352b1b2612130321032b992a69283a25382b152b12130321032b992a69283a25382b121b0321032b992a6b083a25352b180b1928121b03210b08382b180b121b09283b08363b182b180b121b0321063b991b661b59685b08385b180b1b03121b0))).map Grid.toRows)
private def box27943_12_gram11_run0 : Option (Grid 12) := box27943_12_gram11_run0Rows.map Grid.ofRows
private theorem box27943_12_gram11_run0_eq : (box27943_12_gram10_left.bind (run row27943Orientation.signs 32 0x32b973b892a5a395a26352b1b26153212130321032b992a5a26352b1b2612130321032b992a5a26352b1b2612130321032b992a5a263a25352b1b2612130321032b9928382b12130321032b992a692b39283a25352b1b2612130321032b992a69283a25382b152b12130321032b992a69283a25382b121b0321032b992a6b083a25352b180b1928121b03210b08382b180b121b09283b08363b182b180b121b0321063b991b661b59685b08385b180b1b03121b0)) = box27943_12_gram11_run0 := by decide +kernel

private def box27943_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram11_run0.bind (run row27943Orientation.signs 32 0x32b973b892a5a395a26352b1b26153212130321032b992a5a26352b1b2612130321032b992a5a26352b1b2612130321032b992a5a263a25352b1b2612130321032b9928382b12130321032b992a692b39283a25352b1b2612130321032b992a69283a25382b152b12130321032b992a69283a253))).map Grid.toRows)
private def box27943_12_gram11_run32 : Option (Grid 12) := box27943_12_gram11_run32Rows.map Grid.ofRows
private theorem box27943_12_gram11_run32_eq : (box27943_12_gram11_run0.bind (run row27943Orientation.signs 32 0x32b973b892a5a395a26352b1b26153212130321032b992a5a26352b1b2612130321032b992a5a26352b1b2612130321032b992a5a263a25352b1b2612130321032b9928382b12130321032b992a692b39283a25352b1b2612130321032b992a69283a25382b152b12130321032b992a69283a253)) = box27943_12_gram11_run32 := by decide +kernel

private def box27943_12_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram11_run32.bind (run row27943Orientation.signs 26 0x32b973b892a5a395a26352b1b26153212130321032b992a5a26352b1b2612130321032b992a5a26352b1b2612130321032b992a5))).map Grid.toRows)
private def box27943_12_gram11_run64 : Option (Grid 12) := box27943_12_gram11_run64Rows.map Grid.ofRows
private theorem box27943_12_gram11_run64_eq : (box27943_12_gram11_run32.bind (run row27943Orientation.signs 26 0x32b973b892a5a395a26352b1b26153212130321032b992a5a26352b1b2612130321032b992a5a26352b1b2612130321032b992a5)) = box27943_12_gram11_run64 := by decide +kernel

private theorem box27943_12_gram11_run : box27943_12_gram10_left.bind (run row27943Orientation.signs 90 0x32b973b892a5a395a26352b1b26153212130321032b992a5a26352b1b2612130321032b992a5a26352b1b2612130321032b992a5a263a25352b1b2612130321032b9928382b12130321032b992a692b39283a25352b1b2612130321032b992a69283a25382b152b12130321032b992a69283a25382b121b0321032b992a6b083a25352b180b1928121b03210b08382b180b121b09283b08363b182b180b121b0321063b991b661b59685b08385b180b1b03121b0) = box27943_12_gram11_run64 :=
  run_from_eq row27943Orientation.signs 32 58 0x32b973b892a5a395a26352b1b26153212130321032b992a5a26352b1b2612130321032b992a5a26352b1b2612130321032b992a5a263a25352b1b2612130321032b9928382b12130321032b992a692b39283a25352b1b2612130321032b992a69283a25382b152b12130321032b992a69283a25382b121b0321032b992a6b083a25352b180b1928121b03210b08382b180b121b09283b08363b182b180b121b0321063b991b661b59685b08385b180b1b03121b0 box27943_12_gram11_run0_eq (run_from_eq row27943Orientation.signs 32 26 0x32b973b892a5a395a26352b1b26153212130321032b992a5a26352b1b2612130321032b992a5a26352b1b2612130321032b992a5a263a25352b1b2612130321032b9928382b12130321032b992a692b39283a25352b1b2612130321032b992a69283a25382b152b12130321032b992a69283a253 box27943_12_gram11_run32_eq (box27943_12_gram11_run64_eq))

private def box27943_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram11_run64 0 0 3 11 (-151714803539834) false).map Grid.toRows)
private def box27943_12_gram11_left : Option (Grid 12) := box27943_12_gram11_leftRows.map Grid.ofRows
private theorem box27943_12_gram11_left_eq : splitChild? row27943Orientation.signs box27943_12_gram11_run64 0 0 3 11 (-151714803539834) false = box27943_12_gram11_left := by decide +kernel

private def box27943_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram11_run64 0 0 3 11 (-151714803539834) true).map Grid.toRows)
private def box27943_12_gram11_right : Option (Grid 12) := box27943_12_gram11_rightRows.map Grid.ofRows
private theorem box27943_12_gram11_right_eq : splitChild? row27943Orientation.signs box27943_12_gram11_run64 0 0 3 11 (-151714803539834) true = box27943_12_gram11_right := by decide +kernel

private def box27943_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram11_left.bind (run row27943Orientation.signs 16 0x32b992a592b395a352a3a5935263a36263b153b152b132b1b231532121303210))).map Grid.toRows)
private def box27943_12_gram12_run0 : Option (Grid 12) := box27943_12_gram12_run0Rows.map Grid.ofRows
private theorem box27943_12_gram12_run0_eq : (box27943_12_gram11_left.bind (run row27943Orientation.signs 16 0x32b992a592b395a352a3a5935263a36263b153b152b132b1b231532121303210)) = box27943_12_gram12_run0 := by decide +kernel

private theorem box27943_12_gram12_run : box27943_12_gram11_left.bind (run row27943Orientation.signs 16 0x32b992a592b395a352a3a5935263a36263b153b152b132b1b231532121303210) = box27943_12_gram12_run0 :=
  box27943_12_gram12_run0_eq

def box27943_12_gram12 : Tree 12 := .close 16 0x32b992a592b395a352a3a5935263a36263b153b152b132b1b231532121303210
private theorem box27943_12_gram12_checked : box27943_12_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box27943_12_gram12_run (by decide +kernel)

private def box27943_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram11_right.bind (run row27943Orientation.signs 32 0x321032b9218792a571a48193a763a1b291b282b152b1b26176212130321032b973b892a5a39571a4ba938193a763a263a1b291b2a362763252b1b781b2615321ba902130321063b932b952a992a5968598b392b3ba93a362a062713252b1b021602121303210))).map Grid.toRows)
private def box27943_12_gram13_run0 : Option (Grid 12) := box27943_12_gram13_run0Rows.map Grid.ofRows
private theorem box27943_12_gram13_run0_eq : (box27943_12_gram11_right.bind (run row27943Orientation.signs 32 0x321032b9218792a571a48193a763a1b291b282b152b1b26176212130321032b973b892a5a39571a4ba938193a763a263a1b291b2a362763252b1b781b2615321ba902130321063b932b952a992a5968598b392b3ba93a362a062713252b1b021602121303210)) = box27943_12_gram13_run0 := by decide +kernel

private def box27943_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram13_run0.bind (run row27943Orientation.signs 19 0x321032b9218792a571a48193a763a1b291b282b152b1b26176212130321032b973b892a5a395))).map Grid.toRows)
private def box27943_12_gram13_run32 : Option (Grid 12) := box27943_12_gram13_run32Rows.map Grid.ofRows
private theorem box27943_12_gram13_run32_eq : (box27943_12_gram13_run0.bind (run row27943Orientation.signs 19 0x321032b9218792a571a48193a763a1b291b282b152b1b26176212130321032b973b892a5a395)) = box27943_12_gram13_run32 := by decide +kernel

private theorem box27943_12_gram13_run : box27943_12_gram11_right.bind (run row27943Orientation.signs 51 0x321032b9218792a571a48193a763a1b291b282b152b1b26176212130321032b973b892a5a39571a4ba938193a763a263a1b291b2a362763252b1b781b2615321ba902130321063b932b952a992a5968598b392b3ba93a362a062713252b1b021602121303210) = box27943_12_gram13_run32 :=
  run_from_eq row27943Orientation.signs 32 19 0x321032b9218792a571a48193a763a1b291b282b152b1b26176212130321032b973b892a5a39571a4ba938193a763a263a1b291b2a362763252b1b781b2615321ba902130321063b932b952a992a5968598b392b3ba93a362a062713252b1b021602121303210 box27943_12_gram13_run0_eq (box27943_12_gram13_run32_eq)

def box27943_12_gram13 : Tree 12 := .close 51 0x321032b9218792a571a48193a763a1b291b282b152b1b26176212130321032b973b892a5a39571a4ba938193a763a263a1b291b2a362763252b1b781b2615321ba902130321063b932b952a992a5968598b392b3ba93a362a062713252b1b021602121303210
private theorem box27943_12_gram13_checked : box27943_12_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram13_run (by decide +kernel)

def box27943_12_gram11 : Tree 12 := .split 90 0x32b973b892a5a395a26352b1b26153212130321032b992a5a26352b1b2612130321032b992a5a26352b1b2612130321032b992a5a263a25352b1b2612130321032b9928382b12130321032b992a692b39283a25352b1b2612130321032b992a69283a25382b152b12130321032b992a69283a25382b121b0321032b992a6b083a25352b180b1928121b03210b08382b180b121b09283b08363b182b180b121b0321063b991b661b59685b08385b180b1b03121b0 3 11 (-151714803539834) box27943_12_gram12 box27943_12_gram13
private theorem box27943_12_gram11_checked : box27943_12_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box27943_12_gram11_run box27943_12_gram11_left_eq box27943_12_gram11_right_eq box27943_12_gram12_checked box27943_12_gram13_checked

private def box27943_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram10_right.bind (run row27943Orientation.signs 32 0xa153a1b253a2ba32a532a2b152b132b1b2315231b321ba902130321032b992a69683a06286b19281b26182619031a2b021b0a2b692b691b6a395a0959683ba63a563a1638163a06286b163b160b1ba81b0615061603163b9a28661b5a895968591b385b182b1b031))).map Grid.toRows)
private def box27943_12_gram14_run0 : Option (Grid 12) := box27943_12_gram14_run0Rows.map Grid.ofRows
private theorem box27943_12_gram14_run0_eq : (box27943_12_gram10_right.bind (run row27943Orientation.signs 32 0xa153a1b253a2ba32a532a2b152b132b1b2315231b321ba902130321032b992a69683a06286b19281b26182619031a2b021b0a2b692b691b6a395a0959683ba63a563a1638163a06286b163b160b1ba81b0615061603163b9a28661b5a895968591b385b182b1b031)) = box27943_12_gram14_run0 := by decide +kernel

private def box27943_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram14_run0.bind (run row27943Orientation.signs 20 0xa153a1b253a2ba32a532a2b152b132b1b2315231b321ba902130321032b992a69683a06286b19281))).map Grid.toRows)
private def box27943_12_gram14_run32 : Option (Grid 12) := box27943_12_gram14_run32Rows.map Grid.ofRows
private theorem box27943_12_gram14_run32_eq : (box27943_12_gram14_run0.bind (run row27943Orientation.signs 20 0xa153a1b253a2ba32a532a2b152b132b1b2315231b321ba902130321032b992a69683a06286b19281)) = box27943_12_gram14_run32 := by decide +kernel

private theorem box27943_12_gram14_run : box27943_12_gram10_right.bind (run row27943Orientation.signs 52 0xa153a1b253a2ba32a532a2b152b132b1b2315231b321ba902130321032b992a69683a06286b19281b26182619031a2b021b0a2b692b691b6a395a0959683ba63a563a1638163a06286b163b160b1ba81b0615061603163b9a28661b5a895968591b385b182b1b031) = box27943_12_gram14_run32 :=
  run_from_eq row27943Orientation.signs 32 20 0xa153a1b253a2ba32a532a2b152b132b1b2315231b321ba902130321032b992a69683a06286b19281b26182619031a2b021b0a2b692b691b6a395a0959683ba63a563a1638163a06286b163b160b1ba81b0615061603163b9a28661b5a895968591b385b182b1b031 box27943_12_gram14_run0_eq (box27943_12_gram14_run32_eq)

def box27943_12_gram14 : Tree 12 := .close 52 0xa153a1b253a2ba32a532a2b152b132b1b2315231b321ba902130321032b992a69683a06286b19281b26182619031a2b021b0a2b692b691b6a395a0959683ba63a563a1638163a06286b163b160b1ba81b0615061603163b9a28661b5a895968591b385b182b1b031
private theorem box27943_12_gram14_checked : box27943_12_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram14_run (by decide +kernel)

def box27943_12_gram10 : Tree 12 := .split 5 0xb083809398b391b3b031 1 11 (40111182684917) box27943_12_gram11 box27943_12_gram14
private theorem box27943_12_gram10_checked : box27943_12_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box27943_12_gram10_run box27943_12_gram10_left_eq box27943_12_gram10_right_eq box27943_12_gram11_checked box27943_12_gram14_checked

private def box27943_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram9_right.bind (run row27943Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27943_12_gram15_run0 : Option (Grid 12) := box27943_12_gram15_run0Rows.map Grid.ofRows
private theorem box27943_12_gram15_run0_eq : (box27943_12_gram9_right.bind (run row27943Orientation.signs 2 0x809398b3)) = box27943_12_gram15_run0 := by decide +kernel

private theorem box27943_12_gram15_run : box27943_12_gram9_right.bind (run row27943Orientation.signs 2 0x809398b3) = box27943_12_gram15_run0 :=
  box27943_12_gram15_run0_eq

private def box27943_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram15_run0 0 0 1 11 (40111182684917) false).map Grid.toRows)
private def box27943_12_gram15_left : Option (Grid 12) := box27943_12_gram15_leftRows.map Grid.ofRows
private theorem box27943_12_gram15_left_eq : splitChild? row27943Orientation.signs box27943_12_gram15_run0 0 0 1 11 (40111182684917) false = box27943_12_gram15_left := by decide +kernel

private def box27943_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram15_run0 0 0 1 11 (40111182684917) true).map Grid.toRows)
private def box27943_12_gram15_right : Option (Grid 12) := box27943_12_gram15_rightRows.map Grid.ofRows
private theorem box27943_12_gram15_right_eq : splitChild? row27943Orientation.signs box27943_12_gram15_run0 0 0 1 11 (40111182684917) true = box27943_12_gram15_right := by decide +kernel

private def box27943_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram15_left.bind (run row27943Orientation.signs 26 0x3210a2539231632121b03210b2619261526121b0b031b08386b185b17681b4818031819391b3b461603163b991b861b5968585b1))).map Grid.toRows)
private def box27943_12_gram16_run0 : Option (Grid 12) := box27943_12_gram16_run0Rows.map Grid.ofRows
private theorem box27943_12_gram16_run0_eq : (box27943_12_gram15_left.bind (run row27943Orientation.signs 26 0x3210a2539231632121b03210b2619261526121b0b031b08386b185b17681b4818031819391b3b461603163b991b861b5968585b1)) = box27943_12_gram16_run0 := by decide +kernel

private theorem box27943_12_gram16_run : box27943_12_gram15_left.bind (run row27943Orientation.signs 26 0x3210a2539231632121b03210b2619261526121b0b031b08386b185b17681b4818031819391b3b461603163b991b861b5968585b1) = box27943_12_gram16_run0 :=
  box27943_12_gram16_run0_eq

private def box27943_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram16_run0 0 0 3 11 (-128964504984311) false).map Grid.toRows)
private def box27943_12_gram16_left : Option (Grid 12) := box27943_12_gram16_leftRows.map Grid.ofRows
private theorem box27943_12_gram16_left_eq : splitChild? row27943Orientation.signs box27943_12_gram16_run0 0 0 3 11 (-128964504984311) false = box27943_12_gram16_left := by decide +kernel

private def box27943_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram16_run0 0 0 3 11 (-128964504984311) true).map Grid.toRows)
private def box27943_12_gram16_right : Option (Grid 12) := box27943_12_gram16_rightRows.map Grid.ofRows
private theorem box27943_12_gram16_right_eq : splitChild? row27943Orientation.signs box27943_12_gram16_run0 0 0 3 11 (-128964504984311) true = box27943_12_gram16_right := by decide +kernel

private def box27943_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram16_left.bind (run row27943Orientation.signs 32 0x428784b182b142b1b481b4902130321032b992a55263847282b142b140b1b4819481b26194b0b4a094a0ba9021306320321032b952a992a59283a26352638472a06282b142b140b1b481b261b4a0ba9021306320321032b952a9847692a5a0959283a26352638472a062763286b182b142b164816321502121b0321052a981939283a26382b1b261903121b0632063b932b973b892a6968598b391b360b140b1b031))).map Grid.toRows)
private def box27943_12_gram17_run0 : Option (Grid 12) := box27943_12_gram17_run0Rows.map Grid.ofRows
private theorem box27943_12_gram17_run0_eq : (box27943_12_gram16_left.bind (run row27943Orientation.signs 32 0x428784b182b142b1b481b4902130321032b992a55263847282b142b140b1b4819481b26194b0b4a094a0ba9021306320321032b952a992a59283a26352638472a06282b142b140b1b481b261b4a0ba9021306320321032b952a9847692a5a0959283a26352638472a062763286b182b142b164816321502121b0321052a981939283a26382b1b261903121b0632063b932b973b892a6968598b391b360b140b1b031)) = box27943_12_gram17_run0 := by decide +kernel

private def box27943_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram17_run0.bind (run row27943Orientation.signs 32 0x428784b182b142b1b481b4902130321032b992a55263847282b142b140b1b4819481b26194b0b4a094a0ba9021306320321032b952a992a59283a26352638472a06282b142b140b1b481b261b4a0ba9021306320321032b952a9847692a5a0959283))).map Grid.toRows)
private def box27943_12_gram17_run32 : Option (Grid 12) := box27943_12_gram17_run32Rows.map Grid.ofRows
private theorem box27943_12_gram17_run32_eq : (box27943_12_gram17_run0.bind (run row27943Orientation.signs 32 0x428784b182b142b1b481b4902130321032b992a55263847282b142b140b1b4819481b26194b0b4a094a0ba9021306320321032b952a992a59283a26352638472a06282b142b140b1b481b261b4a0ba9021306320321032b952a9847692a5a0959283)) = box27943_12_gram17_run32 := by decide +kernel

private def box27943_12_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram17_run32.bind (run row27943Orientation.signs 17 0x428784b182b142b1b481b4902130321032b992a55263847282b142b140b1b4819481))).map Grid.toRows)
private def box27943_12_gram17_run64 : Option (Grid 12) := box27943_12_gram17_run64Rows.map Grid.ofRows
private theorem box27943_12_gram17_run64_eq : (box27943_12_gram17_run32.bind (run row27943Orientation.signs 17 0x428784b182b142b1b481b4902130321032b992a55263847282b142b140b1b4819481)) = box27943_12_gram17_run64 := by decide +kernel

private theorem box27943_12_gram17_run : box27943_12_gram16_left.bind (run row27943Orientation.signs 81 0x428784b182b142b1b481b4902130321032b992a55263847282b142b140b1b4819481b26194b0b4a094a0ba9021306320321032b952a992a59283a26352638472a06282b142b140b1b481b261b4a0ba9021306320321032b952a9847692a5a0959283a26352638472a062763286b182b142b164816321502121b0321052a981939283a26382b1b261903121b0632063b932b973b892a6968598b391b360b140b1b031) = box27943_12_gram17_run64 :=
  run_from_eq row27943Orientation.signs 32 49 0x428784b182b142b1b481b4902130321032b992a55263847282b142b140b1b4819481b26194b0b4a094a0ba9021306320321032b952a992a59283a26352638472a06282b142b140b1b481b261b4a0ba9021306320321032b952a9847692a5a0959283a26352638472a062763286b182b142b164816321502121b0321052a981939283a26382b1b261903121b0632063b932b973b892a6968598b391b360b140b1b031 box27943_12_gram17_run0_eq (run_from_eq row27943Orientation.signs 32 17 0x428784b182b142b1b481b4902130321032b992a55263847282b142b140b1b4819481b26194b0b4a094a0ba9021306320321032b952a992a59283a26352638472a06282b142b140b1b481b261b4a0ba9021306320321032b952a9847692a5a0959283 box27943_12_gram17_run32_eq (box27943_12_gram17_run64_eq))

def box27943_12_gram17 : Tree 12 := .close 81 0x428784b182b142b1b481b4902130321032b992a55263847282b142b140b1b4819481b26194b0b4a094a0ba9021306320321032b952a992a59283a26352638472a06282b142b140b1b481b261b4a0ba9021306320321032b952a9847692a5a0959283a26352638472a062763286b182b142b164816321502121b0321052a981939283a26382b1b261903121b0632063b932b973b892a6968598b391b360b140b1b031
private theorem box27943_12_gram17_checked : box27943_12_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box27943_12_gram17_run (by decide +kernel)

private def box27943_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram16_right.bind (run row27943Orientation.signs 32 0x81a4a893a1928472a36282b142b1b481b261a8419231b4a021306320321032b991b8847692a5a395a09564a3ba93a1938193a26352638472a362a062ba52763286b182b142b143916481903153212130632032b952a9738692a598b392b391b381b3a2635263763263b132b160b150b1b031))).map Grid.toRows)
private def box27943_12_gram18_run0 : Option (Grid 12) := box27943_12_gram18_run0Rows.map Grid.ofRows
private theorem box27943_12_gram18_run0_eq : (box27943_12_gram16_right.bind (run row27943Orientation.signs 32 0x81a4a893a1928472a36282b142b1b481b261a8419231b4a021306320321032b991b8847692a5a395a09564a3ba93a1938193a26352638472a362a062ba52763286b182b142b143916481903153212130632032b952a9738692a598b392b391b381b3a2635263763263b132b160b150b1b031)) = box27943_12_gram18_run0 := by decide +kernel

private def box27943_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram18_run0.bind (run row27943Orientation.signs 25 0x81a4a893a1928472a36282b142b1b481b261a8419231b4a021306320321032b991b8847692a5a395a09564a3ba93a1938193))).map Grid.toRows)
private def box27943_12_gram18_run32 : Option (Grid 12) := box27943_12_gram18_run32Rows.map Grid.ofRows
private theorem box27943_12_gram18_run32_eq : (box27943_12_gram18_run0.bind (run row27943Orientation.signs 25 0x81a4a893a1928472a36282b142b1b481b261a8419231b4a021306320321032b991b8847692a5a395a09564a3ba93a1938193)) = box27943_12_gram18_run32 := by decide +kernel

private theorem box27943_12_gram18_run : box27943_12_gram16_right.bind (run row27943Orientation.signs 57 0x81a4a893a1928472a36282b142b1b481b261a8419231b4a021306320321032b991b8847692a5a395a09564a3ba93a1938193a26352638472a362a062ba52763286b182b142b143916481903153212130632032b952a9738692a598b392b391b381b3a2635263763263b132b160b150b1b031) = box27943_12_gram18_run32 :=
  run_from_eq row27943Orientation.signs 32 25 0x81a4a893a1928472a36282b142b1b481b261a8419231b4a021306320321032b991b8847692a5a395a09564a3ba93a1938193a26352638472a362a062ba52763286b182b142b143916481903153212130632032b952a9738692a598b392b391b381b3a2635263763263b132b160b150b1b031 box27943_12_gram18_run0_eq (box27943_12_gram18_run32_eq)

def box27943_12_gram18 : Tree 12 := .close 57 0x81a4a893a1928472a36282b142b1b481b261a8419231b4a021306320321032b991b8847692a5a395a09564a3ba93a1938193a26352638472a362a062ba52763286b182b142b143916481903153212130632032b952a9738692a598b392b391b381b3a2635263763263b132b160b150b1b031
private theorem box27943_12_gram18_checked : box27943_12_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram18_run (by decide +kernel)

def box27943_12_gram16 : Tree 12 := .split 26 0x3210a2539231632121b03210b2619261526121b0b031b08386b185b17681b4818031819391b3b461603163b991b861b5968585b1 3 11 (-128964504984311) box27943_12_gram17 box27943_12_gram18
private theorem box27943_12_gram16_checked : box27943_12_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box27943_12_gram16_run box27943_12_gram16_left_eq box27943_12_gram16_right_eq box27943_12_gram17_checked box27943_12_gram18_checked

private def box27943_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram15_right.bind (run row27943Orientation.signs 32 0x218771a4a7638163a16282b1b261762163212130321032b992a6718492b39683a263a253763286b152b1768121b032109283816386b1b26182613261b051b03121b081638461b06150616351603163b973b861b5968585b1b781b031))).map Grid.toRows)
private def box27943_12_gram19_run0 : Option (Grid 12) := box27943_12_gram19_run0Rows.map Grid.ofRows
private theorem box27943_12_gram19_run0_eq : (box27943_12_gram15_right.bind (run row27943Orientation.signs 32 0x218771a4a7638163a16282b1b261762163212130321032b992a6718492b39683a263a253763286b152b1768121b032109283816386b1b26182613261b051b03121b081638461b06150616351603163b973b861b5968585b1b781b031)) = box27943_12_gram19_run0 := by decide +kernel

private def box27943_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram19_run0.bind (run row27943Orientation.signs 14 0x218771a4a7638163a16282b1b261762163212130321032b992a67184))).map Grid.toRows)
private def box27943_12_gram19_run32 : Option (Grid 12) := box27943_12_gram19_run32Rows.map Grid.ofRows
private theorem box27943_12_gram19_run32_eq : (box27943_12_gram19_run0.bind (run row27943Orientation.signs 14 0x218771a4a7638163a16282b1b261762163212130321032b992a67184)) = box27943_12_gram19_run32 := by decide +kernel

private theorem box27943_12_gram19_run : box27943_12_gram15_right.bind (run row27943Orientation.signs 46 0x218771a4a7638163a16282b1b261762163212130321032b992a6718492b39683a263a253763286b152b1768121b032109283816386b1b26182613261b051b03121b081638461b06150616351603163b973b861b5968585b1b781b031) = box27943_12_gram19_run32 :=
  run_from_eq row27943Orientation.signs 32 14 0x218771a4a7638163a16282b1b261762163212130321032b992a6718492b39683a263a253763286b152b1768121b032109283816386b1b26182613261b051b03121b081638461b06150616351603163b973b861b5968585b1b781b031 box27943_12_gram19_run0_eq (box27943_12_gram19_run32_eq)

def box27943_12_gram19 : Tree 12 := .close 46 0x218771a4a7638163a16282b1b261762163212130321032b992a6718492b39683a263a253763286b152b1768121b032109283816386b1b26182613261b051b03121b081638461b06150616351603163b973b861b5968585b1b781b031
private theorem box27943_12_gram19_checked : box27943_12_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram19_run (by decide +kernel)

def box27943_12_gram15 : Tree 12 := .split 2 0x809398b3 1 11 (40111182684917) box27943_12_gram16 box27943_12_gram19
private theorem box27943_12_gram15_checked : box27943_12_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box27943_12_gram15_run box27943_12_gram15_left_eq box27943_12_gram15_right_eq box27943_12_gram16_checked box27943_12_gram19_checked

def box27943_12_gram9 : Tree 12 := .split 0 0x0 3 11 (-140339654262072) box27943_12_gram10 box27943_12_gram15
private theorem box27943_12_gram9_checked : box27943_12_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_12_gram9_run box27943_12_gram9_left_eq box27943_12_gram9_right_eq box27943_12_gram10_checked box27943_12_gram15_checked

private def box27943_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram8_right.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a763a5638163a362a162826176215321a2b02130321063b932a6a39571a4ba63a7638163a253a162a062763252b176815361b261b06152316031b3216021a2b02130321063b932a6ba63a253a06252b1b3615361b26152612130321063b99653a25360b1ba81b361536152613261b061b051603121b063b9a395a095a863a16381639653b3615361b06150616351603163b973b861b5968585b1b781b031))).map Grid.toRows)
private def box27943_12_gram20_run0 : Option (Grid 12) := box27943_12_gram20_run0Rows.map Grid.ofRows
private theorem box27943_12_gram20_run0_eq : (box27943_12_gram8_right.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a763a5638163a362a162826176215321a2b02130321063b932a6a39571a4ba63a7638163a253a162a062763252b176815361b261b06152316031b3216021a2b02130321063b932a6ba63a253a06252b1b3615361b26152612130321063b99653a25360b1ba81b361536152613261b061b051603121b063b9a395a095a863a16381639653b3615361b06150616351603163b973b861b5968585b1b781b031)) = box27943_12_gram20_run0 := by decide +kernel

private def box27943_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram20_run0.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a763a5638163a362a162826176215321a2b02130321063b932a6a39571a4ba63a7638163a253a162a062763252b176815361b261b06152316031b3216021a2b02130321063b932a6ba63a253a06252b1b3615361b26152612130321063b9))).map Grid.toRows)
private def box27943_12_gram20_run32 : Option (Grid 12) := box27943_12_gram20_run32Rows.map Grid.ofRows
private theorem box27943_12_gram20_run32_eq : (box27943_12_gram20_run0.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a763a5638163a362a162826176215321a2b02130321063b932a6a39571a4ba63a7638163a253a162a062763252b176815361b261b06152316031b3216021a2b02130321063b932a6ba63a253a06252b1b3615361b26152612130321063b9)) = box27943_12_gram20_run32 := by decide +kernel

private def box27943_12_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram20_run32.bind (run row27943Orientation.signs 20 0x3210218732a6a39571a4a763a5638163a362a162826176215321a2b02130321063b932a6a39571a4))).map Grid.toRows)
private def box27943_12_gram20_run64 : Option (Grid 12) := box27943_12_gram20_run64Rows.map Grid.ofRows
private theorem box27943_12_gram20_run64_eq : (box27943_12_gram20_run32.bind (run row27943Orientation.signs 20 0x3210218732a6a39571a4a763a5638163a362a162826176215321a2b02130321063b932a6a39571a4)) = box27943_12_gram20_run64 := by decide +kernel

private theorem box27943_12_gram20_run : box27943_12_gram8_right.bind (run row27943Orientation.signs 84 0x3210218732a6a39571a4a763a5638163a362a162826176215321a2b02130321063b932a6a39571a4ba63a7638163a253a162a062763252b176815361b261b06152316031b3216021a2b02130321063b932a6ba63a253a06252b1b3615361b26152612130321063b99653a25360b1ba81b361536152613261b061b051603121b063b9a395a095a863a16381639653b3615361b06150616351603163b973b861b5968585b1b781b031) = box27943_12_gram20_run64 :=
  run_from_eq row27943Orientation.signs 32 52 0x3210218732a6a39571a4a763a5638163a362a162826176215321a2b02130321063b932a6a39571a4ba63a7638163a253a162a062763252b176815361b261b06152316031b3216021a2b02130321063b932a6ba63a253a06252b1b3615361b26152612130321063b99653a25360b1ba81b361536152613261b061b051603121b063b9a395a095a863a16381639653b3615361b06150616351603163b973b861b5968585b1b781b031 box27943_12_gram20_run0_eq (run_from_eq row27943Orientation.signs 32 20 0x3210218732a6a39571a4a763a5638163a362a162826176215321a2b02130321063b932a6a39571a4ba63a7638163a253a162a062763252b176815361b261b06152316031b3216021a2b02130321063b932a6ba63a253a06252b1b3615361b26152612130321063b9 box27943_12_gram20_run32_eq (box27943_12_gram20_run64_eq))

def box27943_12_gram20 : Tree 12 := .close 84 0x3210218732a6a39571a4a763a5638163a362a162826176215321a2b02130321063b932a6a39571a4ba63a7638163a253a162a062763252b176815361b261b06152316031b3216021a2b02130321063b932a6ba63a253a06252b1b3615361b26152612130321063b99653a25360b1ba81b361536152613261b061b051603121b063b9a395a095a863a16381639653b3615361b06150616351603163b973b861b5968585b1b781b031
private theorem box27943_12_gram20_checked : box27943_12_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram20_run (by decide +kernel)

def box27943_12_gram8 : Tree 12 := .split 4 0xa895a89373b898b3 1 11 (53634203885376) box27943_12_gram9 box27943_12_gram20
private theorem box27943_12_gram8_checked : box27943_12_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_12_gram8_run box27943_12_gram8_left_eq box27943_12_gram8_right_eq box27943_12_gram9_checked box27943_12_gram20_checked

def box27943_12_gram2 : Tree 12 := .split 1 0x85b1 3 11 (-163089952817595) box27943_12_gram3 box27943_12_gram8
private theorem box27943_12_gram2_checked : box27943_12_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_12_gram2_run box27943_12_gram2_left_eq box27943_12_gram2_right_eq box27943_12_gram3_checked box27943_12_gram8_checked

private def box27943_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram1_right.bind (run row27943Orientation.signs 7 0x63b9968363b1b38181b561b598b1))).map Grid.toRows)
private def box27943_12_gram21_run0 : Option (Grid 12) := box27943_12_gram21_run0Rows.map Grid.ofRows
private theorem box27943_12_gram21_run0_eq : (box27943_12_gram1_right.bind (run row27943Orientation.signs 7 0x63b9968363b1b38181b561b598b1)) = box27943_12_gram21_run0 := by decide +kernel

private theorem box27943_12_gram21_run : box27943_12_gram1_right.bind (run row27943Orientation.signs 7 0x63b9968363b1b38181b561b598b1) = box27943_12_gram21_run0 :=
  box27943_12_gram21_run0_eq

def box27943_12_gram21 : Tree 12 := .close 7 0x63b9968363b1b38181b561b598b1
private theorem box27943_12_gram21_checked : box27943_12_gram21.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram21_run (by decide +kernel)

def box27943_12_gram1 : Tree 12 := .split 6 0xa031b1a3a15363a9a395a3b9 1 11 (80680246286295) box27943_12_gram2 box27943_12_gram21
private theorem box27943_12_gram1_checked : box27943_12_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_12_gram1_run box27943_12_gram1_left_eq box27943_12_gram1_right_eq box27943_12_gram2_checked box27943_12_gram21_checked

private def box27943_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093))).map Grid.toRows)
private def box27943_12_gram22_run0 : Option (Grid 12) := box27943_12_gram22_run0Rows.map Grid.ofRows
private theorem box27943_12_gram22_run0_eq : (box27943_12_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093)) = box27943_12_gram22_run0 := by decide +kernel

private theorem box27943_12_gram22_run : box27943_12_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093) = box27943_12_gram22_run0 :=
  box27943_12_gram22_run0_eq

private def box27943_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram22_run0 0 0 1 11 (85227699919697) false).map Grid.toRows)
private def box27943_12_gram22_left : Option (Grid 12) := box27943_12_gram22_leftRows.map Grid.ofRows
private theorem box27943_12_gram22_left_eq : splitChild? row27943Orientation.signs box27943_12_gram22_run0 0 0 1 11 (85227699919697) false = box27943_12_gram22_left := by decide +kernel

private def box27943_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram22_run0 0 0 1 11 (85227699919697) true).map Grid.toRows)
private def box27943_12_gram22_right : Option (Grid 12) := box27943_12_gram22_rightRows.map Grid.ofRows
private theorem box27943_12_gram22_right_eq : splitChild? row27943Orientation.signs box27943_12_gram22_run0 0 0 1 11 (85227699919697) true = box27943_12_gram22_right := by decide +kernel

private def box27943_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram22_left.bind (run row27943Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27943_12_gram23_run0 : Option (Grid 12) := box27943_12_gram23_run0Rows.map Grid.ofRows
private theorem box27943_12_gram23_run0_eq : (box27943_12_gram22_left.bind (run row27943Orientation.signs 1 0xb051)) = box27943_12_gram23_run0 := by decide +kernel

private theorem box27943_12_gram23_run : box27943_12_gram22_left.bind (run row27943Orientation.signs 1 0xb051) = box27943_12_gram23_run0 :=
  box27943_12_gram23_run0_eq

private def box27943_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram23_run0 0 0 3 11 (-72088758595504) false).map Grid.toRows)
private def box27943_12_gram23_left : Option (Grid 12) := box27943_12_gram23_leftRows.map Grid.ofRows
private theorem box27943_12_gram23_left_eq : splitChild? row27943Orientation.signs box27943_12_gram23_run0 0 0 3 11 (-72088758595504) false = box27943_12_gram23_left := by decide +kernel

private def box27943_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram23_run0 0 0 3 11 (-72088758595504) true).map Grid.toRows)
private def box27943_12_gram23_right : Option (Grid 12) := box27943_12_gram23_rightRows.map Grid.ofRows
private theorem box27943_12_gram23_right_eq : splitChild? row27943Orientation.signs box27943_12_gram23_run0 0 0 3 11 (-72088758595504) true = box27943_12_gram23_right := by decide +kernel

private def box27943_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram23_left.bind (run row27943Orientation.signs 2 0x859398b3))).map Grid.toRows)
private def box27943_12_gram24_run0 : Option (Grid 12) := box27943_12_gram24_run0Rows.map Grid.ofRows
private theorem box27943_12_gram24_run0_eq : (box27943_12_gram23_left.bind (run row27943Orientation.signs 2 0x859398b3)) = box27943_12_gram24_run0 := by decide +kernel

private theorem box27943_12_gram24_run : box27943_12_gram23_left.bind (run row27943Orientation.signs 2 0x859398b3) = box27943_12_gram24_run0 :=
  box27943_12_gram24_run0_eq

private def box27943_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram24_run0 0 0 1 11 (55907930702077) false).map Grid.toRows)
private def box27943_12_gram24_left : Option (Grid 12) := box27943_12_gram24_leftRows.map Grid.ofRows
private theorem box27943_12_gram24_left_eq : splitChild? row27943Orientation.signs box27943_12_gram24_run0 0 0 1 11 (55907930702077) false = box27943_12_gram24_left := by decide +kernel

private def box27943_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram24_run0 0 0 1 11 (55907930702077) true).map Grid.toRows)
private def box27943_12_gram24_right : Option (Grid 12) := box27943_12_gram24_rightRows.map Grid.ofRows
private theorem box27943_12_gram24_right_eq : splitChild? row27943Orientation.signs box27943_12_gram24_run0 0 0 1 11 (55907930702077) true = box27943_12_gram24_right := by decide +kernel

private def box27943_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram24_left.bind (run row27943Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27943_12_gram25_run0 : Option (Grid 12) := box27943_12_gram25_run0Rows.map Grid.ofRows
private theorem box27943_12_gram25_run0_eq : (box27943_12_gram24_left.bind (run row27943Orientation.signs 1 0xb051)) = box27943_12_gram25_run0 := by decide +kernel

private theorem box27943_12_gram25_run : box27943_12_gram24_left.bind (run row27943Orientation.signs 1 0xb051) = box27943_12_gram25_run0 :=
  box27943_12_gram25_run0_eq

private def box27943_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram25_run0 0 0 3 11 (-94839057151027) false).map Grid.toRows)
private def box27943_12_gram25_left : Option (Grid 12) := box27943_12_gram25_leftRows.map Grid.ofRows
private theorem box27943_12_gram25_left_eq : splitChild? row27943Orientation.signs box27943_12_gram25_run0 0 0 3 11 (-94839057151027) false = box27943_12_gram25_left := by decide +kernel

private def box27943_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram25_run0 0 0 3 11 (-94839057151027) true).map Grid.toRows)
private def box27943_12_gram25_right : Option (Grid 12) := box27943_12_gram25_rightRows.map Grid.ofRows
private theorem box27943_12_gram25_right_eq : splitChild? row27943Orientation.signs box27943_12_gram25_run0 0 0 3 11 (-94839057151027) true = box27943_12_gram25_right := by decide +kernel

private theorem box27943_12_gram26_run : box27943_12_gram25_left.bind (run row27943Orientation.signs 0 0x0) = box27943_12_gram25_left :=
  run_from_zero row27943Orientation.signs 0 box27943_12_gram25_left

private def box27943_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram25_left 0 0 1 11 (41248046093267) false).map Grid.toRows)
private def box27943_12_gram26_left : Option (Grid 12) := box27943_12_gram26_leftRows.map Grid.ofRows
private theorem box27943_12_gram26_left_eq : splitChild? row27943Orientation.signs box27943_12_gram25_left 0 0 1 11 (41248046093267) false = box27943_12_gram26_left := by decide +kernel

private def box27943_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_12_gram25_left 0 0 1 11 (41248046093267) true).map Grid.toRows)
private def box27943_12_gram26_right : Option (Grid 12) := box27943_12_gram26_rightRows.map Grid.ofRows
private theorem box27943_12_gram26_right_eq : splitChild? row27943Orientation.signs box27943_12_gram25_left 0 0 1 11 (41248046093267) true = box27943_12_gram26_right := by decide +kernel

private def box27943_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram26_left.bind (run row27943Orientation.signs 18 0xb062b03232b1b261b231b32132102130321032b160b16081b26121b061b580b1b051b031))).map Grid.toRows)
private def box27943_12_gram27_run0 : Option (Grid 12) := box27943_12_gram27_run0Rows.map Grid.ofRows
private theorem box27943_12_gram27_run0_eq : (box27943_12_gram26_left.bind (run row27943Orientation.signs 18 0xb062b03232b1b261b231b32132102130321032b160b16081b26121b061b580b1b051b031)) = box27943_12_gram27_run0 := by decide +kernel

private theorem box27943_12_gram27_run : box27943_12_gram26_left.bind (run row27943Orientation.signs 18 0xb062b03232b1b261b231b32132102130321032b160b16081b26121b061b580b1b051b031) = box27943_12_gram27_run0 :=
  box27943_12_gram27_run0_eq

def box27943_12_gram27 : Tree 12 := .close 18 0xb062b03232b1b261b231b32132102130321032b160b16081b26121b061b580b1b051b031
private theorem box27943_12_gram27_checked : box27943_12_gram27.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27943_12_gram27_run (by decide +kernel)

private def box27943_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram26_right.bind (run row27943Orientation.signs 10 0x53b663b5635163b953b861b596858593985385b1))).map Grid.toRows)
private def box27943_12_gram28_run0 : Option (Grid 12) := box27943_12_gram28_run0Rows.map Grid.ofRows
private theorem box27943_12_gram28_run0_eq : (box27943_12_gram26_right.bind (run row27943Orientation.signs 10 0x53b663b5635163b953b861b596858593985385b1)) = box27943_12_gram28_run0 := by decide +kernel

private theorem box27943_12_gram28_run : box27943_12_gram26_right.bind (run row27943Orientation.signs 10 0x53b663b5635163b953b861b596858593985385b1) = box27943_12_gram28_run0 :=
  box27943_12_gram28_run0_eq

def box27943_12_gram28 : Tree 12 := .close 10 0x53b663b5635163b953b861b596858593985385b1
private theorem box27943_12_gram28_checked : box27943_12_gram28.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram28_run (by decide +kernel)

def box27943_12_gram26 : Tree 12 := .split 0 0x0 1 11 (41248046093267) box27943_12_gram27 box27943_12_gram28
private theorem box27943_12_gram26_checked : box27943_12_gram26.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27943_12_gram26_run box27943_12_gram26_left_eq box27943_12_gram26_right_eq box27943_12_gram27_checked box27943_12_gram28_checked

private def box27943_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram25_right.bind (run row27943Orientation.signs 10 0x63b56320321063b860b521b360b232b150b1b031))).map Grid.toRows)
private def box27943_12_gram29_run0 : Option (Grid 12) := box27943_12_gram29_run0Rows.map Grid.ofRows
private theorem box27943_12_gram29_run0_eq : (box27943_12_gram25_right.bind (run row27943Orientation.signs 10 0x63b56320321063b860b521b360b232b150b1b031)) = box27943_12_gram29_run0 := by decide +kernel

private theorem box27943_12_gram29_run : box27943_12_gram25_right.bind (run row27943Orientation.signs 10 0x63b56320321063b860b521b360b232b150b1b031) = box27943_12_gram29_run0 :=
  box27943_12_gram29_run0_eq

def box27943_12_gram29 : Tree 12 := .close 10 0x63b56320321063b860b521b360b232b150b1b031
private theorem box27943_12_gram29_checked : box27943_12_gram29.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram29_run (by decide +kernel)

def box27943_12_gram25 : Tree 12 := .split 1 0xb051 3 11 (-94839057151027) box27943_12_gram26 box27943_12_gram29
private theorem box27943_12_gram25_checked : box27943_12_gram25.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27943_12_gram25_run box27943_12_gram25_left_eq box27943_12_gram25_right_eq box27943_12_gram26_checked box27943_12_gram29_checked

private def box27943_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram24_right.bind (run row27943Orientation.signs 9 0x53b663b5b365635163b961b59685985385b1))).map Grid.toRows)
private def box27943_12_gram30_run0 : Option (Grid 12) := box27943_12_gram30_run0Rows.map Grid.ofRows
private theorem box27943_12_gram30_run0_eq : (box27943_12_gram24_right.bind (run row27943Orientation.signs 9 0x53b663b5b365635163b961b59685985385b1)) = box27943_12_gram30_run0 := by decide +kernel

private theorem box27943_12_gram30_run : box27943_12_gram24_right.bind (run row27943Orientation.signs 9 0x53b663b5b365635163b961b59685985385b1) = box27943_12_gram30_run0 :=
  box27943_12_gram30_run0_eq

def box27943_12_gram30 : Tree 12 := .close 9 0x53b663b5b365635163b961b59685985385b1
private theorem box27943_12_gram30_checked : box27943_12_gram30.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram30_run (by decide +kernel)

def box27943_12_gram24 : Tree 12 := .split 2 0x859398b3 1 11 (55907930702077) box27943_12_gram25 box27943_12_gram30
private theorem box27943_12_gram24_checked : box27943_12_gram24.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box27943_12_gram24_run box27943_12_gram24_left_eq box27943_12_gram24_right_eq box27943_12_gram25_checked box27943_12_gram30_checked

private def box27943_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram23_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093))).map Grid.toRows)
private def box27943_12_gram31_run0 : Option (Grid 12) := box27943_12_gram31_run0Rows.map Grid.ofRows
private theorem box27943_12_gram31_run0_eq : (box27943_12_gram23_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093)) = box27943_12_gram31_run0 := by decide +kernel

private theorem box27943_12_gram31_run : box27943_12_gram23_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093) = box27943_12_gram31_run0 :=
  box27943_12_gram31_run0_eq

def box27943_12_gram31 : Tree 12 := .close 8 0x632063b560b232b1b03121b063b8b093
private theorem box27943_12_gram31_checked : box27943_12_gram31.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram31_run (by decide +kernel)

def box27943_12_gram23 : Tree 12 := .split 1 0xb051 3 11 (-72088758595504) box27943_12_gram24 box27943_12_gram31
private theorem box27943_12_gram23_checked : box27943_12_gram23.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box27943_12_gram23_run box27943_12_gram23_left_eq box27943_12_gram23_right_eq box27943_12_gram24_checked box27943_12_gram31_checked

private def box27943_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_12_gram22_right.bind (run row27943Orientation.signs 11 0xb851853185b681b5b16586b185b1853181b561b5b185))).map Grid.toRows)
private def box27943_12_gram32_run0 : Option (Grid 12) := box27943_12_gram32_run0Rows.map Grid.ofRows
private theorem box27943_12_gram32_run0_eq : (box27943_12_gram22_right.bind (run row27943Orientation.signs 11 0xb851853185b681b5b16586b185b1853181b561b5b185)) = box27943_12_gram32_run0 := by decide +kernel

private theorem box27943_12_gram32_run : box27943_12_gram22_right.bind (run row27943Orientation.signs 11 0xb851853185b681b5b16586b185b1853181b561b5b185) = box27943_12_gram32_run0 :=
  box27943_12_gram32_run0_eq

def box27943_12_gram32 : Tree 12 := .close 11 0xb851853185b681b5b16586b185b1853181b561b5b185
private theorem box27943_12_gram32_checked : box27943_12_gram32.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box27943_12_gram32_run (by decide +kernel)

def box27943_12_gram22 : Tree 12 := .split 3 0x859398b3b093 1 11 (85227699919697) box27943_12_gram23 box27943_12_gram32
private theorem box27943_12_gram22_checked : box27943_12_gram22.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_12_gram22_run box27943_12_gram22_left_eq box27943_12_gram22_right_eq box27943_12_gram23_checked box27943_12_gram32_checked

def box27943_12_gram0 : Tree 12 := .split 6 0x21303210213032102130b781 3 11 (-117589355706549) box27943_12_gram1 box27943_12_gram22
private theorem box27943_12_gram0_checked : box27943_12_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_12_start = true :=
  Tree.checkToFrom_split_eq box27943_12_gram0_run box27943_12_gram0_left_eq box27943_12_gram0_right_eq box27943_12_gram1_checked box27943_12_gram22_checked

def box27943_12 : CoherenceTree 12 := .box box27943_12_gram0

theorem box27943_12_checked : box27943_12.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27943_12_gram0)
    box27943_12_start_eq box27943_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
