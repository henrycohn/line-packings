module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27943_11_start : Option (Grid 12) := box27943_11_startRows.map Grid.ofRows
private theorem box27943_11_start_eq : (some (angleStart row27943Pattern row27943Cuts (207851678114774, 208221114021707))) = box27943_11_start := by decide +kernel

private def box27943_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_start.bind (run row27943Orientation.signs 6 0x321021303210b78121303210))).map Grid.toRows)
private def box27943_11_gram0_run0 : Option (Grid 12) := box27943_11_gram0_run0Rows.map Grid.ofRows
private theorem box27943_11_gram0_run0_eq : (box27943_11_start.bind (run row27943Orientation.signs 6 0x321021303210b78121303210)) = box27943_11_gram0_run0 := by decide +kernel

private theorem box27943_11_gram0_run : box27943_11_start.bind (run row27943Orientation.signs 6 0x321021303210b78121303210) = box27943_11_gram0_run0 :=
  box27943_11_gram0_run0_eq

private def box27943_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram0_run0 0 0 3 11 (-116858542213403) false).map Grid.toRows)
private def box27943_11_gram0_left : Option (Grid 12) := box27943_11_gram0_leftRows.map Grid.ofRows
private theorem box27943_11_gram0_left_eq : splitChild? row27943Orientation.signs box27943_11_gram0_run0 0 0 3 11 (-116858542213403) false = box27943_11_gram0_left := by decide +kernel

private def box27943_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram0_run0 0 0 3 11 (-116858542213403) true).map Grid.toRows)
private def box27943_11_gram0_right : Option (Grid 12) := box27943_11_gram0_rightRows.map Grid.ofRows
private theorem box27943_11_gram0_right_eq : splitChild? row27943Orientation.signs box27943_11_gram0_run0 0 0 3 11 (-116858542213403) true = box27943_11_gram0_right := by decide +kernel

private def box27943_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram0_left.bind (run row27943Orientation.signs 4 0xb1a3a153a395a3b9))).map Grid.toRows)
private def box27943_11_gram1_run0 : Option (Grid 12) := box27943_11_gram1_run0Rows.map Grid.ofRows
private theorem box27943_11_gram1_run0_eq : (box27943_11_gram0_left.bind (run row27943Orientation.signs 4 0xb1a3a153a395a3b9)) = box27943_11_gram1_run0 := by decide +kernel

private theorem box27943_11_gram1_run : box27943_11_gram0_left.bind (run row27943Orientation.signs 4 0xb1a3a153a395a3b9) = box27943_11_gram1_run0 :=
  box27943_11_gram1_run0_eq

private def box27943_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram1_run0 0 0 1 11 (79664267260643) false).map Grid.toRows)
private def box27943_11_gram1_left : Option (Grid 12) := box27943_11_gram1_leftRows.map Grid.ofRows
private theorem box27943_11_gram1_left_eq : splitChild? row27943Orientation.signs box27943_11_gram1_run0 0 0 1 11 (79664267260643) false = box27943_11_gram1_left := by decide +kernel

private def box27943_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram1_run0 0 0 1 11 (79664267260643) true).map Grid.toRows)
private def box27943_11_gram1_right : Option (Grid 12) := box27943_11_gram1_rightRows.map Grid.ofRows
private theorem box27943_11_gram1_right_eq : splitChild? row27943Orientation.signs box27943_11_gram1_run0 0 0 1 11 (79664267260643) true = box27943_11_gram1_right := by decide +kernel

private def box27943_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram1_left.bind (run row27943Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box27943_11_gram2_run0 : Option (Grid 12) := box27943_11_gram2_run0Rows.map Grid.ofRows
private theorem box27943_11_gram2_run0_eq : (box27943_11_gram1_left.bind (run row27943Orientation.signs 1 0x85b1)) = box27943_11_gram2_run0 := by decide +kernel

private theorem box27943_11_gram2_run : box27943_11_gram1_left.bind (run row27943Orientation.signs 1 0x85b1) = box27943_11_gram2_run0 :=
  box27943_11_gram2_run0_eq

private def box27943_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram2_run0 0 0 3 11 (-162539828117555) false).map Grid.toRows)
private def box27943_11_gram2_left : Option (Grid 12) := box27943_11_gram2_leftRows.map Grid.ofRows
private theorem box27943_11_gram2_left_eq : splitChild? row27943Orientation.signs box27943_11_gram2_run0 0 0 3 11 (-162539828117555) false = box27943_11_gram2_left := by decide +kernel

private def box27943_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram2_run0 0 0 3 11 (-162539828117555) true).map Grid.toRows)
private def box27943_11_gram2_right : Option (Grid 12) := box27943_11_gram2_rightRows.map Grid.ofRows
private theorem box27943_11_gram2_right_eq : splitChild? row27943Orientation.signs box27943_11_gram2_run0 0 0 3 11 (-162539828117555) true = box27943_11_gram2_right := by decide +kernel

private theorem box27943_11_gram3_run : box27943_11_gram2_left.bind (run row27943Orientation.signs 0 0x0) = box27943_11_gram2_left :=
  run_from_zero row27943Orientation.signs 0 box27943_11_gram2_left

private def box27943_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram2_left 0 0 3 11 (-185380471069631) false).map Grid.toRows)
private def box27943_11_gram3_left : Option (Grid 12) := box27943_11_gram3_leftRows.map Grid.ofRows
private theorem box27943_11_gram3_left_eq : splitChild? row27943Orientation.signs box27943_11_gram2_left 0 0 3 11 (-185380471069631) false = box27943_11_gram3_left := by decide +kernel

private def box27943_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram2_left 0 0 3 11 (-185380471069631) true).map Grid.toRows)
private def box27943_11_gram3_right : Option (Grid 12) := box27943_11_gram3_rightRows.map Grid.ofRows
private theorem box27943_11_gram3_right_eq : splitChild? row27943Orientation.signs box27943_11_gram2_left 0 0 3 11 (-185380471069631) true = box27943_11_gram3_right := by decide +kernel

private def box27943_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram3_left.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_11_gram4_run0 : Option (Grid 12) := box27943_11_gram4_run0Rows.map Grid.ofRows
private theorem box27943_11_gram4_run0_eq : (box27943_11_gram3_left.bind (run row27943Orientation.signs 1 0xb031)) = box27943_11_gram4_run0 := by decide +kernel

private theorem box27943_11_gram4_run : box27943_11_gram3_left.bind (run row27943Orientation.signs 1 0xb031) = box27943_11_gram4_run0 :=
  box27943_11_gram4_run0_eq

def box27943_11_gram4 : Tree 12 := .close 1 0xb031
private theorem box27943_11_gram4_checked : box27943_11_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27943_11_gram4_run (by decide +kernel)

private def box27943_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram3_right.bind (run row27943Orientation.signs 10 0x63b9968161b5b183b08380918193918398b391b3))).map Grid.toRows)
private def box27943_11_gram5_run0 : Option (Grid 12) := box27943_11_gram5_run0Rows.map Grid.ofRows
private theorem box27943_11_gram5_run0_eq : (box27943_11_gram3_right.bind (run row27943Orientation.signs 10 0x63b9968161b5b183b08380918193918398b391b3)) = box27943_11_gram5_run0 := by decide +kernel

private theorem box27943_11_gram5_run : box27943_11_gram3_right.bind (run row27943Orientation.signs 10 0x63b9968161b5b183b08380918193918398b391b3) = box27943_11_gram5_run0 :=
  box27943_11_gram5_run0_eq

private def box27943_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram5_run0 0 0 1 11 (44956365320312) false).map Grid.toRows)
private def box27943_11_gram5_left : Option (Grid 12) := box27943_11_gram5_leftRows.map Grid.ofRows
private theorem box27943_11_gram5_left_eq : splitChild? row27943Orientation.signs box27943_11_gram5_run0 0 0 1 11 (44956365320312) false = box27943_11_gram5_left := by decide +kernel

private def box27943_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram5_run0 0 0 1 11 (44956365320312) true).map Grid.toRows)
private def box27943_11_gram5_right : Option (Grid 12) := box27943_11_gram5_rightRows.map Grid.ofRows
private theorem box27943_11_gram5_right_eq : splitChild? row27943Orientation.signs box27943_11_gram5_run0 0 0 1 11 (44956365320312) true = box27943_11_gram5_right := by decide +kernel

private def box27943_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram5_left.bind (run row27943Orientation.signs 22 0x5321213032b992a652a3a25396b192b132b196819281213092a632a661b5a395a25363b153b152b132b121b0))).map Grid.toRows)
private def box27943_11_gram6_run0 : Option (Grid 12) := box27943_11_gram6_run0Rows.map Grid.ofRows
private theorem box27943_11_gram6_run0_eq : (box27943_11_gram5_left.bind (run row27943Orientation.signs 22 0x5321213032b992a652a3a25396b192b132b196819281213092a632a661b5a395a25363b153b152b132b121b0)) = box27943_11_gram6_run0 := by decide +kernel

private theorem box27943_11_gram6_run : box27943_11_gram5_left.bind (run row27943Orientation.signs 22 0x5321213032b992a652a3a25396b192b132b196819281213092a632a661b5a395a25363b153b152b132b121b0) = box27943_11_gram6_run0 :=
  box27943_11_gram6_run0_eq

def box27943_11_gram6 : Tree 12 := .close 22 0x5321213032b992a652a3a25396b192b132b196819281213092a632a661b5a395a25363b153b152b132b121b0
private theorem box27943_11_gram6_checked : box27943_11_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27943_11_gram6_run (by decide +kernel)

private def box27943_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram5_right.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_11_gram7_run0 : Option (Grid 12) := box27943_11_gram7_run0Rows.map Grid.ofRows
private theorem box27943_11_gram7_run0_eq : (box27943_11_gram5_right.bind (run row27943Orientation.signs 1 0xb031)) = box27943_11_gram7_run0 := by decide +kernel

private theorem box27943_11_gram7_run : box27943_11_gram5_right.bind (run row27943Orientation.signs 1 0xb031) = box27943_11_gram7_run0 :=
  box27943_11_gram7_run0_eq

def box27943_11_gram7 : Tree 12 := .close 1 0xb031
private theorem box27943_11_gram7_checked : box27943_11_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27943_11_gram7_run (by decide +kernel)

def box27943_11_gram5 : Tree 12 := .split 10 0x63b9968161b5b183b08380918193918398b391b3 1 11 (44956365320312) box27943_11_gram6 box27943_11_gram7
private theorem box27943_11_gram5_checked : box27943_11_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27943_11_gram5_run box27943_11_gram5_left_eq box27943_11_gram5_right_eq box27943_11_gram6_checked box27943_11_gram7_checked

def box27943_11_gram3 : Tree 12 := .split 0 0x0 3 11 (-185380471069631) box27943_11_gram4 box27943_11_gram5
private theorem box27943_11_gram3_checked : box27943_11_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_11_gram3_run box27943_11_gram3_left_eq box27943_11_gram3_right_eq box27943_11_gram4_checked box27943_11_gram5_checked

private def box27943_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram2_right.bind (run row27943Orientation.signs 4 0xa895a89373b898b3))).map Grid.toRows)
private def box27943_11_gram8_run0 : Option (Grid 12) := box27943_11_gram8_run0Rows.map Grid.ofRows
private theorem box27943_11_gram8_run0_eq : (box27943_11_gram2_right.bind (run row27943Orientation.signs 4 0xa895a89373b898b3)) = box27943_11_gram8_run0 := by decide +kernel

private theorem box27943_11_gram8_run : box27943_11_gram2_right.bind (run row27943Orientation.signs 4 0xa895a89373b898b3) = box27943_11_gram8_run0 :=
  box27943_11_gram8_run0_eq

private def box27943_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram8_run0 0 0 1 11 (52580118832870) false).map Grid.toRows)
private def box27943_11_gram8_left : Option (Grid 12) := box27943_11_gram8_leftRows.map Grid.ofRows
private theorem box27943_11_gram8_left_eq : splitChild? row27943Orientation.signs box27943_11_gram8_run0 0 0 1 11 (52580118832870) false = box27943_11_gram8_left := by decide +kernel

private def box27943_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram8_run0 0 0 1 11 (52580118832870) true).map Grid.toRows)
private def box27943_11_gram8_right : Option (Grid 12) := box27943_11_gram8_rightRows.map Grid.ofRows
private theorem box27943_11_gram8_right_eq : splitChild? row27943Orientation.signs box27943_11_gram8_run0 0 0 1 11 (52580118832870) true = box27943_11_gram8_right := by decide +kernel

private def box27943_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1))).map Grid.toRows)
private def box27943_11_gram9_run0 : Option (Grid 12) := box27943_11_gram9_run0Rows.map Grid.ofRows
private theorem box27943_11_gram9_run0_eq : (box27943_11_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1)) = box27943_11_gram9_run0 := by decide +kernel

private theorem box27943_11_gram9_run : box27943_11_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1) = box27943_11_gram9_run0 :=
  box27943_11_gram9_run0_eq

private def box27943_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram9_run0 0 0 3 11 (-139699185165479) false).map Grid.toRows)
private def box27943_11_gram9_left : Option (Grid 12) := box27943_11_gram9_leftRows.map Grid.ofRows
private theorem box27943_11_gram9_left_eq : splitChild? row27943Orientation.signs box27943_11_gram9_run0 0 0 3 11 (-139699185165479) false = box27943_11_gram9_left := by decide +kernel

private def box27943_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram9_run0 0 0 3 11 (-139699185165479) true).map Grid.toRows)
private def box27943_11_gram9_right : Option (Grid 12) := box27943_11_gram9_rightRows.map Grid.ofRows
private theorem box27943_11_gram9_right_eq : splitChild? row27943Orientation.signs box27943_11_gram9_run0 0 0 3 11 (-139699185165479) true = box27943_11_gram9_right := by decide +kernel

private def box27943_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram9_left.bind (run row27943Orientation.signs 8 0xa253321021b0b083809385b973b898b3))).map Grid.toRows)
private def box27943_11_gram10_run0 : Option (Grid 12) := box27943_11_gram10_run0Rows.map Grid.ofRows
private theorem box27943_11_gram10_run0_eq : (box27943_11_gram9_left.bind (run row27943Orientation.signs 8 0xa253321021b0b083809385b973b898b3)) = box27943_11_gram10_run0 := by decide +kernel

private theorem box27943_11_gram10_run : box27943_11_gram9_left.bind (run row27943Orientation.signs 8 0xa253321021b0b083809385b973b898b3) = box27943_11_gram10_run0 :=
  box27943_11_gram10_run0_eq

private def box27943_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram10_run0 0 0 1 11 (39038044618984) false).map Grid.toRows)
private def box27943_11_gram10_left : Option (Grid 12) := box27943_11_gram10_leftRows.map Grid.ofRows
private theorem box27943_11_gram10_left_eq : splitChild? row27943Orientation.signs box27943_11_gram10_run0 0 0 1 11 (39038044618984) false = box27943_11_gram10_left := by decide +kernel

private def box27943_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram10_run0 0 0 1 11 (39038044618984) true).map Grid.toRows)
private def box27943_11_gram10_right : Option (Grid 12) := box27943_11_gram10_rightRows.map Grid.ofRows
private theorem box27943_11_gram10_right_eq : splitChild? row27943Orientation.signs box27943_11_gram10_run0 0 0 1 11 (39038044618984) true = box27943_11_gram10_right := by decide +kernel

private def box27943_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram10_left.bind (run row27943Orientation.signs 32 0x73212130321032b973b892a571a4a763a263a1b27132b2615231b721762173216321ba9021306320321032b952a973b892a571a4a763a263a1b2a0627632713252b1b781b26192316321ba902130321032b992a5a395ba93a26391b2a362a0627132b03252b1532160212130321032b992a592b3a263a25352b1b2612130321032b992b02130321032b992a692b39283b083a25352b180b1b2612130321032b992a69283b083a25382b152b180b12130321032a6b083a25352b180b121b03210b08363b180b1768121b063b961b59685b08385b180b1b031))).map Grid.toRows)
private def box27943_11_gram11_run0 : Option (Grid 12) := box27943_11_gram11_run0Rows.map Grid.ofRows
private theorem box27943_11_gram11_run0_eq : (box27943_11_gram10_left.bind (run row27943Orientation.signs 32 0x73212130321032b973b892a571a4a763a263a1b27132b2615231b721762173216321ba9021306320321032b952a973b892a571a4a763a263a1b2a0627632713252b1b781b26192316321ba902130321032b992a5a395ba93a26391b2a362a0627132b03252b1532160212130321032b992a592b3a263a25352b1b2612130321032b992b02130321032b992a692b39283b083a25352b180b1b2612130321032b992a69283b083a25382b152b180b12130321032a6b083a25352b180b121b03210b08363b180b1768121b063b961b59685b08385b180b1b031)) = box27943_11_gram11_run0 := by decide +kernel

private def box27943_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram11_run0.bind (run row27943Orientation.signs 32 0x73212130321032b973b892a571a4a763a263a1b27132b2615231b721762173216321ba9021306320321032b952a973b892a571a4a763a263a1b2a0627632713252b1b781b26192316321ba902130321032b992a5a395ba93a26391b2a362a0627132b03252b1532160212130321032b992a592b3a263a25352b1b2612130321032b992b02130321032b992a692b39283b083a25352b180b1))).map Grid.toRows)
private def box27943_11_gram11_run32 : Option (Grid 12) := box27943_11_gram11_run32Rows.map Grid.ofRows
private theorem box27943_11_gram11_run32_eq : (box27943_11_gram11_run0.bind (run row27943Orientation.signs 32 0x73212130321032b973b892a571a4a763a263a1b27132b2615231b721762173216321ba9021306320321032b952a973b892a571a4a763a263a1b2a0627632713252b1b781b26192316321ba902130321032b992a5a395ba93a26391b2a362a0627132b03252b1532160212130321032b992a592b3a263a25352b1b2612130321032b992b02130321032b992a692b39283b083a25352b180b1)) = box27943_11_gram11_run32 := by decide +kernel

private def box27943_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram11_run32.bind (run row27943Orientation.signs 32 0x73212130321032b973b892a571a4a763a263a1b27132b2615231b721762173216321ba9021306320321032b952a973b892a571a4a763a263a1b2a0627632713252b1b781b26192316321ba902130321032b992a5a395ba93))).map Grid.toRows)
private def box27943_11_gram11_run64 : Option (Grid 12) := box27943_11_gram11_run64Rows.map Grid.ofRows
private theorem box27943_11_gram11_run64_eq : (box27943_11_gram11_run32.bind (run row27943Orientation.signs 32 0x73212130321032b973b892a571a4a763a263a1b27132b2615231b721762173216321ba9021306320321032b952a973b892a571a4a763a263a1b2a0627632713252b1b781b26192316321ba902130321032b992a5a395ba93)) = box27943_11_gram11_run64 := by decide +kernel

private def box27943_11_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram11_run64.bind (run row27943Orientation.signs 12 0x73212130321032b973b892a571a4a763a263a1b27132b261))).map Grid.toRows)
private def box27943_11_gram11_run96 : Option (Grid 12) := box27943_11_gram11_run96Rows.map Grid.ofRows
private theorem box27943_11_gram11_run96_eq : (box27943_11_gram11_run64.bind (run row27943Orientation.signs 12 0x73212130321032b973b892a571a4a763a263a1b27132b261)) = box27943_11_gram11_run96 := by decide +kernel

private theorem box27943_11_gram11_run : box27943_11_gram10_left.bind (run row27943Orientation.signs 108 0x73212130321032b973b892a571a4a763a263a1b27132b2615231b721762173216321ba9021306320321032b952a973b892a571a4a763a263a1b2a0627632713252b1b781b26192316321ba902130321032b992a5a395ba93a26391b2a362a0627132b03252b1532160212130321032b992a592b3a263a25352b1b2612130321032b992b02130321032b992a692b39283b083a25352b180b1b2612130321032b992a69283b083a25382b152b180b12130321032a6b083a25352b180b121b03210b08363b180b1768121b063b961b59685b08385b180b1b031) = box27943_11_gram11_run96 :=
  run_from_eq row27943Orientation.signs 32 76 0x73212130321032b973b892a571a4a763a263a1b27132b2615231b721762173216321ba9021306320321032b952a973b892a571a4a763a263a1b2a0627632713252b1b781b26192316321ba902130321032b992a5a395ba93a26391b2a362a0627132b03252b1532160212130321032b992a592b3a263a25352b1b2612130321032b992b02130321032b992a692b39283b083a25352b180b1b2612130321032b992a69283b083a25382b152b180b12130321032a6b083a25352b180b121b03210b08363b180b1768121b063b961b59685b08385b180b1b031 box27943_11_gram11_run0_eq (run_from_eq row27943Orientation.signs 32 44 0x73212130321032b973b892a571a4a763a263a1b27132b2615231b721762173216321ba9021306320321032b952a973b892a571a4a763a263a1b2a0627632713252b1b781b26192316321ba902130321032b992a5a395ba93a26391b2a362a0627132b03252b1532160212130321032b992a592b3a263a25352b1b2612130321032b992b02130321032b992a692b39283b083a25352b180b1 box27943_11_gram11_run32_eq (run_from_eq row27943Orientation.signs 32 12 0x73212130321032b973b892a571a4a763a263a1b27132b2615231b721762173216321ba9021306320321032b952a973b892a571a4a763a263a1b2a0627632713252b1b781b26192316321ba902130321032b992a5a395ba93 box27943_11_gram11_run64_eq (box27943_11_gram11_run96_eq)))

def box27943_11_gram11 : Tree 12 := .close 108 0x73212130321032b973b892a571a4a763a263a1b27132b2615231b721762173216321ba9021306320321032b952a973b892a571a4a763a263a1b2a0627632713252b1b781b26192316321ba902130321032b992a5a395ba93a26391b2a362a0627132b03252b1532160212130321032b992a592b3a263a25352b1b2612130321032b992b02130321032b992a692b39283b083a25352b180b1b2612130321032b992a69283b083a25382b152b180b12130321032a6b083a25352b180b121b03210b08363b180b1768121b063b961b59685b08385b180b1b031
private theorem box27943_11_gram11_checked : box27943_11_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27943_11_gram11_run (by decide +kernel)

private def box27943_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram10_right.bind (run row27943Orientation.signs 32 0x53a2a532a2b152b132b1b231523153212130321032b992a6a39592b39683a56386b152b132b19281b261826152613261a2b021b063b9a2b692b691b6a395a09596b3ba63a5638163a06286b163b160b1ba81b0615061a031603163b961b5a895968585b1b031))).map Grid.toRows)
private def box27943_11_gram12_run0 : Option (Grid 12) := box27943_11_gram12_run0Rows.map Grid.ofRows
private theorem box27943_11_gram12_run0_eq : (box27943_11_gram10_right.bind (run row27943Orientation.signs 32 0x53a2a532a2b152b132b1b231523153212130321032b992a6a39592b39683a56386b152b132b19281b261826152613261a2b021b063b9a2b692b691b6a395a09596b3ba63a5638163a06286b163b160b1ba81b0615061a031603163b961b5a895968585b1b031)) = box27943_11_gram12_run0 := by decide +kernel

private def box27943_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram12_run0.bind (run row27943Orientation.signs 19 0x53a2a532a2b152b132b1b231523153212130321032b992a6a39592b39683a56386b152b132b1))).map Grid.toRows)
private def box27943_11_gram12_run32 : Option (Grid 12) := box27943_11_gram12_run32Rows.map Grid.ofRows
private theorem box27943_11_gram12_run32_eq : (box27943_11_gram12_run0.bind (run row27943Orientation.signs 19 0x53a2a532a2b152b132b1b231523153212130321032b992a6a39592b39683a56386b152b132b1)) = box27943_11_gram12_run32 := by decide +kernel

private theorem box27943_11_gram12_run : box27943_11_gram10_right.bind (run row27943Orientation.signs 51 0x53a2a532a2b152b132b1b231523153212130321032b992a6a39592b39683a56386b152b132b19281b261826152613261a2b021b063b9a2b692b691b6a395a09596b3ba63a5638163a06286b163b160b1ba81b0615061a031603163b961b5a895968585b1b031) = box27943_11_gram12_run32 :=
  run_from_eq row27943Orientation.signs 32 19 0x53a2a532a2b152b132b1b231523153212130321032b992a6a39592b39683a56386b152b132b19281b261826152613261a2b021b063b9a2b692b691b6a395a09596b3ba63a5638163a06286b163b160b1ba81b0615061a031603163b961b5a895968585b1b031 box27943_11_gram12_run0_eq (box27943_11_gram12_run32_eq)

def box27943_11_gram12 : Tree 12 := .close 51 0x53a2a532a2b152b132b1b231523153212130321032b992a6a39592b39683a56386b152b132b19281b261826152613261a2b021b063b9a2b692b691b6a395a09596b3ba63a5638163a06286b163b160b1ba81b0615061a031603163b961b5a895968585b1b031
private theorem box27943_11_gram12_checked : box27943_11_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27943_11_gram12_run (by decide +kernel)

def box27943_11_gram10 : Tree 12 := .split 8 0xa253321021b0b083809385b973b898b3 1 11 (39038044618984) box27943_11_gram11 box27943_11_gram12
private theorem box27943_11_gram10_checked : box27943_11_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27943_11_gram10_run box27943_11_gram10_left_eq box27943_11_gram10_right_eq box27943_11_gram11_checked box27943_11_gram12_checked

private def box27943_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram9_right.bind (run row27943Orientation.signs 7 0xb083603163b996858593809398b3))).map Grid.toRows)
private def box27943_11_gram13_run0 : Option (Grid 12) := box27943_11_gram13_run0Rows.map Grid.ofRows
private theorem box27943_11_gram13_run0_eq : (box27943_11_gram9_right.bind (run row27943Orientation.signs 7 0xb083603163b996858593809398b3)) = box27943_11_gram13_run0 := by decide +kernel

private theorem box27943_11_gram13_run : box27943_11_gram9_right.bind (run row27943Orientation.signs 7 0xb083603163b996858593809398b3) = box27943_11_gram13_run0 :=
  box27943_11_gram13_run0_eq

private def box27943_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram13_run0 0 0 1 11 (39038044618984) false).map Grid.toRows)
private def box27943_11_gram13_left : Option (Grid 12) := box27943_11_gram13_leftRows.map Grid.ofRows
private theorem box27943_11_gram13_left_eq : splitChild? row27943Orientation.signs box27943_11_gram13_run0 0 0 1 11 (39038044618984) false = box27943_11_gram13_left := by decide +kernel

private def box27943_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram13_run0 0 0 1 11 (39038044618984) true).map Grid.toRows)
private def box27943_11_gram13_right : Option (Grid 12) := box27943_11_gram13_rightRows.map Grid.ofRows
private theorem box27943_11_gram13_right_eq : splitChild? row27943Orientation.signs box27943_11_gram13_run0 0 0 1 11 (39038044618984) true = box27943_11_gram13_right := by decide +kernel

private def box27943_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram13_left.bind (run row27943Orientation.signs 28 0xa06232104287a26386b185b182b132b1b4816481632121b08193a253321091b3928363b182b152b160b17681b461b26121b091b861b5b031))).map Grid.toRows)
private def box27943_11_gram14_run0 : Option (Grid 12) := box27943_11_gram14_run0Rows.map Grid.ofRows
private theorem box27943_11_gram14_run0_eq : (box27943_11_gram13_left.bind (run row27943Orientation.signs 28 0xa06232104287a26386b185b182b132b1b4816481632121b08193a253321091b3928363b182b152b160b17681b461b26121b091b861b5b031)) = box27943_11_gram14_run0 := by decide +kernel

private theorem box27943_11_gram14_run : box27943_11_gram13_left.bind (run row27943Orientation.signs 28 0xa06232104287a26386b185b182b132b1b4816481632121b08193a253321091b3928363b182b152b160b17681b461b26121b091b861b5b031) = box27943_11_gram14_run0 :=
  box27943_11_gram14_run0_eq

private def box27943_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram14_run0 0 0 3 11 (-128278863689441) false).map Grid.toRows)
private def box27943_11_gram14_left : Option (Grid 12) := box27943_11_gram14_leftRows.map Grid.ofRows
private theorem box27943_11_gram14_left_eq : splitChild? row27943Orientation.signs box27943_11_gram14_run0 0 0 3 11 (-128278863689441) false = box27943_11_gram14_left := by decide +kernel

private def box27943_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram14_run0 0 0 3 11 (-128278863689441) true).map Grid.toRows)
private def box27943_11_gram14_right : Option (Grid 12) := box27943_11_gram14_rightRows.map Grid.ofRows
private theorem box27943_11_gram14_right_eq : splitChild? row27943Orientation.signs box27943_11_gram14_run0 0 0 3 11 (-128278863689441) true = box27943_11_gram14_right := by decide +kernel

private def box27943_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram14_left.bind (run row27943Orientation.signs 32 0x8274847284b182b142b1b481b4a0213032b992a5ba9352638472a362a06282b142b140b1b481b4a0ba9021306320321032b9847692a5a0958193a26352638472763282b142b1b2619031502121b0632063b932b952a973b892a6968598b392b391b3b031))).map Grid.toRows)
private def box27943_11_gram15_run0 : Option (Grid 12) := box27943_11_gram15_run0Rows.map Grid.ofRows
private theorem box27943_11_gram15_run0_eq : (box27943_11_gram14_left.bind (run row27943Orientation.signs 32 0x8274847284b182b142b1b481b4a0213032b992a5ba9352638472a362a06282b142b140b1b481b4a0ba9021306320321032b9847692a5a0958193a26352638472763282b142b1b2619031502121b0632063b932b952a973b892a6968598b392b391b3b031)) = box27943_11_gram15_run0 := by decide +kernel

private def box27943_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram15_run0.bind (run row27943Orientation.signs 18 0x8274847284b182b142b1b481b4a0213032b992a5ba9352638472a362a06282b142b140b1))).map Grid.toRows)
private def box27943_11_gram15_run32 : Option (Grid 12) := box27943_11_gram15_run32Rows.map Grid.ofRows
private theorem box27943_11_gram15_run32_eq : (box27943_11_gram15_run0.bind (run row27943Orientation.signs 18 0x8274847284b182b142b1b481b4a0213032b992a5ba9352638472a362a06282b142b140b1)) = box27943_11_gram15_run32 := by decide +kernel

private theorem box27943_11_gram15_run : box27943_11_gram14_left.bind (run row27943Orientation.signs 50 0x8274847284b182b142b1b481b4a0213032b992a5ba9352638472a362a06282b142b140b1b481b4a0ba9021306320321032b9847692a5a0958193a26352638472763282b142b1b2619031502121b0632063b932b952a973b892a6968598b392b391b3b031) = box27943_11_gram15_run32 :=
  run_from_eq row27943Orientation.signs 32 18 0x8274847284b182b142b1b481b4a0213032b992a5ba9352638472a362a06282b142b140b1b481b4a0ba9021306320321032b9847692a5a0958193a26352638472763282b142b1b2619031502121b0632063b932b952a973b892a6968598b392b391b3b031 box27943_11_gram15_run0_eq (box27943_11_gram15_run32_eq)

def box27943_11_gram15 : Tree 12 := .close 50 0x8274847284b182b142b1b481b4a0213032b992a5ba9352638472a362a06282b142b140b1b481b4a0ba9021306320321032b9847692a5a0958193a26352638472763282b142b1b2619031502121b0632063b932b952a973b892a6968598b392b391b3b031
private theorem box27943_11_gram15_checked : box27943_11_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27943_11_gram15_run (by decide +kernel)

private def box27943_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram14_right.bind (run row27943Orientation.signs 22 0x218771a48193a763a1929231a1b02130632032b9738692a592b391b3ba93a2635263a362763263b132b1b031))).map Grid.toRows)
private def box27943_11_gram16_run0 : Option (Grid 12) := box27943_11_gram16_run0Rows.map Grid.ofRows
private theorem box27943_11_gram16_run0_eq : (box27943_11_gram14_right.bind (run row27943Orientation.signs 22 0x218771a48193a763a1929231a1b02130632032b9738692a592b391b3ba93a2635263a362763263b132b1b031)) = box27943_11_gram16_run0 := by decide +kernel

private theorem box27943_11_gram16_run : box27943_11_gram14_right.bind (run row27943Orientation.signs 22 0x218771a48193a763a1929231a1b02130632032b9738692a592b391b3ba93a2635263a362763263b132b1b031) = box27943_11_gram16_run0 :=
  box27943_11_gram16_run0_eq

def box27943_11_gram16 : Tree 12 := .close 22 0x218771a48193a763a1929231a1b02130632032b9738692a592b391b3ba93a2635263a362763263b132b1b031
private theorem box27943_11_gram16_checked : box27943_11_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27943_11_gram16_run (by decide +kernel)

def box27943_11_gram14 : Tree 12 := .split 28 0xa06232104287a26386b185b182b132b1b4816481632121b08193a253321091b3928363b182b152b160b17681b461b26121b091b861b5b031 3 11 (-128278863689441) box27943_11_gram15 box27943_11_gram16
private theorem box27943_11_gram14_checked : box27943_11_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box27943_11_gram14_run box27943_11_gram14_left_eq box27943_11_gram14_right_eq box27943_11_gram15_checked box27943_11_gram16_checked

private def box27943_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram13_right.bind (run row27943Orientation.signs 32 0x3210218732a671a4a7638163a162763286b182b1b261a2b021b0321032a6a095a0b2a062a2b1b261b051b031a03121b0ba63816386b1ba817681b06150616351603163b973b861b5a895968585b1b781b031))).map Grid.toRows)
private def box27943_11_gram17_run0 : Option (Grid 12) := box27943_11_gram17_run0Rows.map Grid.ofRows
private theorem box27943_11_gram17_run0_eq : (box27943_11_gram13_right.bind (run row27943Orientation.signs 32 0x3210218732a671a4a7638163a162763286b182b1b261a2b021b0321032a6a095a0b2a062a2b1b261b051b031a03121b0ba63816386b1ba817681b06150616351603163b973b861b5a895968585b1b781b031)) = box27943_11_gram17_run0 := by decide +kernel

private def box27943_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram17_run0.bind (run row27943Orientation.signs 9 0x3210218732a671a4a7638163a162763286b1))).map Grid.toRows)
private def box27943_11_gram17_run32 : Option (Grid 12) := box27943_11_gram17_run32Rows.map Grid.ofRows
private theorem box27943_11_gram17_run32_eq : (box27943_11_gram17_run0.bind (run row27943Orientation.signs 9 0x3210218732a671a4a7638163a162763286b1)) = box27943_11_gram17_run32 := by decide +kernel

private theorem box27943_11_gram17_run : box27943_11_gram13_right.bind (run row27943Orientation.signs 41 0x3210218732a671a4a7638163a162763286b182b1b261a2b021b0321032a6a095a0b2a062a2b1b261b051b031a03121b0ba63816386b1ba817681b06150616351603163b973b861b5a895968585b1b781b031) = box27943_11_gram17_run32 :=
  run_from_eq row27943Orientation.signs 32 9 0x3210218732a671a4a7638163a162763286b182b1b261a2b021b0321032a6a095a0b2a062a2b1b261b051b031a03121b0ba63816386b1ba817681b06150616351603163b973b861b5a895968585b1b781b031 box27943_11_gram17_run0_eq (box27943_11_gram17_run32_eq)

def box27943_11_gram17 : Tree 12 := .close 41 0x3210218732a671a4a7638163a162763286b182b1b261a2b021b0321032a6a095a0b2a062a2b1b261b051b031a03121b0ba63816386b1ba817681b06150616351603163b973b861b5a895968585b1b781b031
private theorem box27943_11_gram17_checked : box27943_11_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27943_11_gram17_run (by decide +kernel)

def box27943_11_gram13 : Tree 12 := .split 7 0xb083603163b996858593809398b3 1 11 (39038044618984) box27943_11_gram14 box27943_11_gram17
private theorem box27943_11_gram13_checked : box27943_11_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box27943_11_gram13_run box27943_11_gram13_left_eq box27943_11_gram13_right_eq box27943_11_gram14_checked box27943_11_gram17_checked

def box27943_11_gram9 : Tree 12 := .split 2 0x61b585b1 3 11 (-139699185165479) box27943_11_gram10 box27943_11_gram13
private theorem box27943_11_gram9_checked : box27943_11_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_11_gram9_run box27943_11_gram9_left_eq box27943_11_gram9_right_eq box27943_11_gram10_checked box27943_11_gram13_checked

private def box27943_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram8_right.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a7638163a1627632768182615321a2b02130321063b932a6a062b361b2616021a2b02130321063b9a2b6968598b3ba63a06285b160b1ba81b3613261b05121b063b9a395a095a86381639653a253b36153615261b06150616351a031603163b973b861b59685985385b1b781b031))).map Grid.toRows)
private def box27943_11_gram18_run0 : Option (Grid 12) := box27943_11_gram18_run0Rows.map Grid.ofRows
private theorem box27943_11_gram18_run0_eq : (box27943_11_gram8_right.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a7638163a1627632768182615321a2b02130321063b932a6a062b361b2616021a2b02130321063b9a2b6968598b3ba63a06285b160b1ba81b3613261b05121b063b9a395a095a86381639653a253b36153615261b06150616351a031603163b973b861b59685985385b1b781b031)) = box27943_11_gram18_run0 := by decide +kernel

private def box27943_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram18_run0.bind (run row27943Orientation.signs 28 0x3210218732a6a39571a4a7638163a1627632768182615321a2b02130321063b932a6a062b361b2616021a2b02130321063b9a2b6968598b3))).map Grid.toRows)
private def box27943_11_gram18_run32 : Option (Grid 12) := box27943_11_gram18_run32Rows.map Grid.ofRows
private theorem box27943_11_gram18_run32_eq : (box27943_11_gram18_run0.bind (run row27943Orientation.signs 28 0x3210218732a6a39571a4a7638163a1627632768182615321a2b02130321063b932a6a062b361b2616021a2b02130321063b9a2b6968598b3)) = box27943_11_gram18_run32 := by decide +kernel

private theorem box27943_11_gram18_run : box27943_11_gram8_right.bind (run row27943Orientation.signs 60 0x3210218732a6a39571a4a7638163a1627632768182615321a2b02130321063b932a6a062b361b2616021a2b02130321063b9a2b6968598b3ba63a06285b160b1ba81b3613261b05121b063b9a395a095a86381639653a253b36153615261b06150616351a031603163b973b861b59685985385b1b781b031) = box27943_11_gram18_run32 :=
  run_from_eq row27943Orientation.signs 32 28 0x3210218732a6a39571a4a7638163a1627632768182615321a2b02130321063b932a6a062b361b2616021a2b02130321063b9a2b6968598b3ba63a06285b160b1ba81b3613261b05121b063b9a395a095a86381639653a253b36153615261b06150616351a031603163b973b861b59685985385b1b781b031 box27943_11_gram18_run0_eq (box27943_11_gram18_run32_eq)

def box27943_11_gram18 : Tree 12 := .close 60 0x3210218732a6a39571a4a7638163a1627632768182615321a2b02130321063b932a6a062b361b2616021a2b02130321063b9a2b6968598b3ba63a06285b160b1ba81b3613261b05121b063b9a395a095a86381639653a253b36153615261b06150616351a031603163b973b861b59685985385b1b781b031
private theorem box27943_11_gram18_checked : box27943_11_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_11_gram18_run (by decide +kernel)

def box27943_11_gram8 : Tree 12 := .split 4 0xa895a89373b898b3 1 11 (52580118832870) box27943_11_gram9 box27943_11_gram18
private theorem box27943_11_gram8_checked : box27943_11_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_11_gram8_run box27943_11_gram8_left_eq box27943_11_gram8_right_eq box27943_11_gram9_checked box27943_11_gram18_checked

def box27943_11_gram2 : Tree 12 := .split 1 0x85b1 3 11 (-162539828117555) box27943_11_gram3 box27943_11_gram8
private theorem box27943_11_gram2_checked : box27943_11_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_11_gram2_run box27943_11_gram2_left_eq box27943_11_gram2_right_eq box27943_11_gram3_checked box27943_11_gram8_checked

private def box27943_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram1_right.bind (run row27943Orientation.signs 11 0x63b163b961b5b1659681b38181b561b591b398b1b381))).map Grid.toRows)
private def box27943_11_gram19_run0 : Option (Grid 12) := box27943_11_gram19_run0Rows.map Grid.ofRows
private theorem box27943_11_gram19_run0_eq : (box27943_11_gram1_right.bind (run row27943Orientation.signs 11 0x63b163b961b5b1659681b38181b561b591b398b1b381)) = box27943_11_gram19_run0 := by decide +kernel

private theorem box27943_11_gram19_run : box27943_11_gram1_right.bind (run row27943Orientation.signs 11 0x63b163b961b5b1659681b38181b561b591b398b1b381) = box27943_11_gram19_run0 :=
  box27943_11_gram19_run0_eq

def box27943_11_gram19 : Tree 12 := .close 11 0x63b163b961b5b1659681b38181b561b591b398b1b381
private theorem box27943_11_gram19_checked : box27943_11_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_11_gram19_run (by decide +kernel)

def box27943_11_gram1 : Tree 12 := .split 4 0xb1a3a153a395a3b9 1 11 (79664267260643) box27943_11_gram2 box27943_11_gram19
private theorem box27943_11_gram1_checked : box27943_11_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_11_gram1_run box27943_11_gram1_left_eq box27943_11_gram1_right_eq box27943_11_gram2_checked box27943_11_gram19_checked

private def box27943_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093))).map Grid.toRows)
private def box27943_11_gram20_run0 : Option (Grid 12) := box27943_11_gram20_run0Rows.map Grid.ofRows
private theorem box27943_11_gram20_run0_eq : (box27943_11_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093)) = box27943_11_gram20_run0 := by decide +kernel

private theorem box27943_11_gram20_run : box27943_11_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093) = box27943_11_gram20_run0 :=
  box27943_11_gram20_run0_eq

private def box27943_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram20_run0 0 0 1 11 (84187746425794) false).map Grid.toRows)
private def box27943_11_gram20_left : Option (Grid 12) := box27943_11_gram20_leftRows.map Grid.ofRows
private theorem box27943_11_gram20_left_eq : splitChild? row27943Orientation.signs box27943_11_gram20_run0 0 0 1 11 (84187746425794) false = box27943_11_gram20_left := by decide +kernel

private def box27943_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram20_run0 0 0 1 11 (84187746425794) true).map Grid.toRows)
private def box27943_11_gram20_right : Option (Grid 12) := box27943_11_gram20_rightRows.map Grid.ofRows
private theorem box27943_11_gram20_right_eq : splitChild? row27943Orientation.signs box27943_11_gram20_run0 0 0 1 11 (84187746425794) true = box27943_11_gram20_right := by decide +kernel

private def box27943_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram20_left.bind (run row27943Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27943_11_gram21_run0 : Option (Grid 12) := box27943_11_gram21_run0Rows.map Grid.ofRows
private theorem box27943_11_gram21_run0_eq : (box27943_11_gram20_left.bind (run row27943Orientation.signs 1 0xb051)) = box27943_11_gram21_run0 := by decide +kernel

private theorem box27943_11_gram21_run : box27943_11_gram20_left.bind (run row27943Orientation.signs 1 0xb051) = box27943_11_gram21_run0 :=
  box27943_11_gram21_run0_eq

private def box27943_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram21_run0 0 0 3 11 (-71177256309251) false).map Grid.toRows)
private def box27943_11_gram21_left : Option (Grid 12) := box27943_11_gram21_leftRows.map Grid.ofRows
private theorem box27943_11_gram21_left_eq : splitChild? row27943Orientation.signs box27943_11_gram21_run0 0 0 3 11 (-71177256309251) false = box27943_11_gram21_left := by decide +kernel

private def box27943_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram21_run0 0 0 3 11 (-71177256309251) true).map Grid.toRows)
private def box27943_11_gram21_right : Option (Grid 12) := box27943_11_gram21_rightRows.map Grid.ofRows
private theorem box27943_11_gram21_right_eq : splitChild? row27943Orientation.signs box27943_11_gram21_run0 0 0 3 11 (-71177256309251) true = box27943_11_gram21_right := by decide +kernel

private theorem box27943_11_gram22_run : box27943_11_gram21_left.bind (run row27943Orientation.signs 0 0x0) = box27943_11_gram21_left :=
  run_from_zero row27943Orientation.signs 0 box27943_11_gram21_left

private def box27943_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram21_left 0 0 1 11 (54841858415446) false).map Grid.toRows)
private def box27943_11_gram22_left : Option (Grid 12) := box27943_11_gram22_leftRows.map Grid.ofRows
private theorem box27943_11_gram22_left_eq : splitChild? row27943Orientation.signs box27943_11_gram21_left 0 0 1 11 (54841858415446) false = box27943_11_gram22_left := by decide +kernel

private def box27943_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram21_left 0 0 1 11 (54841858415446) true).map Grid.toRows)
private def box27943_11_gram22_right : Option (Grid 12) := box27943_11_gram22_rightRows.map Grid.ofRows
private theorem box27943_11_gram22_right_eq : splitChild? row27943Orientation.signs box27943_11_gram21_left 0 0 1 11 (54841858415446) true = box27943_11_gram22_right := by decide +kernel

private def box27943_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram22_left.bind (run row27943Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box27943_11_gram23_run0 : Option (Grid 12) := box27943_11_gram23_run0Rows.map Grid.ofRows
private theorem box27943_11_gram23_run0_eq : (box27943_11_gram22_left.bind (run row27943Orientation.signs 1 0x61b5)) = box27943_11_gram23_run0 := by decide +kernel

private theorem box27943_11_gram23_run : box27943_11_gram22_left.bind (run row27943Orientation.signs 1 0x61b5) = box27943_11_gram23_run0 :=
  box27943_11_gram23_run0_eq

private def box27943_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram23_run0 0 0 3 11 (-94017899261327) false).map Grid.toRows)
private def box27943_11_gram23_left : Option (Grid 12) := box27943_11_gram23_leftRows.map Grid.ofRows
private theorem box27943_11_gram23_left_eq : splitChild? row27943Orientation.signs box27943_11_gram23_run0 0 0 3 11 (-94017899261327) false = box27943_11_gram23_left := by decide +kernel

private def box27943_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram23_run0 0 0 3 11 (-94017899261327) true).map Grid.toRows)
private def box27943_11_gram23_right : Option (Grid 12) := box27943_11_gram23_rightRows.map Grid.ofRows
private theorem box27943_11_gram23_right_eq : splitChild? row27943Orientation.signs box27943_11_gram23_run0 0 0 3 11 (-94017899261327) true = box27943_11_gram23_right := by decide +kernel

private def box27943_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram23_left.bind (run row27943Orientation.signs 9 0x63b9968585b1819391b3859391b898b381b3))).map Grid.toRows)
private def box27943_11_gram24_run0 : Option (Grid 12) := box27943_11_gram24_run0Rows.map Grid.ofRows
private theorem box27943_11_gram24_run0_eq : (box27943_11_gram23_left.bind (run row27943Orientation.signs 9 0x63b9968585b1819391b3859391b898b381b3)) = box27943_11_gram24_run0 := by decide +kernel

private theorem box27943_11_gram24_run : box27943_11_gram23_left.bind (run row27943Orientation.signs 9 0x63b9968585b1819391b3859391b898b381b3) = box27943_11_gram24_run0 :=
  box27943_11_gram24_run0_eq

private def box27943_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram24_run0 0 0 1 11 (40168914410272) false).map Grid.toRows)
private def box27943_11_gram24_left : Option (Grid 12) := box27943_11_gram24_leftRows.map Grid.ofRows
private theorem box27943_11_gram24_left_eq : splitChild? row27943Orientation.signs box27943_11_gram24_run0 0 0 1 11 (40168914410272) false = box27943_11_gram24_left := by decide +kernel

private def box27943_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_11_gram24_run0 0 0 1 11 (40168914410272) true).map Grid.toRows)
private def box27943_11_gram24_right : Option (Grid 12) := box27943_11_gram24_rightRows.map Grid.ofRows
private theorem box27943_11_gram24_right_eq : splitChild? row27943Orientation.signs box27943_11_gram24_run0 0 0 1 11 (40168914410272) true = box27943_11_gram24_right := by decide +kernel

private def box27943_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram24_left.bind (run row27943Orientation.signs 11 0x65b36320321032b160b1213063b560b263b132b1b031))).map Grid.toRows)
private def box27943_11_gram25_run0 : Option (Grid 12) := box27943_11_gram25_run0Rows.map Grid.ofRows
private theorem box27943_11_gram25_run0_eq : (box27943_11_gram24_left.bind (run row27943Orientation.signs 11 0x65b36320321032b160b1213063b560b263b132b1b031)) = box27943_11_gram25_run0 := by decide +kernel

private theorem box27943_11_gram25_run : box27943_11_gram24_left.bind (run row27943Orientation.signs 11 0x65b36320321032b160b1213063b560b263b132b1b031) = box27943_11_gram25_run0 :=
  box27943_11_gram25_run0_eq

def box27943_11_gram25 : Tree 12 := .close 11 0x65b36320321032b160b1213063b560b263b132b1b031
private theorem box27943_11_gram25_checked : box27943_11_gram25.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27943_11_gram25_run (by decide +kernel)

private def box27943_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram24_right.bind (run row27943Orientation.signs 9 0x65b363b1b351635153b861b58593985385b1))).map Grid.toRows)
private def box27943_11_gram26_run0 : Option (Grid 12) := box27943_11_gram26_run0Rows.map Grid.ofRows
private theorem box27943_11_gram26_run0_eq : (box27943_11_gram24_right.bind (run row27943Orientation.signs 9 0x65b363b1b351635153b861b58593985385b1)) = box27943_11_gram26_run0 := by decide +kernel

private theorem box27943_11_gram26_run : box27943_11_gram24_right.bind (run row27943Orientation.signs 9 0x65b363b1b351635153b861b58593985385b1) = box27943_11_gram26_run0 :=
  box27943_11_gram26_run0_eq

def box27943_11_gram26 : Tree 12 := .close 9 0x65b363b1b351635153b861b58593985385b1
private theorem box27943_11_gram26_checked : box27943_11_gram26.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27943_11_gram26_run (by decide +kernel)

def box27943_11_gram24 : Tree 12 := .split 9 0x63b9968585b1819391b3859391b898b381b3 1 11 (40168914410272) box27943_11_gram25 box27943_11_gram26
private theorem box27943_11_gram24_checked : box27943_11_gram24.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27943_11_gram24_run box27943_11_gram24_left_eq box27943_11_gram24_right_eq box27943_11_gram25_checked box27943_11_gram26_checked

private def box27943_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram23_right.bind (run row27943Orientation.signs 19 0x21b552b321b3b162b13232b1b2315231b32121305210321050b660b521b360b232b150b1b031))).map Grid.toRows)
private def box27943_11_gram27_run0 : Option (Grid 12) := box27943_11_gram27_run0Rows.map Grid.ofRows
private theorem box27943_11_gram27_run0_eq : (box27943_11_gram23_right.bind (run row27943Orientation.signs 19 0x21b552b321b3b162b13232b1b2315231b32121305210321050b660b521b360b232b150b1b031)) = box27943_11_gram27_run0 := by decide +kernel

private theorem box27943_11_gram27_run : box27943_11_gram23_right.bind (run row27943Orientation.signs 19 0x21b552b321b3b162b13232b1b2315231b32121305210321050b660b521b360b232b150b1b031) = box27943_11_gram27_run0 :=
  box27943_11_gram27_run0_eq

def box27943_11_gram27 : Tree 12 := .close 19 0x21b552b321b3b162b13232b1b2315231b32121305210321050b660b521b360b232b150b1b031
private theorem box27943_11_gram27_checked : box27943_11_gram27.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box27943_11_gram27_run (by decide +kernel)

def box27943_11_gram23 : Tree 12 := .split 1 0x61b5 3 11 (-94017899261327) box27943_11_gram24 box27943_11_gram27
private theorem box27943_11_gram23_checked : box27943_11_gram23.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box27943_11_gram23_run box27943_11_gram23_left_eq box27943_11_gram23_right_eq box27943_11_gram24_checked box27943_11_gram27_checked

private def box27943_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram22_right.bind (run row27943Orientation.signs 8 0x63b5b365635163b961b59685985385b1))).map Grid.toRows)
private def box27943_11_gram28_run0 : Option (Grid 12) := box27943_11_gram28_run0Rows.map Grid.ofRows
private theorem box27943_11_gram28_run0_eq : (box27943_11_gram22_right.bind (run row27943Orientation.signs 8 0x63b5b365635163b961b59685985385b1)) = box27943_11_gram28_run0 := by decide +kernel

private theorem box27943_11_gram28_run : box27943_11_gram22_right.bind (run row27943Orientation.signs 8 0x63b5b365635163b961b59685985385b1) = box27943_11_gram28_run0 :=
  box27943_11_gram28_run0_eq

def box27943_11_gram28 : Tree 12 := .close 8 0x63b5b365635163b961b59685985385b1
private theorem box27943_11_gram28_checked : box27943_11_gram28.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box27943_11_gram28_run (by decide +kernel)

def box27943_11_gram22 : Tree 12 := .split 0 0x0 1 11 (54841858415446) box27943_11_gram23 box27943_11_gram28
private theorem box27943_11_gram22_checked : box27943_11_gram22.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box27943_11_gram22_run box27943_11_gram22_left_eq box27943_11_gram22_right_eq box27943_11_gram23_checked box27943_11_gram28_checked

private def box27943_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram21_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093))).map Grid.toRows)
private def box27943_11_gram29_run0 : Option (Grid 12) := box27943_11_gram29_run0Rows.map Grid.ofRows
private theorem box27943_11_gram29_run0_eq : (box27943_11_gram21_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093)) = box27943_11_gram29_run0 := by decide +kernel

private theorem box27943_11_gram29_run : box27943_11_gram21_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093) = box27943_11_gram29_run0 :=
  box27943_11_gram29_run0_eq

def box27943_11_gram29 : Tree 12 := .close 8 0x632063b560b232b1b03121b063b8b093
private theorem box27943_11_gram29_checked : box27943_11_gram29.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box27943_11_gram29_run (by decide +kernel)

def box27943_11_gram21 : Tree 12 := .split 1 0xb051 3 11 (-71177256309251) box27943_11_gram22 box27943_11_gram29
private theorem box27943_11_gram21_checked : box27943_11_gram21.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box27943_11_gram21_run box27943_11_gram21_left_eq box27943_11_gram21_right_eq box27943_11_gram22_checked box27943_11_gram29_checked

private def box27943_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_11_gram20_right.bind (run row27943Orientation.signs 7 0xb653b3816381635181b561b5b185))).map Grid.toRows)
private def box27943_11_gram30_run0 : Option (Grid 12) := box27943_11_gram30_run0Rows.map Grid.ofRows
private theorem box27943_11_gram30_run0_eq : (box27943_11_gram20_right.bind (run row27943Orientation.signs 7 0xb653b3816381635181b561b5b185)) = box27943_11_gram30_run0 := by decide +kernel

private theorem box27943_11_gram30_run : box27943_11_gram20_right.bind (run row27943Orientation.signs 7 0xb653b3816381635181b561b5b185) = box27943_11_gram30_run0 :=
  box27943_11_gram30_run0_eq

def box27943_11_gram30 : Tree 12 := .close 7 0xb653b3816381635181b561b5b185
private theorem box27943_11_gram30_checked : box27943_11_gram30.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box27943_11_gram30_run (by decide +kernel)

def box27943_11_gram20 : Tree 12 := .split 3 0x859398b3b093 1 11 (84187746425794) box27943_11_gram21 box27943_11_gram30
private theorem box27943_11_gram20_checked : box27943_11_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_11_gram20_run box27943_11_gram20_left_eq box27943_11_gram20_right_eq box27943_11_gram21_checked box27943_11_gram30_checked

def box27943_11_gram0 : Tree 12 := .split 6 0x321021303210b78121303210 3 11 (-116858542213403) box27943_11_gram1 box27943_11_gram20
private theorem box27943_11_gram0_checked : box27943_11_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_11_start = true :=
  Tree.checkToFrom_split_eq box27943_11_gram0_run box27943_11_gram0_left_eq box27943_11_gram0_right_eq box27943_11_gram1_checked box27943_11_gram20_checked

def box27943_11 : CoherenceTree 12 := .box box27943_11_gram0

theorem box27943_11_checked : box27943_11.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27943_11_gram0)
    box27943_11_start_eq box27943_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
