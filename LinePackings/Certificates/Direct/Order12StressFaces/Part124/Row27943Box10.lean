module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27943_10_start : Option (Grid 12) := box27943_10_startRows.map Grid.ofRows
private theorem box27943_10_start_eq : (some (angleStart row27943Pattern row27943Cuts (207482242207841, 207851678114774))) = box27943_10_start := by decide +kernel

private def box27943_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_start.bind (run row27943Orientation.signs 10 0x21303210a0932130321063a996a5ba95a395b781))).map Grid.toRows)
private def box27943_10_gram0_run0 : Option (Grid 12) := box27943_10_gram0_run0Rows.map Grid.ofRows
private theorem box27943_10_gram0_run0_eq : (box27943_10_start.bind (run row27943Orientation.signs 10 0x21303210a0932130321063a996a5ba95a395b781)) = box27943_10_gram0_run0 := by decide +kernel

private theorem box27943_10_gram0_run : box27943_10_start.bind (run row27943Orientation.signs 10 0x21303210a0932130321063a996a5ba95a395b781) = box27943_10_gram0_run0 :=
  box27943_10_gram0_run0_eq

private def box27943_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram0_run0 0 0 3 11 (-116128698489512) false).map Grid.toRows)
private def box27943_10_gram0_left : Option (Grid 12) := box27943_10_gram0_leftRows.map Grid.ofRows
private theorem box27943_10_gram0_left_eq : splitChild? row27943Orientation.signs box27943_10_gram0_run0 0 0 3 11 (-116128698489512) false = box27943_10_gram0_left := by decide +kernel

private def box27943_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram0_run0 0 0 3 11 (-116128698489512) true).map Grid.toRows)
private def box27943_10_gram0_right : Option (Grid 12) := box27943_10_gram0_rightRows.map Grid.ofRows
private theorem box27943_10_gram0_right_eq : splitChild? row27943Orientation.signs box27943_10_gram0_run0 0 0 3 11 (-116128698489512) true = box27943_10_gram0_right := by decide +kernel

private def box27943_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3))).map Grid.toRows)
private def box27943_10_gram1_run0 : Option (Grid 12) := box27943_10_gram1_run0Rows.map Grid.ofRows
private theorem box27943_10_gram1_run0_eq : (box27943_10_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3)) = box27943_10_gram1_run0 := by decide +kernel

private theorem box27943_10_gram1_run : box27943_10_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3) = box27943_10_gram1_run0 :=
  box27943_10_gram1_run0_eq

private def box27943_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram1_run0 0 0 1 11 (78706419301873) false).map Grid.toRows)
private def box27943_10_gram1_left : Option (Grid 12) := box27943_10_gram1_leftRows.map Grid.ofRows
private theorem box27943_10_gram1_left_eq : splitChild? row27943Orientation.signs box27943_10_gram1_run0 0 0 1 11 (78706419301873) false = box27943_10_gram1_left := by decide +kernel

private def box27943_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram1_run0 0 0 1 11 (78706419301873) true).map Grid.toRows)
private def box27943_10_gram1_right : Option (Grid 12) := box27943_10_gram1_rightRows.map Grid.ofRows
private theorem box27943_10_gram1_right_eq : splitChild? row27943Orientation.signs box27943_10_gram1_run0 0 0 1 11 (78706419301873) true = box27943_10_gram1_right := by decide +kernel

private theorem box27943_10_gram2_run : box27943_10_gram1_left.bind (run row27943Orientation.signs 0 0x0) = box27943_10_gram1_left :=
  run_from_zero row27943Orientation.signs 0 box27943_10_gram1_left

private def box27943_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram1_left 0 0 3 11 (-161990188302143) false).map Grid.toRows)
private def box27943_10_gram2_left : Option (Grid 12) := box27943_10_gram2_leftRows.map Grid.ofRows
private theorem box27943_10_gram2_left_eq : splitChild? row27943Orientation.signs box27943_10_gram1_left 0 0 3 11 (-161990188302143) false = box27943_10_gram2_left := by decide +kernel

private def box27943_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram1_left 0 0 3 11 (-161990188302143) true).map Grid.toRows)
private def box27943_10_gram2_right : Option (Grid 12) := box27943_10_gram2_rightRows.map Grid.ofRows
private theorem box27943_10_gram2_right_eq : splitChild? row27943Orientation.signs box27943_10_gram1_left 0 0 3 11 (-161990188302143) true = box27943_10_gram2_right := by decide +kernel

private theorem box27943_10_gram3_run : box27943_10_gram2_left.bind (run row27943Orientation.signs 0 0x0) = box27943_10_gram2_left :=
  run_from_zero row27943Orientation.signs 0 box27943_10_gram2_left

private def box27943_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram2_left 0 0 3 11 (-184920933208459) false).map Grid.toRows)
private def box27943_10_gram3_left : Option (Grid 12) := box27943_10_gram3_leftRows.map Grid.ofRows
private theorem box27943_10_gram3_left_eq : splitChild? row27943Orientation.signs box27943_10_gram2_left 0 0 3 11 (-184920933208459) false = box27943_10_gram3_left := by decide +kernel

private def box27943_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram2_left 0 0 3 11 (-184920933208459) true).map Grid.toRows)
private def box27943_10_gram3_right : Option (Grid 12) := box27943_10_gram3_rightRows.map Grid.ofRows
private theorem box27943_10_gram3_right_eq : splitChild? row27943Orientation.signs box27943_10_gram2_left 0 0 3 11 (-184920933208459) true = box27943_10_gram3_right := by decide +kernel

private def box27943_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram3_left.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_10_gram4_run0 : Option (Grid 12) := box27943_10_gram4_run0Rows.map Grid.ofRows
private theorem box27943_10_gram4_run0_eq : (box27943_10_gram3_left.bind (run row27943Orientation.signs 1 0xb031)) = box27943_10_gram4_run0 := by decide +kernel

private theorem box27943_10_gram4_run : box27943_10_gram3_left.bind (run row27943Orientation.signs 1 0xb031) = box27943_10_gram4_run0 :=
  box27943_10_gram4_run0_eq

def box27943_10_gram4 : Tree 12 := .close 1 0xb031
private theorem box27943_10_gram4_checked : box27943_10_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27943_10_gram4_run (by decide +kernel)

private def box27943_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram3_right.bind (run row27943Orientation.signs 9 0x63b9b0838091968161b5b193918398b391b3))).map Grid.toRows)
private def box27943_10_gram5_run0 : Option (Grid 12) := box27943_10_gram5_run0Rows.map Grid.ofRows
private theorem box27943_10_gram5_run0_eq : (box27943_10_gram3_right.bind (run row27943Orientation.signs 9 0x63b9b0838091968161b5b193918398b391b3)) = box27943_10_gram5_run0 := by decide +kernel

private theorem box27943_10_gram5_run : box27943_10_gram3_right.bind (run row27943Orientation.signs 9 0x63b9b0838091968161b5b193918398b391b3) = box27943_10_gram5_run0 :=
  box27943_10_gram5_run0_eq

private def box27943_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram5_run0 0 0 1 11 (45269765928138) false).map Grid.toRows)
private def box27943_10_gram5_left : Option (Grid 12) := box27943_10_gram5_leftRows.map Grid.ofRows
private theorem box27943_10_gram5_left_eq : splitChild? row27943Orientation.signs box27943_10_gram5_run0 0 0 1 11 (45269765928138) false = box27943_10_gram5_left := by decide +kernel

private def box27943_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram5_run0 0 0 1 11 (45269765928138) true).map Grid.toRows)
private def box27943_10_gram5_right : Option (Grid 12) := box27943_10_gram5_rightRows.map Grid.ofRows
private theorem box27943_10_gram5_right_eq : splitChild? row27943Orientation.signs box27943_10_gram5_run0 0 0 1 11 (45269765928138) true = box27943_10_gram5_right := by decide +kernel

private def box27943_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram5_left.bind (run row27943Orientation.signs 18 0xa53232b15231213032a6a25363b152b132b1213032a661b5a395a25363b153b132b121b0))).map Grid.toRows)
private def box27943_10_gram6_run0 : Option (Grid 12) := box27943_10_gram6_run0Rows.map Grid.ofRows
private theorem box27943_10_gram6_run0_eq : (box27943_10_gram5_left.bind (run row27943Orientation.signs 18 0xa53232b15231213032a6a25363b152b132b1213032a661b5a395a25363b153b132b121b0)) = box27943_10_gram6_run0 := by decide +kernel

private theorem box27943_10_gram6_run : box27943_10_gram5_left.bind (run row27943Orientation.signs 18 0xa53232b15231213032a6a25363b152b132b1213032a661b5a395a25363b153b132b121b0) = box27943_10_gram6_run0 :=
  box27943_10_gram6_run0_eq

def box27943_10_gram6 : Tree 12 := .close 18 0xa53232b15231213032a6a25363b152b132b1213032a661b5a395a25363b153b132b121b0
private theorem box27943_10_gram6_checked : box27943_10_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27943_10_gram6_run (by decide +kernel)

private def box27943_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram5_right.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_10_gram7_run0 : Option (Grid 12) := box27943_10_gram7_run0Rows.map Grid.ofRows
private theorem box27943_10_gram7_run0_eq : (box27943_10_gram5_right.bind (run row27943Orientation.signs 1 0xb031)) = box27943_10_gram7_run0 := by decide +kernel

private theorem box27943_10_gram7_run : box27943_10_gram5_right.bind (run row27943Orientation.signs 1 0xb031) = box27943_10_gram7_run0 :=
  box27943_10_gram7_run0_eq

def box27943_10_gram7 : Tree 12 := .close 1 0xb031
private theorem box27943_10_gram7_checked : box27943_10_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27943_10_gram7_run (by decide +kernel)

def box27943_10_gram5 : Tree 12 := .split 9 0x63b9b0838091968161b5b193918398b391b3 1 11 (45269765928138) box27943_10_gram6 box27943_10_gram7
private theorem box27943_10_gram5_checked : box27943_10_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27943_10_gram5_run box27943_10_gram5_left_eq box27943_10_gram5_right_eq box27943_10_gram6_checked box27943_10_gram7_checked

def box27943_10_gram3 : Tree 12 := .split 0 0x0 3 11 (-184920933208459) box27943_10_gram4 box27943_10_gram5
private theorem box27943_10_gram3_checked : box27943_10_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_10_gram3_run box27943_10_gram3_left_eq box27943_10_gram3_right_eq box27943_10_gram4_checked box27943_10_gram5_checked

private def box27943_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram2_right.bind (run row27943Orientation.signs 3 0xa89373b898b3))).map Grid.toRows)
private def box27943_10_gram8_run0 : Option (Grid 12) := box27943_10_gram8_run0Rows.map Grid.ofRows
private theorem box27943_10_gram8_run0_eq : (box27943_10_gram2_right.bind (run row27943Orientation.signs 3 0xa89373b898b3)) = box27943_10_gram8_run0 := by decide +kernel

private theorem box27943_10_gram8_run : box27943_10_gram2_right.bind (run row27943Orientation.signs 3 0xa89373b898b3) = box27943_10_gram8_run0 :=
  box27943_10_gram8_run0_eq

private def box27943_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram8_run0 0 0 1 11 (51556069083061) false).map Grid.toRows)
private def box27943_10_gram8_left : Option (Grid 12) := box27943_10_gram8_leftRows.map Grid.ofRows
private theorem box27943_10_gram8_left_eq : splitChild? row27943Orientation.signs box27943_10_gram8_run0 0 0 1 11 (51556069083061) false = box27943_10_gram8_left := by decide +kernel

private def box27943_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram8_run0 0 0 1 11 (51556069083061) true).map Grid.toRows)
private def box27943_10_gram8_right : Option (Grid 12) := box27943_10_gram8_rightRows.map Grid.ofRows
private theorem box27943_10_gram8_right_eq : splitChild? row27943Orientation.signs box27943_10_gram8_run0 0 0 1 11 (51556069083061) true = box27943_10_gram8_right := by decide +kernel

private def box27943_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1))).map Grid.toRows)
private def box27943_10_gram9_run0 : Option (Grid 12) := box27943_10_gram9_run0Rows.map Grid.ofRows
private theorem box27943_10_gram9_run0_eq : (box27943_10_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1)) = box27943_10_gram9_run0 := by decide +kernel

private theorem box27943_10_gram9_run : box27943_10_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1) = box27943_10_gram9_run0 :=
  box27943_10_gram9_run0_eq

private def box27943_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram9_run0 0 0 3 11 (-139059443395828) false).map Grid.toRows)
private def box27943_10_gram9_left : Option (Grid 12) := box27943_10_gram9_leftRows.map Grid.ofRows
private theorem box27943_10_gram9_left_eq : splitChild? row27943Orientation.signs box27943_10_gram9_run0 0 0 3 11 (-139059443395828) false = box27943_10_gram9_left := by decide +kernel

private def box27943_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram9_run0 0 0 3 11 (-139059443395828) true).map Grid.toRows)
private def box27943_10_gram9_right : Option (Grid 12) := box27943_10_gram9_rightRows.map Grid.ofRows
private theorem box27943_10_gram9_right_eq : splitChild? row27943Orientation.signs box27943_10_gram9_run0 0 0 3 11 (-139059443395828) true = box27943_10_gram9_right := by decide +kernel

private def box27943_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram9_left.bind (run row27943Orientation.signs 7 0xa253321021b0b083809398b3b031))).map Grid.toRows)
private def box27943_10_gram10_run0 : Option (Grid 12) := box27943_10_gram10_run0Rows.map Grid.ofRows
private theorem box27943_10_gram10_run0_eq : (box27943_10_gram9_left.bind (run row27943Orientation.signs 7 0xa253321021b0b083809398b3b031)) = box27943_10_gram10_run0 := by decide +kernel

private theorem box27943_10_gram10_run : box27943_10_gram9_left.bind (run row27943Orientation.signs 7 0xa253321021b0b083809398b3b031) = box27943_10_gram10_run0 :=
  box27943_10_gram10_run0_eq

private def box27943_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram10_run0 0 0 1 11 (37980893973655) false).map Grid.toRows)
private def box27943_10_gram10_left : Option (Grid 12) := box27943_10_gram10_leftRows.map Grid.ofRows
private theorem box27943_10_gram10_left_eq : splitChild? row27943Orientation.signs box27943_10_gram10_run0 0 0 1 11 (37980893973655) false = box27943_10_gram10_left := by decide +kernel

private def box27943_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram10_run0 0 0 1 11 (37980893973655) true).map Grid.toRows)
private def box27943_10_gram10_right : Option (Grid 12) := box27943_10_gram10_rightRows.map Grid.ofRows
private theorem box27943_10_gram10_right_eq : splitChild? row27943Orientation.signs box27943_10_gram10_run0 0 0 1 11 (37980893973655) true = box27943_10_gram10_right := by decide +kernel

private def box27943_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram10_left.bind (run row27943Orientation.signs 32 0xa532523153212130321032b952a992a5a395a263923152316321532121306320321032b992a5a26391b252b1b261923160212130321032b992a5a263a253925391b252b1b2612130321032b992a692b3a253925352b1b2612130321032b992a69283a25382b152b121b0321032a6b083a25363b152b180b121b0321063b961b59685b08385b180b1b03121b0))).map Grid.toRows)
private def box27943_10_gram11_run0 : Option (Grid 12) := box27943_10_gram11_run0Rows.map Grid.ofRows
private theorem box27943_10_gram11_run0_eq : (box27943_10_gram10_left.bind (run row27943Orientation.signs 32 0xa532523153212130321032b952a992a5a395a263923152316321532121306320321032b992a5a26391b252b1b261923160212130321032b992a5a263a253925391b252b1b2612130321032b992a692b3a253925352b1b2612130321032b992a69283a25382b152b121b0321032a6b083a25363b152b180b121b0321063b961b59685b08385b180b1b03121b0)) = box27943_10_gram11_run0 := by decide +kernel

private def box27943_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram11_run0.bind (run row27943Orientation.signs 32 0xa532523153212130321032b952a992a5a395a263923152316321532121306320321032b992a5a26391b252b1b261923160212130321032b992a5a263a253925391b252b1b2612130321032b9))).map Grid.toRows)
private def box27943_10_gram11_run32 : Option (Grid 12) := box27943_10_gram11_run32Rows.map Grid.ofRows
private theorem box27943_10_gram11_run32_eq : (box27943_10_gram11_run0.bind (run row27943Orientation.signs 32 0xa532523153212130321032b952a992a5a395a263923152316321532121306320321032b992a5a26391b252b1b261923160212130321032b992a5a263a253925391b252b1b2612130321032b9)) = box27943_10_gram11_run32 := by decide +kernel

private def box27943_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram11_run32.bind (run row27943Orientation.signs 6 0xa532523153212130321032b9))).map Grid.toRows)
private def box27943_10_gram11_run64 : Option (Grid 12) := box27943_10_gram11_run64Rows.map Grid.ofRows
private theorem box27943_10_gram11_run64_eq : (box27943_10_gram11_run32.bind (run row27943Orientation.signs 6 0xa532523153212130321032b9)) = box27943_10_gram11_run64 := by decide +kernel

private theorem box27943_10_gram11_run : box27943_10_gram10_left.bind (run row27943Orientation.signs 70 0xa532523153212130321032b952a992a5a395a263923152316321532121306320321032b992a5a26391b252b1b261923160212130321032b992a5a263a253925391b252b1b2612130321032b992a692b3a253925352b1b2612130321032b992a69283a25382b152b121b0321032a6b083a25363b152b180b121b0321063b961b59685b08385b180b1b03121b0) = box27943_10_gram11_run64 :=
  run_from_eq row27943Orientation.signs 32 38 0xa532523153212130321032b952a992a5a395a263923152316321532121306320321032b992a5a26391b252b1b261923160212130321032b992a5a263a253925391b252b1b2612130321032b992a692b3a253925352b1b2612130321032b992a69283a25382b152b121b0321032a6b083a25363b152b180b121b0321063b961b59685b08385b180b1b03121b0 box27943_10_gram11_run0_eq (run_from_eq row27943Orientation.signs 32 6 0xa532523153212130321032b952a992a5a395a263923152316321532121306320321032b992a5a26391b252b1b261923160212130321032b992a5a263a253925391b252b1b2612130321032b9 box27943_10_gram11_run32_eq (box27943_10_gram11_run64_eq))

def box27943_10_gram11 : Tree 12 := .close 70 0xa532523153212130321032b952a992a5a395a263923152316321532121306320321032b992a5a26391b252b1b261923160212130321032b992a5a263a253925391b252b1b2612130321032b992a692b3a253925352b1b2612130321032b992a69283a25382b152b121b0321032a6b083a25363b152b180b121b0321063b961b59685b08385b180b1b03121b0
private theorem box27943_10_gram11_checked : box27943_10_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27943_10_gram11_run (by decide +kernel)

private def box27943_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram10_right.bind (run row27943Orientation.signs 32 0xa53252b132b1b23152315321a2b02130321032b992a652b196819281b26182615261b0616031a2b0213063b932a6a395a09596b3a2b39283ba63a5638163a06286b163b160b1ba81b0615061603163b961b5a895968591b385b1b031))).map Grid.toRows)
private def box27943_10_gram12_run0 : Option (Grid 12) := box27943_10_gram12_run0Rows.map Grid.ofRows
private theorem box27943_10_gram12_run0_eq : (box27943_10_gram10_right.bind (run row27943Orientation.signs 32 0xa53252b132b1b23152315321a2b02130321032b992a652b196819281b26182615261b0616031a2b0213063b932a6a395a09596b3a2b39283ba63a5638163a06286b163b160b1ba81b0615061603163b961b5a895968591b385b1b031)) = box27943_10_gram12_run0 := by decide +kernel

private def box27943_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram12_run0.bind (run row27943Orientation.signs 14 0xa53252b132b1b23152315321a2b02130321032b992a652b196819281))).map Grid.toRows)
private def box27943_10_gram12_run32 : Option (Grid 12) := box27943_10_gram12_run32Rows.map Grid.ofRows
private theorem box27943_10_gram12_run32_eq : (box27943_10_gram12_run0.bind (run row27943Orientation.signs 14 0xa53252b132b1b23152315321a2b02130321032b992a652b196819281)) = box27943_10_gram12_run32 := by decide +kernel

private theorem box27943_10_gram12_run : box27943_10_gram10_right.bind (run row27943Orientation.signs 46 0xa53252b132b1b23152315321a2b02130321032b992a652b196819281b26182615261b0616031a2b0213063b932a6a395a09596b3a2b39283ba63a5638163a06286b163b160b1ba81b0615061603163b961b5a895968591b385b1b031) = box27943_10_gram12_run32 :=
  run_from_eq row27943Orientation.signs 32 14 0xa53252b132b1b23152315321a2b02130321032b992a652b196819281b26182615261b0616031a2b0213063b932a6a395a09596b3a2b39283ba63a5638163a06286b163b160b1ba81b0615061603163b961b5a895968591b385b1b031 box27943_10_gram12_run0_eq (box27943_10_gram12_run32_eq)

def box27943_10_gram12 : Tree 12 := .close 46 0xa53252b132b1b23152315321a2b02130321032b992a652b196819281b26182615261b0616031a2b0213063b932a6a395a09596b3a2b39283ba63a5638163a06286b163b160b1ba81b0615061603163b961b5a895968591b385b1b031
private theorem box27943_10_gram12_checked : box27943_10_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27943_10_gram12_run (by decide +kernel)

def box27943_10_gram10 : Tree 12 := .split 7 0xa253321021b0b083809398b3b031 1 11 (37980893973655) box27943_10_gram11 box27943_10_gram12
private theorem box27943_10_gram10_checked : box27943_10_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27943_10_gram10_run box27943_10_gram10_left_eq box27943_10_gram10_right_eq box27943_10_gram11_checked box27943_10_gram12_checked

private def box27943_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram9_right.bind (run row27943Orientation.signs 6 0xb083603163b99685809398b3))).map Grid.toRows)
private def box27943_10_gram13_run0 : Option (Grid 12) := box27943_10_gram13_run0Rows.map Grid.ofRows
private theorem box27943_10_gram13_run0_eq : (box27943_10_gram9_right.bind (run row27943Orientation.signs 6 0xb083603163b99685809398b3)) = box27943_10_gram13_run0 := by decide +kernel

private theorem box27943_10_gram13_run : box27943_10_gram9_right.bind (run row27943Orientation.signs 6 0xb083603163b99685809398b3) = box27943_10_gram13_run0 :=
  box27943_10_gram13_run0_eq

private def box27943_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram13_run0 0 0 1 11 (37980893973655) false).map Grid.toRows)
private def box27943_10_gram13_left : Option (Grid 12) := box27943_10_gram13_leftRows.map Grid.ofRows
private theorem box27943_10_gram13_left_eq : splitChild? row27943Orientation.signs box27943_10_gram13_run0 0 0 1 11 (37980893973655) false = box27943_10_gram13_left := by decide +kernel

private def box27943_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram13_run0 0 0 1 11 (37980893973655) true).map Grid.toRows)
private def box27943_10_gram13_right : Option (Grid 12) := box27943_10_gram13_rightRows.map Grid.ofRows
private theorem box27943_10_gram13_right_eq : splitChild? row27943Orientation.signs box27943_10_gram13_run0 0 0 1 11 (37980893973655) true = box27943_10_gram13_right := by decide +kernel

private def box27943_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram13_left.bind (run row27943Orientation.signs 32 0x321032b9218792a571a48193a763a2635263a1b291b2763282b1b26121306320321032b9738692a5ba938193a263526391b2a362763221306320321063b932b952a9738692a5a3959683a263526376329231532121306320321032b952a992a5a2635263923121306320321032b992a5a263526386b121306320321032b992a58193a2635263a2539231632121b0321091b3928363b152b132b160b17681b26121b091b861b5b031))).map Grid.toRows)
private def box27943_10_gram14_run0 : Option (Grid 12) := box27943_10_gram14_run0Rows.map Grid.ofRows
private theorem box27943_10_gram14_run0_eq : (box27943_10_gram13_left.bind (run row27943Orientation.signs 32 0x321032b9218792a571a48193a763a2635263a1b291b2763282b1b26121306320321032b9738692a5ba938193a263526391b2a362763221306320321063b932b952a9738692a5a3959683a263526376329231532121306320321032b952a992a5a2635263923121306320321032b992a5a263526386b121306320321032b992a58193a2635263a2539231632121b0321091b3928363b152b132b160b17681b26121b091b861b5b031)) = box27943_10_gram14_run0 := by decide +kernel

private def box27943_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram14_run0.bind (run row27943Orientation.signs 32 0x321032b9218792a571a48193a763a2635263a1b291b2763282b1b26121306320321032b9738692a5ba938193a263526391b2a362763221306320321063b932b952a9738692a5a3959683a263526376329231532121306320321032b952a992a5a263526392312130))).map Grid.toRows)
private def box27943_10_gram14_run32 : Option (Grid 12) := box27943_10_gram14_run32Rows.map Grid.ofRows
private theorem box27943_10_gram14_run32_eq : (box27943_10_gram14_run0.bind (run row27943Orientation.signs 32 0x321032b9218792a571a48193a763a2635263a1b291b2763282b1b26121306320321032b9738692a5ba938193a263526391b2a362763221306320321063b932b952a9738692a5a3959683a263526376329231532121306320321032b952a992a5a263526392312130)) = box27943_10_gram14_run32 := by decide +kernel

private def box27943_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram14_run32.bind (run row27943Orientation.signs 20 0x321032b9218792a571a48193a763a2635263a1b291b2763282b1b26121306320321032b9738692a5))).map Grid.toRows)
private def box27943_10_gram14_run64 : Option (Grid 12) := box27943_10_gram14_run64Rows.map Grid.ofRows
private theorem box27943_10_gram14_run64_eq : (box27943_10_gram14_run32.bind (run row27943Orientation.signs 20 0x321032b9218792a571a48193a763a2635263a1b291b2763282b1b26121306320321032b9738692a5)) = box27943_10_gram14_run64 := by decide +kernel

private theorem box27943_10_gram14_run : box27943_10_gram13_left.bind (run row27943Orientation.signs 84 0x321032b9218792a571a48193a763a2635263a1b291b2763282b1b26121306320321032b9738692a5ba938193a263526391b2a362763221306320321063b932b952a9738692a5a3959683a263526376329231532121306320321032b952a992a5a2635263923121306320321032b992a5a263526386b121306320321032b992a58193a2635263a2539231632121b0321091b3928363b152b132b160b17681b26121b091b861b5b031) = box27943_10_gram14_run64 :=
  run_from_eq row27943Orientation.signs 32 52 0x321032b9218792a571a48193a763a2635263a1b291b2763282b1b26121306320321032b9738692a5ba938193a263526391b2a362763221306320321063b932b952a9738692a5a3959683a263526376329231532121306320321032b952a992a5a2635263923121306320321032b992a5a263526386b121306320321032b992a58193a2635263a2539231632121b0321091b3928363b152b132b160b17681b26121b091b861b5b031 box27943_10_gram14_run0_eq (run_from_eq row27943Orientation.signs 32 20 0x321032b9218792a571a48193a763a2635263a1b291b2763282b1b26121306320321032b9738692a5ba938193a263526391b2a362763221306320321063b932b952a9738692a5a3959683a263526376329231532121306320321032b952a992a5a263526392312130 box27943_10_gram14_run32_eq (box27943_10_gram14_run64_eq))

def box27943_10_gram14 : Tree 12 := .close 84 0x321032b9218792a571a48193a763a2635263a1b291b2763282b1b26121306320321032b9738692a5ba938193a263526391b2a362763221306320321063b932b952a9738692a5a3959683a263526376329231532121306320321032b952a992a5a2635263923121306320321032b992a5a263526386b121306320321032b992a58193a2635263a2539231632121b0321091b3928363b152b132b160b17681b26121b091b861b5b031
private theorem box27943_10_gram14_checked : box27943_10_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27943_10_gram14_run (by decide +kernel)

private def box27943_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram13_right.bind (run row27943Orientation.signs 26 0x218771a4a76381637382a162763286b182b1b2612130321032a6a2b17681213032a6a2b3ba638163a153635163b961b5968585b1))).map Grid.toRows)
private def box27943_10_gram15_run0 : Option (Grid 12) := box27943_10_gram15_run0Rows.map Grid.ofRows
private theorem box27943_10_gram15_run0_eq : (box27943_10_gram13_right.bind (run row27943Orientation.signs 26 0x218771a4a76381637382a162763286b182b1b2612130321032a6a2b17681213032a6a2b3ba638163a153635163b961b5968585b1)) = box27943_10_gram15_run0 := by decide +kernel

private theorem box27943_10_gram15_run : box27943_10_gram13_right.bind (run row27943Orientation.signs 26 0x218771a4a76381637382a162763286b182b1b2612130321032a6a2b17681213032a6a2b3ba638163a153635163b961b5968585b1) = box27943_10_gram15_run0 :=
  box27943_10_gram15_run0_eq

def box27943_10_gram15 : Tree 12 := .close 26 0x218771a4a76381637382a162763286b182b1b2612130321032a6a2b17681213032a6a2b3ba638163a153635163b961b5968585b1
private theorem box27943_10_gram15_checked : box27943_10_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box27943_10_gram15_run (by decide +kernel)

def box27943_10_gram13 : Tree 12 := .split 6 0xb083603163b99685809398b3 1 11 (37980893973655) box27943_10_gram14 box27943_10_gram15
private theorem box27943_10_gram13_checked : box27943_10_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27943_10_gram13_run box27943_10_gram13_left_eq box27943_10_gram13_right_eq box27943_10_gram14_checked box27943_10_gram15_checked

def box27943_10_gram9 : Tree 12 := .split 2 0x61b585b1 3 11 (-139059443395828) box27943_10_gram10 box27943_10_gram13
private theorem box27943_10_gram9_checked : box27943_10_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_10_gram9_run box27943_10_gram9_left_eq box27943_10_gram9_right_eq box27943_10_gram10_checked box27943_10_gram13_checked

private def box27943_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram8_right.bind (run row27943Orientation.signs 32 0x218771a4a763a162826176212130321032a6a2b021303210ba63a06260b1ba8176813261b05121b0a0957184a8638163a253846153615261b06150616351603163b973b861b5968585b1b781b031))).map Grid.toRows)
private def box27943_10_gram16_run0 : Option (Grid 12) := box27943_10_gram16_run0Rows.map Grid.ofRows
private theorem box27943_10_gram16_run0_eq : (box27943_10_gram8_right.bind (run row27943Orientation.signs 32 0x218771a4a763a162826176212130321032a6a2b021303210ba63a06260b1ba8176813261b05121b0a0957184a8638163a253846153615261b06150616351603163b973b861b5968585b1b781b031)) = box27943_10_gram16_run0 := by decide +kernel

private def box27943_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram16_run0.bind (run row27943Orientation.signs 7 0x218771a4a763a162826176212130))).map Grid.toRows)
private def box27943_10_gram16_run32 : Option (Grid 12) := box27943_10_gram16_run32Rows.map Grid.ofRows
private theorem box27943_10_gram16_run32_eq : (box27943_10_gram16_run0.bind (run row27943Orientation.signs 7 0x218771a4a763a162826176212130)) = box27943_10_gram16_run32 := by decide +kernel

private theorem box27943_10_gram16_run : box27943_10_gram8_right.bind (run row27943Orientation.signs 39 0x218771a4a763a162826176212130321032a6a2b021303210ba63a06260b1ba8176813261b05121b0a0957184a8638163a253846153615261b06150616351603163b973b861b5968585b1b781b031) = box27943_10_gram16_run32 :=
  run_from_eq row27943Orientation.signs 32 7 0x218771a4a763a162826176212130321032a6a2b021303210ba63a06260b1ba8176813261b05121b0a0957184a8638163a253846153615261b06150616351603163b973b861b5968585b1b781b031 box27943_10_gram16_run0_eq (box27943_10_gram16_run32_eq)

def box27943_10_gram16 : Tree 12 := .close 39 0x218771a4a763a162826176212130321032a6a2b021303210ba63a06260b1ba8176813261b05121b0a0957184a8638163a253846153615261b06150616351603163b973b861b5968585b1b781b031
private theorem box27943_10_gram16_checked : box27943_10_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_10_gram16_run (by decide +kernel)

def box27943_10_gram8 : Tree 12 := .split 3 0xa89373b898b3 1 11 (51556069083061) box27943_10_gram9 box27943_10_gram16
private theorem box27943_10_gram8_checked : box27943_10_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_10_gram8_run box27943_10_gram8_left_eq box27943_10_gram8_right_eq box27943_10_gram9_checked box27943_10_gram16_checked

def box27943_10_gram2 : Tree 12 := .split 0 0x0 3 11 (-161990188302143) box27943_10_gram3 box27943_10_gram8
private theorem box27943_10_gram2_checked : box27943_10_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_10_gram2_run box27943_10_gram2_left_eq box27943_10_gram2_right_eq box27943_10_gram3_checked box27943_10_gram8_checked

private def box27943_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram1_right.bind (run row27943Orientation.signs 14 0xb963965363b1b361536163b961b5b165968363b1b38181b561b598b1))).map Grid.toRows)
private def box27943_10_gram17_run0 : Option (Grid 12) := box27943_10_gram17_run0Rows.map Grid.ofRows
private theorem box27943_10_gram17_run0_eq : (box27943_10_gram1_right.bind (run row27943Orientation.signs 14 0xb963965363b1b361536163b961b5b165968363b1b38181b561b598b1)) = box27943_10_gram17_run0 := by decide +kernel

private theorem box27943_10_gram17_run : box27943_10_gram1_right.bind (run row27943Orientation.signs 14 0xb963965363b1b361536163b961b5b165968363b1b38181b561b598b1) = box27943_10_gram17_run0 :=
  box27943_10_gram17_run0_eq

def box27943_10_gram17 : Tree 12 := .close 14 0xb963965363b1b361536163b961b5b165968363b1b38181b561b598b1
private theorem box27943_10_gram17_checked : box27943_10_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_10_gram17_run (by decide +kernel)

def box27943_10_gram1 : Tree 12 := .split 1 0xb1a3 1 11 (78706419301873) box27943_10_gram2 box27943_10_gram17
private theorem box27943_10_gram1_checked : box27943_10_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_10_gram1_run box27943_10_gram1_left_eq box27943_10_gram1_right_eq box27943_10_gram2_checked box27943_10_gram17_checked

private def box27943_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093))).map Grid.toRows)
private def box27943_10_gram18_run0 : Option (Grid 12) := box27943_10_gram18_run0Rows.map Grid.ofRows
private theorem box27943_10_gram18_run0_eq : (box27943_10_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093)) = box27943_10_gram18_run0 := by decide +kernel

private theorem box27943_10_gram18_run : box27943_10_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093) = box27943_10_gram18_run0 :=
  box27943_10_gram18_run0_eq

private def box27943_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram18_run0 0 0 1 11 (83152587771378) false).map Grid.toRows)
private def box27943_10_gram18_left : Option (Grid 12) := box27943_10_gram18_leftRows.map Grid.ofRows
private theorem box27943_10_gram18_left_eq : splitChild? row27943Orientation.signs box27943_10_gram18_run0 0 0 1 11 (83152587771378) false = box27943_10_gram18_left := by decide +kernel

private def box27943_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram18_run0 0 0 1 11 (83152587771378) true).map Grid.toRows)
private def box27943_10_gram18_right : Option (Grid 12) := box27943_10_gram18_rightRows.map Grid.ofRows
private theorem box27943_10_gram18_right_eq : splitChild? row27943Orientation.signs box27943_10_gram18_run0 0 0 1 11 (83152587771378) true = box27943_10_gram18_right := by decide +kernel

private def box27943_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram18_left.bind (run row27943Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27943_10_gram19_run0 : Option (Grid 12) := box27943_10_gram19_run0Rows.map Grid.ofRows
private theorem box27943_10_gram19_run0_eq : (box27943_10_gram18_left.bind (run row27943Orientation.signs 1 0xb051)) = box27943_10_gram19_run0 := by decide +kernel

private theorem box27943_10_gram19_run : box27943_10_gram18_left.bind (run row27943Orientation.signs 1 0xb051) = box27943_10_gram19_run0 :=
  box27943_10_gram19_run0_eq

private def box27943_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram19_run0 0 0 3 11 (-70267208676881) false).map Grid.toRows)
private def box27943_10_gram19_left : Option (Grid 12) := box27943_10_gram19_leftRows.map Grid.ofRows
private theorem box27943_10_gram19_left_eq : splitChild? row27943Orientation.signs box27943_10_gram19_run0 0 0 3 11 (-70267208676881) false = box27943_10_gram19_left := by decide +kernel

private def box27943_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram19_run0 0 0 3 11 (-70267208676881) true).map Grid.toRows)
private def box27943_10_gram19_right : Option (Grid 12) := box27943_10_gram19_rightRows.map Grid.ofRows
private theorem box27943_10_gram19_right_eq : splitChild? row27943Orientation.signs box27943_10_gram19_run0 0 0 3 11 (-70267208676881) true = box27943_10_gram19_right := by decide +kernel

private def box27943_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3))).map Grid.toRows)
private def box27943_10_gram20_run0 : Option (Grid 12) := box27943_10_gram20_run0Rows.map Grid.ofRows
private theorem box27943_10_gram20_run0_eq : (box27943_10_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3)) = box27943_10_gram20_run0 := by decide +kernel

private theorem box27943_10_gram20_run : box27943_10_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3) = box27943_10_gram20_run0 :=
  box27943_10_gram20_run0_eq

private def box27943_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram20_run0 0 0 1 11 (53779153317814) false).map Grid.toRows)
private def box27943_10_gram20_left : Option (Grid 12) := box27943_10_gram20_leftRows.map Grid.ofRows
private theorem box27943_10_gram20_left_eq : splitChild? row27943Orientation.signs box27943_10_gram20_run0 0 0 1 11 (53779153317814) false = box27943_10_gram20_left := by decide +kernel

private def box27943_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram20_run0 0 0 1 11 (53779153317814) true).map Grid.toRows)
private def box27943_10_gram20_right : Option (Grid 12) := box27943_10_gram20_rightRows.map Grid.ofRows
private theorem box27943_10_gram20_right_eq : splitChild? row27943Orientation.signs box27943_10_gram20_run0 0 0 1 11 (53779153317814) true = box27943_10_gram20_right := by decide +kernel

private def box27943_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram20_left.bind (run row27943Orientation.signs 2 0x61b5b051))).map Grid.toRows)
private def box27943_10_gram21_run0 : Option (Grid 12) := box27943_10_gram21_run0Rows.map Grid.ofRows
private theorem box27943_10_gram21_run0_eq : (box27943_10_gram20_left.bind (run row27943Orientation.signs 2 0x61b5b051)) = box27943_10_gram21_run0 := by decide +kernel

private theorem box27943_10_gram21_run : box27943_10_gram20_left.bind (run row27943Orientation.signs 2 0x61b5b051) = box27943_10_gram21_run0 :=
  box27943_10_gram21_run0_eq

private def box27943_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram21_run0 0 0 3 11 (-93197953583197) false).map Grid.toRows)
private def box27943_10_gram21_left : Option (Grid 12) := box27943_10_gram21_leftRows.map Grid.ofRows
private theorem box27943_10_gram21_left_eq : splitChild? row27943Orientation.signs box27943_10_gram21_run0 0 0 3 11 (-93197953583197) false = box27943_10_gram21_left := by decide +kernel

private def box27943_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_10_gram21_run0 0 0 3 11 (-93197953583197) true).map Grid.toRows)
private def box27943_10_gram21_right : Option (Grid 12) := box27943_10_gram21_rightRows.map Grid.ofRows
private theorem box27943_10_gram21_right_eq : splitChild? row27943Orientation.signs box27943_10_gram21_run0 0 0 3 11 (-93197953583197) true = box27943_10_gram21_right := by decide +kernel

private def box27943_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram21_left.bind (run row27943Orientation.signs 30 0x52a3a5935263a362632053b632a663b56320321063b99683a25332b1523121306320321032b160b1608121b080b1b031b0838031819391b391b898b3))).map Grid.toRows)
private def box27943_10_gram22_run0 : Option (Grid 12) := box27943_10_gram22_run0Rows.map Grid.ofRows
private theorem box27943_10_gram22_run0_eq : (box27943_10_gram21_left.bind (run row27943Orientation.signs 30 0x52a3a5935263a362632053b632a663b56320321063b99683a25332b1523121306320321032b160b1608121b080b1b031b0838031819391b391b898b3)) = box27943_10_gram22_run0 := by decide +kernel

private theorem box27943_10_gram22_run : box27943_10_gram21_left.bind (run row27943Orientation.signs 30 0x52a3a5935263a362632053b632a663b56320321063b99683a25332b1523121306320321032b160b1608121b080b1b031b0838031819391b391b898b3) = box27943_10_gram22_run0 :=
  box27943_10_gram22_run0_eq

def box27943_10_gram22 : Tree 12 := .close 30 0x52a3a5935263a362632053b632a663b56320321063b99683a25332b1523121306320321032b160b1608121b080b1b031b0838031819391b391b898b3
private theorem box27943_10_gram22_checked : box27943_10_gram22.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box27943_10_gram22_run (by decide +kernel)

private def box27943_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram21_right.bind (run row27943Orientation.signs 7 0x6320321063b521b360b232b1b031))).map Grid.toRows)
private def box27943_10_gram23_run0 : Option (Grid 12) := box27943_10_gram23_run0Rows.map Grid.ofRows
private theorem box27943_10_gram23_run0_eq : (box27943_10_gram21_right.bind (run row27943Orientation.signs 7 0x6320321063b521b360b232b1b031)) = box27943_10_gram23_run0 := by decide +kernel

private theorem box27943_10_gram23_run : box27943_10_gram21_right.bind (run row27943Orientation.signs 7 0x6320321063b521b360b232b1b031) = box27943_10_gram23_run0 :=
  box27943_10_gram23_run0_eq

def box27943_10_gram23 : Tree 12 := .close 7 0x6320321063b521b360b232b1b031
private theorem box27943_10_gram23_checked : box27943_10_gram23.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box27943_10_gram23_run (by decide +kernel)

def box27943_10_gram21 : Tree 12 := .split 2 0x61b5b051 3 11 (-93197953583197) box27943_10_gram22 box27943_10_gram23
private theorem box27943_10_gram21_checked : box27943_10_gram21.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box27943_10_gram21_run box27943_10_gram21_left_eq box27943_10_gram21_right_eq box27943_10_gram22_checked box27943_10_gram23_checked

private def box27943_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram20_right.bind (run row27943Orientation.signs 6 0x85b1853181b58593985385b1))).map Grid.toRows)
private def box27943_10_gram24_run0 : Option (Grid 12) := box27943_10_gram24_run0Rows.map Grid.ofRows
private theorem box27943_10_gram24_run0_eq : (box27943_10_gram20_right.bind (run row27943Orientation.signs 6 0x85b1853181b58593985385b1)) = box27943_10_gram24_run0 := by decide +kernel

private theorem box27943_10_gram24_run : box27943_10_gram20_right.bind (run row27943Orientation.signs 6 0x85b1853181b58593985385b1) = box27943_10_gram24_run0 :=
  box27943_10_gram24_run0_eq

def box27943_10_gram24 : Tree 12 := .close 6 0x85b1853181b58593985385b1
private theorem box27943_10_gram24_checked : box27943_10_gram24.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box27943_10_gram24_run (by decide +kernel)

def box27943_10_gram20 : Tree 12 := .split 2 0x63b998b3 1 11 (53779153317814) box27943_10_gram21 box27943_10_gram24
private theorem box27943_10_gram20_checked : box27943_10_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box27943_10_gram20_run box27943_10_gram20_left_eq box27943_10_gram20_right_eq box27943_10_gram21_checked box27943_10_gram24_checked

private def box27943_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram19_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093))).map Grid.toRows)
private def box27943_10_gram25_run0 : Option (Grid 12) := box27943_10_gram25_run0Rows.map Grid.ofRows
private theorem box27943_10_gram25_run0_eq : (box27943_10_gram19_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093)) = box27943_10_gram25_run0 := by decide +kernel

private theorem box27943_10_gram25_run : box27943_10_gram19_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093) = box27943_10_gram25_run0 :=
  box27943_10_gram25_run0_eq

def box27943_10_gram25 : Tree 12 := .close 8 0x632063b560b232b1b03121b063b8b093
private theorem box27943_10_gram25_checked : box27943_10_gram25.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box27943_10_gram25_run (by decide +kernel)

def box27943_10_gram19 : Tree 12 := .split 1 0xb051 3 11 (-70267208676881) box27943_10_gram20 box27943_10_gram25
private theorem box27943_10_gram19_checked : box27943_10_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27943_10_gram19_run box27943_10_gram19_left_eq box27943_10_gram19_right_eq box27943_10_gram20_checked box27943_10_gram25_checked

private def box27943_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_10_gram18_right.bind (run row27943Orientation.signs 1 0x81b5))).map Grid.toRows)
private def box27943_10_gram26_run0 : Option (Grid 12) := box27943_10_gram26_run0Rows.map Grid.ofRows
private theorem box27943_10_gram26_run0_eq : (box27943_10_gram18_right.bind (run row27943Orientation.signs 1 0x81b5)) = box27943_10_gram26_run0 := by decide +kernel

private theorem box27943_10_gram26_run : box27943_10_gram18_right.bind (run row27943Orientation.signs 1 0x81b5) = box27943_10_gram26_run0 :=
  box27943_10_gram26_run0_eq

def box27943_10_gram26 : Tree 12 := .close 1 0x81b5
private theorem box27943_10_gram26_checked : box27943_10_gram26.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box27943_10_gram26_run (by decide +kernel)

def box27943_10_gram18 : Tree 12 := .split 3 0x859398b3b093 1 11 (83152587771378) box27943_10_gram19 box27943_10_gram26
private theorem box27943_10_gram18_checked : box27943_10_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_10_gram18_run box27943_10_gram18_left_eq box27943_10_gram18_right_eq box27943_10_gram19_checked box27943_10_gram26_checked

def box27943_10_gram0 : Tree 12 := .split 10 0x21303210a0932130321063a996a5ba95a395b781 3 11 (-116128698489512) box27943_10_gram1 box27943_10_gram18
private theorem box27943_10_gram0_checked : box27943_10_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_10_start = true :=
  Tree.checkToFrom_split_eq box27943_10_gram0_run box27943_10_gram0_left_eq box27943_10_gram0_right_eq box27943_10_gram1_checked box27943_10_gram18_checked

def box27943_10 : CoherenceTree 12 := .box box27943_10_gram0

theorem box27943_10_checked : box27943_10.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27943_10_gram0)
    box27943_10_start_eq box27943_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
