module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27943_13_start : Option (Grid 12) := box27943_13_startRows.map Grid.ofRows
private theorem box27943_13_start_eq : (some (angleStart row27943Pattern row27943Cuts (208590549928640, 208959985835573))) = box27943_13_start := by decide +kernel

private def box27943_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_start.bind (run row27943Orientation.signs 6 0x21303210213032102130b781))).map Grid.toRows)
private def box27943_13_gram0_run0 : Option (Grid 12) := box27943_13_gram0_run0Rows.map Grid.ofRows
private theorem box27943_13_gram0_run0_eq : (box27943_13_start.bind (run row27943Orientation.signs 6 0x21303210213032102130b781)) = box27943_13_gram0_run0 := by decide +kernel

private theorem box27943_13_gram0_run : box27943_13_start.bind (run row27943Orientation.signs 6 0x21303210213032102130b781) = box27943_13_gram0_run0 :=
  box27943_13_gram0_run0_eq

private def box27943_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram0_run0 0 0 3 11 (-118321138968951) false).map Grid.toRows)
private def box27943_13_gram0_left : Option (Grid 12) := box27943_13_gram0_leftRows.map Grid.ofRows
private theorem box27943_13_gram0_left_eq : splitChild? row27943Orientation.signs box27943_13_gram0_run0 0 0 3 11 (-118321138968951) false = box27943_13_gram0_left := by decide +kernel

private def box27943_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram0_run0 0 0 3 11 (-118321138968951) true).map Grid.toRows)
private def box27943_13_gram0_right : Option (Grid 12) := box27943_13_gram0_rightRows.map Grid.ofRows
private theorem box27943_13_gram0_right_eq : splitChild? row27943Orientation.signs box27943_13_gram0_run0 0 0 3 11 (-118321138968951) true = box27943_13_gram0_right := by decide +kernel

private def box27943_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram0_left.bind (run row27943Orientation.signs 4 0xa153a395a3b9b183))).map Grid.toRows)
private def box27943_13_gram1_run0 : Option (Grid 12) := box27943_13_gram1_run0Rows.map Grid.ofRows
private theorem box27943_13_gram1_run0_eq : (box27943_13_gram0_left.bind (run row27943Orientation.signs 4 0xa153a395a3b9b183)) = box27943_13_gram1_run0 := by decide +kernel

private theorem box27943_13_gram1_run : box27943_13_gram0_left.bind (run row27943Orientation.signs 4 0xa153a395a3b9b183) = box27943_13_gram1_run0 :=
  box27943_13_gram1_run0_eq

private def box27943_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram1_run0 0 0 1 11 (80658422805933) false).map Grid.toRows)
private def box27943_13_gram1_left : Option (Grid 12) := box27943_13_gram1_leftRows.map Grid.ofRows
private theorem box27943_13_gram1_left_eq : splitChild? row27943Orientation.signs box27943_13_gram1_run0 0 0 1 11 (80658422805933) false = box27943_13_gram1_left := by decide +kernel

private def box27943_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram1_run0 0 0 1 11 (80658422805933) true).map Grid.toRows)
private def box27943_13_gram1_right : Option (Grid 12) := box27943_13_gram1_rightRows.map Grid.ofRows
private theorem box27943_13_gram1_right_eq : splitChild? row27943Orientation.signs box27943_13_gram1_run0 0 0 1 11 (80658422805933) true = box27943_13_gram1_right := by decide +kernel

private def box27943_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram1_left.bind (run row27943Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box27943_13_gram2_run0 : Option (Grid 12) := box27943_13_gram2_run0Rows.map Grid.ofRows
private theorem box27943_13_gram2_run0_eq : (box27943_13_gram1_left.bind (run row27943Orientation.signs 1 0x85b1)) = box27943_13_gram2_run0 := by decide +kernel

private theorem box27943_13_gram2_run : box27943_13_gram1_left.bind (run row27943Orientation.signs 1 0x85b1) = box27943_13_gram2_run0 :=
  box27943_13_gram2_run0_eq

private def box27943_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram2_run0 0 0 3 11 (-163640562402262) false).map Grid.toRows)
private def box27943_13_gram2_left : Option (Grid 12) := box27943_13_gram2_leftRows.map Grid.ofRows
private theorem box27943_13_gram2_left_eq : splitChild? row27943Orientation.signs box27943_13_gram2_run0 0 0 3 11 (-163640562402262) false = box27943_13_gram2_left := by decide +kernel

private def box27943_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram2_run0 0 0 3 11 (-163640562402262) true).map Grid.toRows)
private def box27943_13_gram2_right : Option (Grid 12) := box27943_13_gram2_rightRows.map Grid.ofRows
private theorem box27943_13_gram2_right_eq : splitChild? row27943Orientation.signs box27943_13_gram2_run0 0 0 3 11 (-163640562402262) true = box27943_13_gram2_right := by decide +kernel

private def box27943_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram2_left.bind (run row27943Orientation.signs 4 0xa39553b161b5b183))).map Grid.toRows)
private def box27943_13_gram3_run0 : Option (Grid 12) := box27943_13_gram3_run0Rows.map Grid.ofRows
private theorem box27943_13_gram3_run0_eq : (box27943_13_gram2_left.bind (run row27943Orientation.signs 4 0xa39553b161b5b183)) = box27943_13_gram3_run0 := by decide +kernel

private theorem box27943_13_gram3_run : box27943_13_gram2_left.bind (run row27943Orientation.signs 4 0xa39553b161b5b183) = box27943_13_gram3_run0 :=
  box27943_13_gram3_run0_eq

private def box27943_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram3_run0 0 0 3 11 (-186300274118918) false).map Grid.toRows)
private def box27943_13_gram3_left : Option (Grid 12) := box27943_13_gram3_leftRows.map Grid.ofRows
private theorem box27943_13_gram3_left_eq : splitChild? row27943Orientation.signs box27943_13_gram3_run0 0 0 3 11 (-186300274118918) false = box27943_13_gram3_left := by decide +kernel

private def box27943_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram3_run0 0 0 3 11 (-186300274118918) true).map Grid.toRows)
private def box27943_13_gram3_right : Option (Grid 12) := box27943_13_gram3_rightRows.map Grid.ofRows
private theorem box27943_13_gram3_right_eq : splitChild? row27943Orientation.signs box27943_13_gram3_run0 0 0 3 11 (-186300274118918) true = box27943_13_gram3_right := by decide +kernel

private def box27943_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram3_left.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_13_gram4_run0 : Option (Grid 12) := box27943_13_gram4_run0Rows.map Grid.ofRows
private theorem box27943_13_gram4_run0_eq : (box27943_13_gram3_left.bind (run row27943Orientation.signs 1 0xb031)) = box27943_13_gram4_run0 := by decide +kernel

private theorem box27943_13_gram4_run : box27943_13_gram3_left.bind (run row27943Orientation.signs 1 0xb031) = box27943_13_gram4_run0 :=
  box27943_13_gram4_run0_eq

def box27943_13_gram4 : Tree 12 := .close 1 0xb031
private theorem box27943_13_gram4_checked : box27943_13_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box27943_13_gram4_run (by decide +kernel)

private def box27943_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram3_right.bind (run row27943Orientation.signs 29 0xb231213032a6a395a25353b132b1213063b932a6a395b1835263a25363b153b132b1968121b063b961b5b19381939183b0838091968198b391b3))).map Grid.toRows)
private def box27943_13_gram5_run0 : Option (Grid 12) := box27943_13_gram5_run0Rows.map Grid.ofRows
private theorem box27943_13_gram5_run0_eq : (box27943_13_gram3_right.bind (run row27943Orientation.signs 29 0xb231213032a6a395a25353b132b1213063b932a6a395b1835263a25363b153b132b1968121b063b961b5b19381939183b0838091968198b391b3)) = box27943_13_gram5_run0 := by decide +kernel

private theorem box27943_13_gram5_run : box27943_13_gram3_right.bind (run row27943Orientation.signs 29 0xb231213032a6a395a25353b132b1213063b932a6a395b1835263a25363b153b132b1968121b063b961b5b19381939183b0838091968198b391b3) = box27943_13_gram5_run0 :=
  box27943_13_gram5_run0_eq

def box27943_13_gram5 : Tree 12 := .close 29 0xb231213032a6a395a25353b132b1213063b932a6a395b1835263a25363b153b132b1968121b063b961b5b19381939183b0838091968198b391b3
private theorem box27943_13_gram5_checked : box27943_13_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram5_run (by decide +kernel)

def box27943_13_gram3 : Tree 12 := .split 4 0xa39553b161b5b183 3 11 (-186300274118918) box27943_13_gram4 box27943_13_gram5
private theorem box27943_13_gram3_checked : box27943_13_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram3_run box27943_13_gram3_left_eq box27943_13_gram3_right_eq box27943_13_gram4_checked box27943_13_gram5_checked

private def box27943_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram2_right.bind (run row27943Orientation.signs 4 0xa895a89373b898b3))).map Grid.toRows)
private def box27943_13_gram6_run0 : Option (Grid 12) := box27943_13_gram6_run0Rows.map Grid.ofRows
private theorem box27943_13_gram6_run0_eq : (box27943_13_gram2_right.bind (run row27943Orientation.signs 4 0xa895a89373b898b3)) = box27943_13_gram6_run0 := by decide +kernel

private theorem box27943_13_gram6_run : box27943_13_gram2_right.bind (run row27943Orientation.signs 4 0xa895a89373b898b3) = box27943_13_gram6_run0 :=
  box27943_13_gram6_run0_eq

private def box27943_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram6_run0 0 0 1 11 (54170357454130) false).map Grid.toRows)
private def box27943_13_gram6_left : Option (Grid 12) := box27943_13_gram6_leftRows.map Grid.ofRows
private theorem box27943_13_gram6_left_eq : splitChild? row27943Orientation.signs box27943_13_gram6_run0 0 0 1 11 (54170357454130) false = box27943_13_gram6_left := by decide +kernel

private def box27943_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram6_run0 0 0 1 11 (54170357454130) true).map Grid.toRows)
private def box27943_13_gram6_right : Option (Grid 12) := box27943_13_gram6_rightRows.map Grid.ofRows
private theorem box27943_13_gram6_right_eq : splitChild? row27943Orientation.signs box27943_13_gram6_run0 0 0 1 11 (54170357454130) true = box27943_13_gram6_right := by decide +kernel

private theorem box27943_13_gram7_run : box27943_13_gram6_left.bind (run row27943Orientation.signs 0 0x0) = box27943_13_gram6_left :=
  run_from_zero row27943Orientation.signs 0 box27943_13_gram6_left

private def box27943_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram6_left 0 0 3 11 (-140980850685607) false).map Grid.toRows)
private def box27943_13_gram7_left : Option (Grid 12) := box27943_13_gram7_leftRows.map Grid.ofRows
private theorem box27943_13_gram7_left_eq : splitChild? row27943Orientation.signs box27943_13_gram6_left 0 0 3 11 (-140980850685607) false = box27943_13_gram7_left := by decide +kernel

private def box27943_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram6_left 0 0 3 11 (-140980850685607) true).map Grid.toRows)
private def box27943_13_gram7_right : Option (Grid 12) := box27943_13_gram7_rightRows.map Grid.ofRows
private theorem box27943_13_gram7_right_eq : splitChild? row27943Orientation.signs box27943_13_gram6_left 0 0 3 11 (-140980850685607) true = box27943_13_gram7_right := by decide +kernel

private def box27943_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram7_left.bind (run row27943Orientation.signs 3 0x809373b898b3))).map Grid.toRows)
private def box27943_13_gram8_run0 : Option (Grid 12) := box27943_13_gram8_run0Rows.map Grid.ofRows
private theorem box27943_13_gram8_run0_eq : (box27943_13_gram7_left.bind (run row27943Orientation.signs 3 0x809373b898b3)) = box27943_13_gram8_run0 := by decide +kernel

private theorem box27943_13_gram8_run : box27943_13_gram7_left.bind (run row27943Orientation.signs 3 0x809373b898b3) = box27943_13_gram8_run0 :=
  box27943_13_gram8_run0_eq

private def box27943_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram8_run0 0 0 1 11 (40926324778229) false).map Grid.toRows)
private def box27943_13_gram8_left : Option (Grid 12) := box27943_13_gram8_leftRows.map Grid.ofRows
private theorem box27943_13_gram8_left_eq : splitChild? row27943Orientation.signs box27943_13_gram8_run0 0 0 1 11 (40926324778229) false = box27943_13_gram8_left := by decide +kernel

private def box27943_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram8_run0 0 0 1 11 (40926324778229) true).map Grid.toRows)
private def box27943_13_gram8_right : Option (Grid 12) := box27943_13_gram8_rightRows.map Grid.ofRows
private theorem box27943_13_gram8_right_eq : splitChild? row27943Orientation.signs box27943_13_gram8_run0 0 0 1 11 (40926324778229) true = box27943_13_gram8_right := by decide +kernel

private def box27943_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram8_left.bind (run row27943Orientation.signs 7 0x86b163b1b46161b5a39585b153b1))).map Grid.toRows)
private def box27943_13_gram9_run0 : Option (Grid 12) := box27943_13_gram9_run0Rows.map Grid.ofRows
private theorem box27943_13_gram9_run0_eq : (box27943_13_gram8_left.bind (run row27943Orientation.signs 7 0x86b163b1b46161b5a39585b153b1)) = box27943_13_gram9_run0 := by decide +kernel

private theorem box27943_13_gram9_run : box27943_13_gram8_left.bind (run row27943Orientation.signs 7 0x86b163b1b46161b5a39585b153b1) = box27943_13_gram9_run0 :=
  box27943_13_gram9_run0_eq

private def box27943_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram9_run0 0 0 3 11 (-152310706543935) false).map Grid.toRows)
private def box27943_13_gram9_left : Option (Grid 12) := box27943_13_gram9_leftRows.map Grid.ofRows
private theorem box27943_13_gram9_left_eq : splitChild? row27943Orientation.signs box27943_13_gram9_run0 0 0 3 11 (-152310706543935) false = box27943_13_gram9_left := by decide +kernel

private def box27943_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram9_run0 0 0 3 11 (-152310706543935) true).map Grid.toRows)
private def box27943_13_gram9_right : Option (Grid 12) := box27943_13_gram9_rightRows.map Grid.ofRows
private theorem box27943_13_gram9_right_eq : splitChild? row27943Orientation.signs box27943_13_gram9_run0 0 0 3 11 (-152310706543935) true = box27943_13_gram9_right := by decide +kernel

private def box27943_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram9_left.bind (run row27943Orientation.signs 32 0x32b992a595a352a3a593a253a36292b132b1b23152312130321063b932b992a6a25396b152b132b1928121b092b69183b08382b180b1968121b0a39598b391b3b08363b153b1b031))).map Grid.toRows)
private def box27943_13_gram10_run0 : Option (Grid 12) := box27943_13_gram10_run0Rows.map Grid.ofRows
private theorem box27943_13_gram10_run0_eq : (box27943_13_gram9_left.bind (run row27943Orientation.signs 32 0x32b992a595a352a3a593a253a36292b132b1b23152312130321063b932b992a6a25396b152b132b1928121b092b69183b08382b180b1968121b0a39598b391b3b08363b153b1b031)) = box27943_13_gram10_run0 := by decide +kernel

private def box27943_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram10_run0.bind (run row27943Orientation.signs 4 0x32b992a595a352a3))).map Grid.toRows)
private def box27943_13_gram10_run32 : Option (Grid 12) := box27943_13_gram10_run32Rows.map Grid.ofRows
private theorem box27943_13_gram10_run32_eq : (box27943_13_gram10_run0.bind (run row27943Orientation.signs 4 0x32b992a595a352a3)) = box27943_13_gram10_run32 := by decide +kernel

private theorem box27943_13_gram10_run : box27943_13_gram9_left.bind (run row27943Orientation.signs 36 0x32b992a595a352a3a593a253a36292b132b1b23152312130321063b932b992a6a25396b152b132b1928121b092b69183b08382b180b1968121b0a39598b391b3b08363b153b1b031) = box27943_13_gram10_run32 :=
  run_from_eq row27943Orientation.signs 32 4 0x32b992a595a352a3a593a253a36292b132b1b23152312130321063b932b992a6a25396b152b132b1928121b092b69183b08382b180b1968121b0a39598b391b3b08363b153b1b031 box27943_13_gram10_run0_eq (box27943_13_gram10_run32_eq)

def box27943_13_gram10 : Tree 12 := .close 36 0x32b992a595a352a3a593a253a36292b132b1b23152312130321063b932b992a6a25396b152b132b1928121b092b69183b08382b180b1968121b0a39598b391b3b08363b153b1b031
private theorem box27943_13_gram10_checked : box27943_13_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27943_13_gram10_run (by decide +kernel)

private def box27943_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram9_right.bind (run row27943Orientation.signs 32 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2a0b28472a362713286b152b142b140b143a16481b2619031b7217621b4a0ba902130321032b952a992a6a186a395a09571a492b38193a763a263a1b291b2a0b2a0627632713240b19681b26190315321b4a0ba902130321032b952a992a6819392839083a26391b2a06286b182b180b140b1ba819681b48160212130321032b992b38193a263a25391b2b26192b02130321032b992a6a25352b19281b26121b03210928382b1b03121b0b08380919681768163b991b6a895968598b391b381b3))).map Grid.toRows)
private def box27943_13_gram11_run0 : Option (Grid 12) := box27943_13_gram11_run0Rows.map Grid.ofRows
private theorem box27943_13_gram11_run0_eq : (box27943_13_gram9_right.bind (run row27943Orientation.signs 32 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2a0b28472a362713286b152b142b140b143a16481b2619031b7217621b4a0ba902130321032b952a992a6a186a395a09571a492b38193a763a263a1b291b2a0b2a0627632713240b19681b26190315321b4a0ba902130321032b952a992a6819392839083a26391b2a06286b182b180b140b1ba819681b48160212130321032b992b38193a263a25391b2b26192b02130321032b992a6a25352b19281b26121b03210928382b1b03121b0b08380919681768163b991b6a895968598b391b381b3)) = box27943_13_gram11_run0 := by decide +kernel

private def box27943_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram11_run0.bind (run row27943Orientation.signs 32 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2a0b28472a362713286b152b142b140b143a16481b2619031b7217621b4a0ba902130321032b952a992a6a186a395a09571a492b38193a763a263a1b291b2a0b2a0627632713240b19681b26190315321b4a0ba902130321032b952a992a6819392839083a26391b2a06286b182b180b140b1ba819681b48160212130321032b9))).map Grid.toRows)
private def box27943_13_gram11_run32 : Option (Grid 12) := box27943_13_gram11_run32Rows.map Grid.ofRows
private theorem box27943_13_gram11_run32_eq : (box27943_13_gram11_run0.bind (run row27943Orientation.signs 32 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2a0b28472a362713286b152b142b140b143a16481b2619031b7217621b4a0ba902130321032b952a992a6a186a395a09571a492b38193a763a263a1b291b2a0b2a0627632713240b19681b26190315321b4a0ba902130321032b952a992a6819392839083a26391b2a06286b182b180b140b1ba819681b48160212130321032b9)) = box27943_13_gram11_run32 := by decide +kernel

private def box27943_13_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram11_run32.bind (run row27943Orientation.signs 32 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2a0b28472a362713286b152b142b140b143a16481b2619031b7217621b4a0ba902130321032b952a992a6a186a395a09571a492b38193a763a263a1b291b2a0b2))).map Grid.toRows)
private def box27943_13_gram11_run64 : Option (Grid 12) := box27943_13_gram11_run64Rows.map Grid.ofRows
private theorem box27943_13_gram11_run64_eq : (box27943_13_gram11_run32.bind (run row27943Orientation.signs 32 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2a0b28472a362713286b152b142b140b143a16481b2619031b7217621b4a0ba902130321032b952a992a6a186a395a09571a492b38193a763a263a1b291b2a0b2)) = box27943_13_gram11_run64 := by decide +kernel

private def box27943_13_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram11_run64.bind (run row27943Orientation.signs 24 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2))).map Grid.toRows)
private def box27943_13_gram11_run96 : Option (Grid 12) := box27943_13_gram11_run96Rows.map Grid.ofRows
private theorem box27943_13_gram11_run96_eq : (box27943_13_gram11_run64.bind (run row27943Orientation.signs 24 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2)) = box27943_13_gram11_run96 := by decide +kernel

private theorem box27943_13_gram11_run : box27943_13_gram9_right.bind (run row27943Orientation.signs 120 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2a0b28472a362713286b152b142b140b143a16481b2619031b7217621b4a0ba902130321032b952a992a6a186a395a09571a492b38193a763a263a1b291b2a0b2a0627632713240b19681b26190315321b4a0ba902130321032b952a992a6819392839083a26391b2a06286b182b180b140b1ba819681b48160212130321032b992b38193a263a25391b2b26192b02130321032b992a6a25352b19281b26121b03210928382b1b03121b0b08380919681768163b991b6a895968598b391b381b3) = box27943_13_gram11_run96 :=
  run_from_eq row27943Orientation.signs 32 88 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2a0b28472a362713286b152b142b140b143a16481b2619031b7217621b4a0ba902130321032b952a992a6a186a395a09571a492b38193a763a263a1b291b2a0b2a0627632713240b19681b26190315321b4a0ba902130321032b952a992a6819392839083a26391b2a06286b182b180b140b1ba819681b48160212130321032b992b38193a263a25391b2b26192b02130321032b992a6a25352b19281b26121b03210928382b1b03121b0b08380919681768163b991b6a895968598b391b381b3 box27943_13_gram11_run0_eq (run_from_eq row27943Orientation.signs 32 56 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2a0b28472a362713286b152b142b140b143a16481b2619031b7217621b4a0ba902130321032b952a992a6a186a395a09571a492b38193a763a263a1b291b2a0b2a0627632713240b19681b26190315321b4a0ba902130321032b952a992a6819392839083a26391b2a06286b182b180b140b1ba819681b48160212130321032b9 box27943_13_gram11_run32_eq (run_from_eq row27943Orientation.signs 32 24 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2a0b28472a362713286b152b142b140b143a16481b2619031b7217621b4a0ba902130321032b952a992a6a186a395a09571a492b38193a763a263a1b291b2a0b2 box27943_13_gram11_run64_eq (box27943_13_gram11_run96_eq)))

def box27943_13_gram11 : Tree 12 := .close 120 0x90749783703240b1b48197217321b4a094a0ba902130321032b997b873b8847692a571a464a38193a763a263a1b291b2a0b28472a362713286b152b142b140b143a16481b2619031b7217621b4a0ba902130321032b952a992a6a186a395a09571a492b38193a763a263a1b291b2a0b2a0627632713240b19681b26190315321b4a0ba902130321032b952a992a6819392839083a26391b2a06286b182b180b140b1ba819681b48160212130321032b992b38193a263a25391b2b26192b02130321032b992a6a25352b19281b26121b03210928382b1b03121b0b08380919681768163b991b6a895968598b391b381b3
private theorem box27943_13_gram11_checked : box27943_13_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram11_run (by decide +kernel)

def box27943_13_gram9 : Tree 12 := .split 7 0x86b163b1b46161b5a39585b153b1 3 11 (-152310706543935) box27943_13_gram10 box27943_13_gram11
private theorem box27943_13_gram9_checked : box27943_13_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram9_run box27943_13_gram9_left_eq box27943_13_gram9_right_eq box27943_13_gram10_checked box27943_13_gram11_checked

private def box27943_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram8_right.bind (run row27943Orientation.signs 32 0xba62ba32a2b132b1b231b321ba902130321032b992a6a0629281b261926182619031a2b021b0a2b691b6a09596b3ba638163a06263b160b1ba81b0615061a031603163b9a28661b5a895a395968591b385b153b182b1b031))).map Grid.toRows)
private def box27943_13_gram12_run0 : Option (Grid 12) := box27943_13_gram12_run0Rows.map Grid.ofRows
private theorem box27943_13_gram12_run0_eq : (box27943_13_gram8_right.bind (run row27943Orientation.signs 32 0xba62ba32a2b132b1b231b321ba902130321032b992a6a0629281b261926182619031a2b021b0a2b691b6a09596b3ba638163a06263b160b1ba81b0615061a031603163b9a28661b5a895a395968591b385b153b182b1b031)) = box27943_13_gram12_run0 := by decide +kernel

private def box27943_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram12_run0.bind (run row27943Orientation.signs 12 0xba62ba32a2b132b1b231b321ba902130321032b992a6a062))).map Grid.toRows)
private def box27943_13_gram12_run32 : Option (Grid 12) := box27943_13_gram12_run32Rows.map Grid.ofRows
private theorem box27943_13_gram12_run32_eq : (box27943_13_gram12_run0.bind (run row27943Orientation.signs 12 0xba62ba32a2b132b1b231b321ba902130321032b992a6a062)) = box27943_13_gram12_run32 := by decide +kernel

private theorem box27943_13_gram12_run : box27943_13_gram8_right.bind (run row27943Orientation.signs 44 0xba62ba32a2b132b1b231b321ba902130321032b992a6a0629281b261926182619031a2b021b0a2b691b6a09596b3ba638163a06263b160b1ba81b0615061a031603163b9a28661b5a895a395968591b385b153b182b1b031) = box27943_13_gram12_run32 :=
  run_from_eq row27943Orientation.signs 32 12 0xba62ba32a2b132b1b231b321ba902130321032b992a6a0629281b261926182619031a2b021b0a2b691b6a09596b3ba638163a06263b160b1ba81b0615061a031603163b9a28661b5a895a395968591b385b153b182b1b031 box27943_13_gram12_run0_eq (box27943_13_gram12_run32_eq)

def box27943_13_gram12 : Tree 12 := .close 44 0xba62ba32a2b132b1b231b321ba902130321032b992a6a0629281b261926182619031a2b021b0a2b691b6a09596b3ba638163a06263b160b1ba81b0615061a031603163b9a28661b5a895a395968591b385b153b182b1b031
private theorem box27943_13_gram12_checked : box27943_13_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram12_run (by decide +kernel)

def box27943_13_gram8 : Tree 12 := .split 3 0x809373b898b3 1 11 (40926324778229) box27943_13_gram9 box27943_13_gram12
private theorem box27943_13_gram8_checked : box27943_13_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram8_run box27943_13_gram8_left_eq box27943_13_gram8_right_eq box27943_13_gram9_checked box27943_13_gram12_checked

private def box27943_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram7_right.bind (run row27943Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27943_13_gram13_run0 : Option (Grid 12) := box27943_13_gram13_run0Rows.map Grid.ofRows
private theorem box27943_13_gram13_run0_eq : (box27943_13_gram7_right.bind (run row27943Orientation.signs 2 0x809398b3)) = box27943_13_gram13_run0 := by decide +kernel

private theorem box27943_13_gram13_run : box27943_13_gram7_right.bind (run row27943Orientation.signs 2 0x809398b3) = box27943_13_gram13_run0 :=
  box27943_13_gram13_run0_eq

private def box27943_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram13_run0 0 0 1 11 (40926324778229) false).map Grid.toRows)
private def box27943_13_gram13_left : Option (Grid 12) := box27943_13_gram13_leftRows.map Grid.ofRows
private theorem box27943_13_gram13_left_eq : splitChild? row27943Orientation.signs box27943_13_gram13_run0 0 0 1 11 (40926324778229) false = box27943_13_gram13_left := by decide +kernel

private def box27943_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram13_run0 0 0 1 11 (40926324778229) true).map Grid.toRows)
private def box27943_13_gram13_right : Option (Grid 12) := box27943_13_gram13_rightRows.map Grid.ofRows
private theorem box27943_13_gram13_right_eq : splitChild? row27943Orientation.signs box27943_13_gram13_run0 0 0 1 11 (40926324778229) true = box27943_13_gram13_right := by decide +kernel

private def box27943_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram13_left.bind (run row27943Orientation.signs 19 0xa253321052b1b26121b0b03163b99685b08385b17681b4818031819391b3b46191b861b581b3))).map Grid.toRows)
private def box27943_13_gram14_run0 : Option (Grid 12) := box27943_13_gram14_run0Rows.map Grid.ofRows
private theorem box27943_13_gram14_run0_eq : (box27943_13_gram13_left.bind (run row27943Orientation.signs 19 0xa253321052b1b26121b0b03163b99685b08385b17681b4818031819391b3b46191b861b581b3)) = box27943_13_gram14_run0 := by decide +kernel

private theorem box27943_13_gram14_run : box27943_13_gram13_left.bind (run row27943Orientation.signs 19 0xa253321052b1b26121b0b03163b99685b08385b17681b4818031819391b3b46191b861b581b3) = box27943_13_gram14_run0 :=
  box27943_13_gram14_run0_eq

private def box27943_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram14_run0 0 0 3 11 (-129650994827279) false).map Grid.toRows)
private def box27943_13_gram14_left : Option (Grid 12) := box27943_13_gram14_leftRows.map Grid.ofRows
private theorem box27943_13_gram14_left_eq : splitChild? row27943Orientation.signs box27943_13_gram14_run0 0 0 3 11 (-129650994827279) false = box27943_13_gram14_left := by decide +kernel

private def box27943_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram14_run0 0 0 3 11 (-129650994827279) true).map Grid.toRows)
private def box27943_13_gram14_right : Option (Grid 12) := box27943_13_gram14_rightRows.map Grid.ofRows
private theorem box27943_13_gram14_right_eq : splitChild? row27943Orientation.signs box27943_13_gram14_run0 0 0 3 11 (-129650994827279) true = box27943_13_gram14_right := by decide +kernel

private def box27943_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram14_left.bind (run row27943Orientation.signs 30 0x321052a9928321b0b4a0ba9032b992a6a0959283a06282b19681b2619083a26386b1632150213210819321b063b9968598b391b380b160b140b1b031))).map Grid.toRows)
private def box27943_13_gram15_run0 : Option (Grid 12) := box27943_13_gram15_run0Rows.map Grid.ofRows
private theorem box27943_13_gram15_run0_eq : (box27943_13_gram14_left.bind (run row27943Orientation.signs 30 0x321052a9928321b0b4a0ba9032b992a6a0959283a06282b19681b2619083a26386b1632150213210819321b063b9968598b391b380b160b140b1b031)) = box27943_13_gram15_run0 := by decide +kernel

private theorem box27943_13_gram15_run : box27943_13_gram14_left.bind (run row27943Orientation.signs 30 0x321052a9928321b0b4a0ba9032b992a6a0959283a06282b19681b2619083a26386b1632150213210819321b063b9968598b391b380b160b140b1b031) = box27943_13_gram15_run0 :=
  box27943_13_gram15_run0_eq

private def box27943_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram15_run0 0 0 1 11 (34304308440278) false).map Grid.toRows)
private def box27943_13_gram15_left : Option (Grid 12) := box27943_13_gram15_leftRows.map Grid.ofRows
private theorem box27943_13_gram15_left_eq : splitChild? row27943Orientation.signs box27943_13_gram15_run0 0 0 1 11 (34304308440278) false = box27943_13_gram15_left := by decide +kernel

private def box27943_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram15_run0 0 0 1 11 (34304308440278) true).map Grid.toRows)
private def box27943_13_gram15_right : Option (Grid 12) := box27943_13_gram15_rightRows.map Grid.ofRows
private theorem box27943_13_gram15_right_eq : splitChild? row27943Orientation.signs box27943_13_gram15_run0 0 0 1 11 (34304308440278) true = box27943_13_gram15_right := by decide +kernel

private def box27943_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram15_left.bind (run row27943Orientation.signs 32 0x81a4a8938193a1b291b2ba928472a352a2b182b152b142b1b461b2619231ba21a821b4a0ba9021303210a3b932b952a9a1b661b592a5a295a09591b3ba9392839083a863ba52a35253b182b152b180b140b1b461b261b03121b0))).map Grid.toRows)
private def box27943_13_gram16_run0 : Option (Grid 12) := box27943_13_gram16_run0Rows.map Grid.ofRows
private theorem box27943_13_gram16_run0_eq : (box27943_13_gram15_left.bind (run row27943Orientation.signs 32 0x81a4a8938193a1b291b2ba928472a352a2b182b152b142b1b461b2619231ba21a821b4a0ba9021303210a3b932b952a9a1b661b592a5a295a09591b3ba9392839083a863ba52a35253b182b152b180b140b1b461b261b03121b0)) = box27943_13_gram16_run0 := by decide +kernel

private def box27943_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram16_run0.bind (run row27943Orientation.signs 13 0x81a4a8938193a1b291b2ba928472a352a2b182b152b142b1b461))).map Grid.toRows)
private def box27943_13_gram16_run32 : Option (Grid 12) := box27943_13_gram16_run32Rows.map Grid.ofRows
private theorem box27943_13_gram16_run32_eq : (box27943_13_gram16_run0.bind (run row27943Orientation.signs 13 0x81a4a8938193a1b291b2ba928472a352a2b182b152b142b1b461)) = box27943_13_gram16_run32 := by decide +kernel

private theorem box27943_13_gram16_run : box27943_13_gram15_left.bind (run row27943Orientation.signs 45 0x81a4a8938193a1b291b2ba928472a352a2b182b152b142b1b461b2619231ba21a821b4a0ba9021303210a3b932b952a9a1b661b592a5a295a09591b3ba9392839083a863ba52a35253b182b152b180b140b1b461b261b03121b0) = box27943_13_gram16_run32 :=
  run_from_eq row27943Orientation.signs 32 13 0x81a4a8938193a1b291b2ba928472a352a2b182b152b142b1b461b2619231ba21a821b4a0ba9021303210a3b932b952a9a1b661b592a5a295a09591b3ba9392839083a863ba52a35253b182b152b180b140b1b461b261b03121b0 box27943_13_gram16_run0_eq (box27943_13_gram16_run32_eq)

def box27943_13_gram16 : Tree 12 := .close 45 0x81a4a8938193a1b291b2ba928472a352a2b182b152b142b1b461b2619231ba21a821b4a0ba9021303210a3b932b952a9a1b661b592a5a295a09591b3ba9392839083a863ba52a35253b182b152b180b140b1b461b261b03121b0
private theorem box27943_13_gram16_checked : box27943_13_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box27943_13_gram16_run (by decide +kernel)

private def box27943_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram15_right.bind (run row27943Orientation.signs 32 0xa184a874a8938193a763a1b291b273828472a352a742763263b182b152b142b18491b461b26194b0b4a094a0ba90213032b992a661b5968591b39083a26385b163b180b140b1b031))).map Grid.toRows)
private def box27943_13_gram17_run0 : Option (Grid 12) := box27943_13_gram17_run0Rows.map Grid.ofRows
private theorem box27943_13_gram17_run0_eq : (box27943_13_gram15_right.bind (run row27943Orientation.signs 32 0xa184a874a8938193a763a1b291b273828472a352a742763263b182b152b142b18491b461b26194b0b4a094a0ba90213032b992a661b5968591b39083a26385b163b180b140b1b031)) = box27943_13_gram17_run0 := by decide +kernel

private def box27943_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram17_run0.bind (run row27943Orientation.signs 4 0xa184a874a8938193))).map Grid.toRows)
private def box27943_13_gram17_run32 : Option (Grid 12) := box27943_13_gram17_run32Rows.map Grid.ofRows
private theorem box27943_13_gram17_run32_eq : (box27943_13_gram17_run0.bind (run row27943Orientation.signs 4 0xa184a874a8938193)) = box27943_13_gram17_run32 := by decide +kernel

private theorem box27943_13_gram17_run : box27943_13_gram15_right.bind (run row27943Orientation.signs 36 0xa184a874a8938193a763a1b291b273828472a352a742763263b182b152b142b18491b461b26194b0b4a094a0ba90213032b992a661b5968591b39083a26385b163b180b140b1b031) = box27943_13_gram17_run32 :=
  run_from_eq row27943Orientation.signs 32 4 0xa184a874a8938193a763a1b291b273828472a352a742763263b182b152b142b18491b461b26194b0b4a094a0ba90213032b992a661b5968591b39083a26385b163b180b140b1b031 box27943_13_gram17_run0_eq (box27943_13_gram17_run32_eq)

def box27943_13_gram17 : Tree 12 := .close 36 0xa184a874a8938193a763a1b291b273828472a352a742763263b182b152b142b18491b461b26194b0b4a094a0ba90213032b992a661b5968591b39083a26385b163b180b140b1b031
private theorem box27943_13_gram17_checked : box27943_13_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram17_run (by decide +kernel)

def box27943_13_gram15 : Tree 12 := .split 30 0x321052a9928321b0b4a0ba9032b992a6a0959283a06282b19681b2619083a26386b1632150213210819321b063b9968598b391b380b160b140b1b031 1 11 (34304308440278) box27943_13_gram16 box27943_13_gram17
private theorem box27943_13_gram15_checked : box27943_13_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram15_run box27943_13_gram15_left_eq box27943_13_gram15_right_eq box27943_13_gram16_checked box27943_13_gram17_checked

private def box27943_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram14_right.bind (run row27943Orientation.signs 32 0x428784b182b142b1b481b261b4a0ba40213032b9847692a564a3ba93a2635263a362a062763243b140b1b481b4a06320321032b952a97386847692a5a09564a3ba93a2635263a362a062ba52763286b14381508192319031803121306320321052a98193a2635263847282b142b132b16481b261923121b0632098b392b391b363b132b160b150b1b031))).map Grid.toRows)
private def box27943_13_gram18_run0 : Option (Grid 12) := box27943_13_gram18_run0Rows.map Grid.ofRows
private theorem box27943_13_gram18_run0_eq : (box27943_13_gram14_right.bind (run row27943Orientation.signs 32 0x428784b182b142b1b481b261b4a0ba40213032b9847692a564a3ba93a2635263a362a062763243b140b1b481b4a06320321032b952a97386847692a5a09564a3ba93a2635263a362a062ba52763286b14381508192319031803121306320321052a98193a2635263847282b142b132b16481b261923121b0632098b392b391b363b132b160b150b1b031)) = box27943_13_gram18_run0 := by decide +kernel

private def box27943_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram18_run0.bind (run row27943Orientation.signs 32 0x428784b182b142b1b481b261b4a0ba40213032b9847692a564a3ba93a2635263a362a062763243b140b1b481b4a06320321032b952a97386847692a5a09564a3ba93a2635263a362a062))).map Grid.toRows)
private def box27943_13_gram18_run32 : Option (Grid 12) := box27943_13_gram18_run32Rows.map Grid.ofRows
private theorem box27943_13_gram18_run32_eq : (box27943_13_gram18_run0.bind (run row27943Orientation.signs 32 0x428784b182b142b1b481b261b4a0ba40213032b9847692a564a3ba93a2635263a362a062763243b140b1b481b4a06320321032b952a97386847692a5a09564a3ba93a2635263a362a062)) = box27943_13_gram18_run32 := by decide +kernel

private def box27943_13_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram18_run32.bind (run row27943Orientation.signs 5 0x428784b182b142b1b481))).map Grid.toRows)
private def box27943_13_gram18_run64 : Option (Grid 12) := box27943_13_gram18_run64Rows.map Grid.ofRows
private theorem box27943_13_gram18_run64_eq : (box27943_13_gram18_run32.bind (run row27943Orientation.signs 5 0x428784b182b142b1b481)) = box27943_13_gram18_run64 := by decide +kernel

private theorem box27943_13_gram18_run : box27943_13_gram14_right.bind (run row27943Orientation.signs 69 0x428784b182b142b1b481b261b4a0ba40213032b9847692a564a3ba93a2635263a362a062763243b140b1b481b4a06320321032b952a97386847692a5a09564a3ba93a2635263a362a062ba52763286b14381508192319031803121306320321052a98193a2635263847282b142b132b16481b261923121b0632098b392b391b363b132b160b150b1b031) = box27943_13_gram18_run64 :=
  run_from_eq row27943Orientation.signs 32 37 0x428784b182b142b1b481b261b4a0ba40213032b9847692a564a3ba93a2635263a362a062763243b140b1b481b4a06320321032b952a97386847692a5a09564a3ba93a2635263a362a062ba52763286b14381508192319031803121306320321052a98193a2635263847282b142b132b16481b261923121b0632098b392b391b363b132b160b150b1b031 box27943_13_gram18_run0_eq (run_from_eq row27943Orientation.signs 32 5 0x428784b182b142b1b481b261b4a0ba40213032b9847692a564a3ba93a2635263a362a062763243b140b1b481b4a06320321032b952a97386847692a5a09564a3ba93a2635263a362a062 box27943_13_gram18_run32_eq (box27943_13_gram18_run64_eq))

def box27943_13_gram18 : Tree 12 := .close 69 0x428784b182b142b1b481b261b4a0ba40213032b9847692a564a3ba93a2635263a362a062763243b140b1b481b4a06320321032b952a97386847692a5a09564a3ba93a2635263a362a062ba52763286b14381508192319031803121306320321052a98193a2635263847282b142b132b16481b261923121b0632098b392b391b363b132b160b150b1b031
private theorem box27943_13_gram18_checked : box27943_13_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram18_run (by decide +kernel)

def box27943_13_gram14 : Tree 12 := .split 19 0xa253321052b1b26121b0b03163b99685b08385b17681b4818031819391b3b46191b861b581b3 3 11 (-129650994827279) box27943_13_gram15 box27943_13_gram18
private theorem box27943_13_gram14_checked : box27943_13_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram14_run box27943_13_gram14_left_eq box27943_13_gram14_right_eq box27943_13_gram15_checked box27943_13_gram18_checked

private def box27943_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram13_right.bind (run row27943Orientation.signs 32 0xa174a76464a3a76371b27382a16282b143a1b781768164818271b261b721762163212130321032b992a671a492b39683a763a2638163a162763286b12130321032b992a69683a2638163a25386b152b17681b261526121b032108163b261b051b03121b0b06150616351603163b973b861b5968585b1b781b031))).map Grid.toRows)
private def box27943_13_gram19_run0 : Option (Grid 12) := box27943_13_gram19_run0Rows.map Grid.ofRows
private theorem box27943_13_gram19_run0_eq : (box27943_13_gram13_right.bind (run row27943Orientation.signs 32 0xa174a76464a3a76371b27382a16282b143a1b781768164818271b261b721762163212130321032b992a671a492b39683a763a2638163a162763286b12130321032b992a69683a2638163a25386b152b17681b261526121b032108163b261b051b03121b0b06150616351603163b973b861b5968585b1b781b031)) = box27943_13_gram19_run0 := by decide +kernel

private def box27943_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram19_run0.bind (run row27943Orientation.signs 29 0xa174a76464a3a76371b27382a16282b143a1b781768164818271b261b721762163212130321032b992a671a492b39683a763a2638163a1627632))).map Grid.toRows)
private def box27943_13_gram19_run32 : Option (Grid 12) := box27943_13_gram19_run32Rows.map Grid.ofRows
private theorem box27943_13_gram19_run32_eq : (box27943_13_gram19_run0.bind (run row27943Orientation.signs 29 0xa174a76464a3a76371b27382a16282b143a1b781768164818271b261b721762163212130321032b992a671a492b39683a763a2638163a1627632)) = box27943_13_gram19_run32 := by decide +kernel

private theorem box27943_13_gram19_run : box27943_13_gram13_right.bind (run row27943Orientation.signs 61 0xa174a76464a3a76371b27382a16282b143a1b781768164818271b261b721762163212130321032b992a671a492b39683a763a2638163a162763286b12130321032b992a69683a2638163a25386b152b17681b261526121b032108163b261b051b03121b0b06150616351603163b973b861b5968585b1b781b031) = box27943_13_gram19_run32 :=
  run_from_eq row27943Orientation.signs 32 29 0xa174a76464a3a76371b27382a16282b143a1b781768164818271b261b721762163212130321032b992a671a492b39683a763a2638163a162763286b12130321032b992a69683a2638163a25386b152b17681b261526121b032108163b261b051b03121b0b06150616351603163b973b861b5968585b1b781b031 box27943_13_gram19_run0_eq (box27943_13_gram19_run32_eq)

def box27943_13_gram19 : Tree 12 := .close 61 0xa174a76464a3a76371b27382a16282b143a1b781768164818271b261b721762163212130321032b992a671a492b39683a763a2638163a162763286b12130321032b992a69683a2638163a25386b152b17681b261526121b032108163b261b051b03121b0b06150616351603163b973b861b5968585b1b781b031
private theorem box27943_13_gram19_checked : box27943_13_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram19_run (by decide +kernel)

def box27943_13_gram13 : Tree 12 := .split 2 0x809398b3 1 11 (40926324778229) box27943_13_gram14 box27943_13_gram19
private theorem box27943_13_gram13_checked : box27943_13_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27943_13_gram13_run box27943_13_gram13_left_eq box27943_13_gram13_right_eq box27943_13_gram14_checked box27943_13_gram19_checked

def box27943_13_gram7 : Tree 12 := .split 0 0x0 3 11 (-140980850685607) box27943_13_gram8 box27943_13_gram13
private theorem box27943_13_gram7_checked : box27943_13_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram7_run box27943_13_gram7_left_eq box27943_13_gram7_right_eq box27943_13_gram8_checked box27943_13_gram13_checked

private def box27943_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram6_right.bind (run row27943Orientation.signs 32 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b391b3a763816391b2a162b2617621b321a2b092b02130321063b992a632a6a39571a49283ba63a763a162a06276325361b261b3216021a2b02130321063b932a6a395a095968598b3ba63a253a06285b152b1b3615361b26182615261b0615061603160212130321063b932a6a395a25352b1ba817681b3615361b2612130321063b9a395968598b3a863a1638163985385b1b361536152613261b051a03121b063b98163965363b1b361b06150616351603163b973b861b5968585b1b781b031))).map Grid.toRows)
private def box27943_13_gram20_run0 : Option (Grid 12) := box27943_13_gram20_run0Rows.map Grid.ofRows
private theorem box27943_13_gram20_run0_eq : (box27943_13_gram6_right.bind (run row27943Orientation.signs 32 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b391b3a763816391b2a162b2617621b321a2b092b02130321063b992a632a6a39571a49283ba63a763a162a06276325361b261b3216021a2b02130321063b932a6a395a095968598b3ba63a253a06285b152b1b3615361b26182615261b0615061603160212130321063b932a6a395a25352b1ba817681b3615361b2612130321063b9a395968598b3a863a1638163985385b1b361536152613261b051a03121b063b98163965363b1b361b06150616351603163b973b861b5968585b1b781b031)) = box27943_13_gram20_run0 := by decide +kernel

private def box27943_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram20_run0.bind (run row27943Orientation.signs 32 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b391b3a763816391b2a162b2617621b321a2b092b02130321063b992a632a6a39571a49283ba63a763a162a06276325361b261b3216021a2b02130321063b932a6a395a095968598b3ba63a253a06285b152b1b3615361b26182615261b0615061603160212130321063b932a6a395a25352b1ba817681b3615361b26121303210))).map Grid.toRows)
private def box27943_13_gram20_run32 : Option (Grid 12) := box27943_13_gram20_run32Rows.map Grid.ofRows
private theorem box27943_13_gram20_run32_eq : (box27943_13_gram20_run0.bind (run row27943Orientation.signs 32 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b391b3a763816391b2a162b2617621b321a2b092b02130321063b992a632a6a39571a49283ba63a763a162a06276325361b261b3216021a2b02130321063b932a6a395a095968598b3ba63a253a06285b152b1b3615361b26182615261b0615061603160212130321063b932a6a395a25352b1ba817681b3615361b26121303210)) = box27943_13_gram20_run32 := by decide +kernel

private def box27943_13_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram20_run32.bind (run row27943Orientation.signs 32 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b391b3a763816391b2a162b2617621b321a2b092b02130321063b992a632a6a39571a49283ba63a763a162a06276325361b261b3216021a2b02130321063b932a6))).map Grid.toRows)
private def box27943_13_gram20_run64 : Option (Grid 12) := box27943_13_gram20_run64Rows.map Grid.ofRows
private theorem box27943_13_gram20_run64_eq : (box27943_13_gram20_run32.bind (run row27943Orientation.signs 32 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b391b3a763816391b2a162b2617621b321a2b092b02130321063b992a632a6a39571a49283ba63a763a162a06276325361b261b3216021a2b02130321063b932a6)) = box27943_13_gram20_run64 := by decide +kernel

private def box27943_13_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram20_run64.bind (run row27943Orientation.signs 15 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b3))).map Grid.toRows)
private def box27943_13_gram20_run96 : Option (Grid 12) := box27943_13_gram20_run96Rows.map Grid.ofRows
private theorem box27943_13_gram20_run96_eq : (box27943_13_gram20_run64.bind (run row27943Orientation.signs 15 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b3)) = box27943_13_gram20_run96 := by decide +kernel

private theorem box27943_13_gram20_run : box27943_13_gram6_right.bind (run row27943Orientation.signs 111 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b391b3a763816391b2a162b2617621b321a2b092b02130321063b992a632a6a39571a49283ba63a763a162a06276325361b261b3216021a2b02130321063b932a6a395a095968598b3ba63a253a06285b152b1b3615361b26182615261b0615061603160212130321063b932a6a395a25352b1ba817681b3615361b2612130321063b9a395968598b3a863a1638163985385b1b361536152613261b051a03121b063b98163965363b1b361b06150616351603163b973b861b5968585b1b781b031) = box27943_13_gram20_run96 :=
  run_from_eq row27943Orientation.signs 32 79 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b391b3a763816391b2a162b2617621b321a2b092b02130321063b992a632a6a39571a49283ba63a763a162a06276325361b261b3216021a2b02130321063b932a6a395a095968598b3ba63a253a06285b152b1b3615361b26182615261b0615061603160212130321063b932a6a395a25352b1ba817681b3615361b2612130321063b9a395968598b3a863a1638163985385b1b361536152613261b051a03121b063b98163965363b1b361b06150616351603163b973b861b5968585b1b781b031 box27943_13_gram20_run0_eq (run_from_eq row27943Orientation.signs 32 47 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b391b3a763816391b2a162b2617621b321a2b092b02130321063b992a632a6a39571a49283ba63a763a162a06276325361b261b3216021a2b02130321063b932a6a395a095968598b3ba63a253a06285b152b1b3615361b26182615261b0615061603160212130321063b932a6a395a25352b1ba817681b3615361b26121303210 box27943_13_gram20_run32_eq (run_from_eq row27943Orientation.signs 32 15 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b391b3a763816391b2a162b2617621b321a2b092b02130321063b992a632a6a39571a49283ba63a763a162a06276325361b261b3216021a2b02130321063b932a6 box27943_13_gram20_run64_eq (box27943_13_gram20_run96_eq)))

def box27943_13_gram20 : Tree 12 := .close 111 0x81b5859398b292818271b26182612130321032b992a671a498b396b392b391b3a763816391b2a162b2617621b321a2b092b02130321063b992a632a6a39571a49283ba63a763a162a06276325361b261b3216021a2b02130321063b932a6a395a095968598b3ba63a253a06285b152b1b3615361b26182615261b0615061603160212130321063b932a6a395a25352b1ba817681b3615361b2612130321063b9a395968598b3a863a1638163985385b1b361536152613261b051a03121b063b98163965363b1b361b06150616351603163b973b861b5968585b1b781b031
private theorem box27943_13_gram20_checked : box27943_13_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram20_run (by decide +kernel)

def box27943_13_gram6 : Tree 12 := .split 4 0xa895a89373b898b3 1 11 (54170357454130) box27943_13_gram7 box27943_13_gram20
private theorem box27943_13_gram6_checked : box27943_13_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_13_gram6_run box27943_13_gram6_left_eq box27943_13_gram6_right_eq box27943_13_gram7_checked box27943_13_gram20_checked

def box27943_13_gram2 : Tree 12 := .split 1 0x85b1 3 11 (-163640562402262) box27943_13_gram3 box27943_13_gram6
private theorem box27943_13_gram2_checked : box27943_13_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram2_run box27943_13_gram2_left_eq box27943_13_gram2_right_eq box27943_13_gram3_checked box27943_13_gram6_checked

private def box27943_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram1_right.bind (run row27943Orientation.signs 8 0x63b963b19681b38181b561b591b398b1))).map Grid.toRows)
private def box27943_13_gram21_run0 : Option (Grid 12) := box27943_13_gram21_run0Rows.map Grid.ofRows
private theorem box27943_13_gram21_run0_eq : (box27943_13_gram1_right.bind (run row27943Orientation.signs 8 0x63b963b19681b38181b561b591b398b1)) = box27943_13_gram21_run0 := by decide +kernel

private theorem box27943_13_gram21_run : box27943_13_gram1_right.bind (run row27943Orientation.signs 8 0x63b963b19681b38181b561b591b398b1) = box27943_13_gram21_run0 :=
  box27943_13_gram21_run0_eq

def box27943_13_gram21 : Tree 12 := .close 8 0x63b963b19681b38181b561b591b398b1
private theorem box27943_13_gram21_checked : box27943_13_gram21.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram21_run (by decide +kernel)

def box27943_13_gram1 : Tree 12 := .split 4 0xa153a395a3b9b183 1 11 (80658422805933) box27943_13_gram2 box27943_13_gram21
private theorem box27943_13_gram1_checked : box27943_13_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram1_run box27943_13_gram1_left_eq box27943_13_gram1_right_eq box27943_13_gram2_checked box27943_13_gram21_checked

private def box27943_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram0_right.bind (run row27943Orientation.signs 2 0x98b3b093))).map Grid.toRows)
private def box27943_13_gram22_run0 : Option (Grid 12) := box27943_13_gram22_run0Rows.map Grid.ofRows
private theorem box27943_13_gram22_run0_eq : (box27943_13_gram0_right.bind (run row27943Orientation.signs 2 0x98b3b093)) = box27943_13_gram22_run0 := by decide +kernel

private theorem box27943_13_gram22_run : box27943_13_gram0_right.bind (run row27943Orientation.signs 2 0x98b3b093) = box27943_13_gram22_run0 :=
  box27943_13_gram22_run0_eq

private def box27943_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram22_run0 0 0 1 11 (86180356310133) false).map Grid.toRows)
private def box27943_13_gram22_left : Option (Grid 12) := box27943_13_gram22_leftRows.map Grid.ofRows
private theorem box27943_13_gram22_left_eq : splitChild? row27943Orientation.signs box27943_13_gram22_run0 0 0 1 11 (86180356310133) false = box27943_13_gram22_left := by decide +kernel

private def box27943_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram22_run0 0 0 1 11 (86180356310133) true).map Grid.toRows)
private def box27943_13_gram22_right : Option (Grid 12) := box27943_13_gram22_rightRows.map Grid.ofRows
private theorem box27943_13_gram22_right_eq : splitChild? row27943Orientation.signs box27943_13_gram22_run0 0 0 1 11 (86180356310133) true = box27943_13_gram22_right := by decide +kernel

private def box27943_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram22_left.bind (run row27943Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27943_13_gram23_run0 : Option (Grid 12) := box27943_13_gram23_run0Rows.map Grid.ofRows
private theorem box27943_13_gram23_run0_eq : (box27943_13_gram22_left.bind (run row27943Orientation.signs 1 0xb051)) = box27943_13_gram23_run0 := by decide +kernel

private theorem box27943_13_gram23_run : box27943_13_gram22_left.bind (run row27943Orientation.signs 1 0xb051) = box27943_13_gram23_run0 :=
  box27943_13_gram23_run0_eq

private def box27943_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram23_run0 0 0 3 11 (-73001715535640) false).map Grid.toRows)
private def box27943_13_gram23_left : Option (Grid 12) := box27943_13_gram23_leftRows.map Grid.ofRows
private theorem box27943_13_gram23_left_eq : splitChild? row27943Orientation.signs box27943_13_gram23_run0 0 0 3 11 (-73001715535640) false = box27943_13_gram23_left := by decide +kernel

private def box27943_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram23_run0 0 0 3 11 (-73001715535640) true).map Grid.toRows)
private def box27943_13_gram23_right : Option (Grid 12) := box27943_13_gram23_rightRows.map Grid.ofRows
private theorem box27943_13_gram23_right_eq : splitChild? row27943Orientation.signs box27943_13_gram23_run0 0 0 3 11 (-73001715535640) true = box27943_13_gram23_right := by decide +kernel

private theorem box27943_13_gram24_run : box27943_13_gram23_left.bind (run row27943Orientation.signs 0 0x0) = box27943_13_gram23_left :=
  run_from_zero row27943Orientation.signs 0 box27943_13_gram23_left

private def box27943_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram23_left 0 0 1 11 (56931324206230) false).map Grid.toRows)
private def box27943_13_gram24_left : Option (Grid 12) := box27943_13_gram24_leftRows.map Grid.ofRows
private theorem box27943_13_gram24_left_eq : splitChild? row27943Orientation.signs box27943_13_gram23_left 0 0 1 11 (56931324206230) false = box27943_13_gram24_left := by decide +kernel

private def box27943_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram23_left 0 0 1 11 (56931324206230) true).map Grid.toRows)
private def box27943_13_gram24_right : Option (Grid 12) := box27943_13_gram24_rightRows.map Grid.ofRows
private theorem box27943_13_gram24_right_eq : splitChild? row27943Orientation.signs box27943_13_gram23_left 0 0 1 11 (56931324206230) true = box27943_13_gram24_right := by decide +kernel

private theorem box27943_13_gram25_run : box27943_13_gram24_left.bind (run row27943Orientation.signs 0 0x0) = box27943_13_gram24_left :=
  run_from_zero row27943Orientation.signs 0 box27943_13_gram24_left

private def box27943_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram24_left 0 0 3 11 (-95661427252296) false).map Grid.toRows)
private def box27943_13_gram25_left : Option (Grid 12) := box27943_13_gram25_leftRows.map Grid.ofRows
private theorem box27943_13_gram25_left_eq : splitChild? row27943Orientation.signs box27943_13_gram24_left 0 0 3 11 (-95661427252296) false = box27943_13_gram25_left := by decide +kernel

private def box27943_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram24_left 0 0 3 11 (-95661427252296) true).map Grid.toRows)
private def box27943_13_gram25_right : Option (Grid 12) := box27943_13_gram25_rightRows.map Grid.ofRows
private theorem box27943_13_gram25_right_eq : splitChild? row27943Orientation.signs box27943_13_gram24_left 0 0 3 11 (-95661427252296) true = box27943_13_gram25_right := by decide +kernel

private def box27943_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram25_left.bind (run row27943Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27943_13_gram26_run0 : Option (Grid 12) := box27943_13_gram26_run0Rows.map Grid.ofRows
private theorem box27943_13_gram26_run0_eq : (box27943_13_gram25_left.bind (run row27943Orientation.signs 1 0x98b3)) = box27943_13_gram26_run0 := by decide +kernel

private theorem box27943_13_gram26_run : box27943_13_gram25_left.bind (run row27943Orientation.signs 1 0x98b3) = box27943_13_gram26_run0 :=
  box27943_13_gram26_run0_eq

private def box27943_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram26_run0 0 0 1 11 (42306808154279) false).map Grid.toRows)
private def box27943_13_gram26_left : Option (Grid 12) := box27943_13_gram26_leftRows.map Grid.ofRows
private theorem box27943_13_gram26_left_eq : splitChild? row27943Orientation.signs box27943_13_gram26_run0 0 0 1 11 (42306808154279) false = box27943_13_gram26_left := by decide +kernel

private def box27943_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_13_gram26_run0 0 0 1 11 (42306808154279) true).map Grid.toRows)
private def box27943_13_gram26_right : Option (Grid 12) := box27943_13_gram26_rightRows.map Grid.ofRows
private theorem box27943_13_gram26_right_eq : splitChild? row27943Orientation.signs box27943_13_gram26_run0 0 0 1 11 (42306808154279) true = box27943_13_gram26_right := by decide +kernel

private def box27943_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram26_left.bind (run row27943Orientation.signs 27 0x10b3b062b032603232b1b261b231b3212130321061b332b121306320321063b132b160b1b26121b063b961b5968560b285b1b051b031))).map Grid.toRows)
private def box27943_13_gram27_run0 : Option (Grid 12) := box27943_13_gram27_run0Rows.map Grid.ofRows
private theorem box27943_13_gram27_run0_eq : (box27943_13_gram26_left.bind (run row27943Orientation.signs 27 0x10b3b062b032603232b1b261b231b3212130321061b332b121306320321063b132b160b1b26121b063b961b5968560b285b1b051b031)) = box27943_13_gram27_run0 := by decide +kernel

private theorem box27943_13_gram27_run : box27943_13_gram26_left.bind (run row27943Orientation.signs 27 0x10b3b062b032603232b1b261b231b3212130321061b332b121306320321063b132b160b1b26121b063b961b5968560b285b1b051b031) = box27943_13_gram27_run0 :=
  box27943_13_gram27_run0_eq

def box27943_13_gram27 : Tree 12 := .close 27 0x10b3b062b032603232b1b261b231b3212130321061b332b121306320321063b132b160b1b26121b063b961b5968560b285b1b051b031
private theorem box27943_13_gram27_checked : box27943_13_gram27.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27943_13_gram27_run (by decide +kernel)

private def box27943_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram26_right.bind (run row27943Orientation.signs 11 0xb653b35153b663b5635163b953b861b59685859385b1))).map Grid.toRows)
private def box27943_13_gram28_run0 : Option (Grid 12) := box27943_13_gram28_run0Rows.map Grid.ofRows
private theorem box27943_13_gram28_run0_eq : (box27943_13_gram26_right.bind (run row27943Orientation.signs 11 0xb653b35153b663b5635163b953b861b59685859385b1)) = box27943_13_gram28_run0 := by decide +kernel

private theorem box27943_13_gram28_run : box27943_13_gram26_right.bind (run row27943Orientation.signs 11 0xb653b35153b663b5635163b953b861b59685859385b1) = box27943_13_gram28_run0 :=
  box27943_13_gram28_run0_eq

def box27943_13_gram28 : Tree 12 := .close 11 0xb653b35153b663b5635163b953b861b59685859385b1
private theorem box27943_13_gram28_checked : box27943_13_gram28.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram28_run (by decide +kernel)

def box27943_13_gram26 : Tree 12 := .split 1 0x98b3 1 11 (42306808154279) box27943_13_gram27 box27943_13_gram28
private theorem box27943_13_gram26_checked : box27943_13_gram26.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram26_run box27943_13_gram26_left_eq box27943_13_gram26_right_eq box27943_13_gram27_checked box27943_13_gram28_checked

private def box27943_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram25_right.bind (run row27943Orientation.signs 9 0x53b663b56320321063b821b360b232b1b031))).map Grid.toRows)
private def box27943_13_gram29_run0 : Option (Grid 12) := box27943_13_gram29_run0Rows.map Grid.ofRows
private theorem box27943_13_gram29_run0_eq : (box27943_13_gram25_right.bind (run row27943Orientation.signs 9 0x53b663b56320321063b821b360b232b1b031)) = box27943_13_gram29_run0 := by decide +kernel

private theorem box27943_13_gram29_run : box27943_13_gram25_right.bind (run row27943Orientation.signs 9 0x53b663b56320321063b821b360b232b1b031) = box27943_13_gram29_run0 :=
  box27943_13_gram29_run0_eq

def box27943_13_gram29 : Tree 12 := .close 9 0x53b663b56320321063b821b360b232b1b031
private theorem box27943_13_gram29_checked : box27943_13_gram29.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram29_run (by decide +kernel)

def box27943_13_gram25 : Tree 12 := .split 0 0x0 3 11 (-95661427252296) box27943_13_gram26 box27943_13_gram29
private theorem box27943_13_gram25_checked : box27943_13_gram25.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram25_run box27943_13_gram25_left_eq box27943_13_gram25_right_eq box27943_13_gram26_checked box27943_13_gram29_checked

private def box27943_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram24_right.bind (run row27943Orientation.signs 12 0x53b663b5b36563b953b6b3659683635163b961b5968585b1))).map Grid.toRows)
private def box27943_13_gram30_run0 : Option (Grid 12) := box27943_13_gram30_run0Rows.map Grid.ofRows
private theorem box27943_13_gram30_run0_eq : (box27943_13_gram24_right.bind (run row27943Orientation.signs 12 0x53b663b5b36563b953b6b3659683635163b961b5968585b1)) = box27943_13_gram30_run0 := by decide +kernel

private theorem box27943_13_gram30_run : box27943_13_gram24_right.bind (run row27943Orientation.signs 12 0x53b663b5b36563b953b6b3659683635163b961b5968585b1) = box27943_13_gram30_run0 :=
  box27943_13_gram30_run0_eq

def box27943_13_gram30 : Tree 12 := .close 12 0x53b663b5b36563b953b6b3659683635163b961b5968585b1
private theorem box27943_13_gram30_checked : box27943_13_gram30.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram30_run (by decide +kernel)

def box27943_13_gram24 : Tree 12 := .split 0 0x0 1 11 (56931324206230) box27943_13_gram25 box27943_13_gram30
private theorem box27943_13_gram24_checked : box27943_13_gram24.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram24_run box27943_13_gram24_left_eq box27943_13_gram24_right_eq box27943_13_gram25_checked box27943_13_gram30_checked

private def box27943_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram23_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093))).map Grid.toRows)
private def box27943_13_gram31_run0 : Option (Grid 12) := box27943_13_gram31_run0Rows.map Grid.ofRows
private theorem box27943_13_gram31_run0_eq : (box27943_13_gram23_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093)) = box27943_13_gram31_run0 := by decide +kernel

private theorem box27943_13_gram31_run : box27943_13_gram23_right.bind (run row27943Orientation.signs 8 0x632063b560b232b1b03121b063b8b093) = box27943_13_gram31_run0 :=
  box27943_13_gram31_run0_eq

def box27943_13_gram31 : Tree 12 := .close 8 0x632063b560b232b1b03121b063b8b093
private theorem box27943_13_gram31_checked : box27943_13_gram31.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram31_run (by decide +kernel)

def box27943_13_gram23 : Tree 12 := .split 1 0xb051 3 11 (-73001715535640) box27943_13_gram24 box27943_13_gram31
private theorem box27943_13_gram23_checked : box27943_13_gram23.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box27943_13_gram23_run box27943_13_gram23_left_eq box27943_13_gram23_right_eq box27943_13_gram24_checked box27943_13_gram31_checked

private def box27943_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_13_gram22_right.bind (run row27943Orientation.signs 8 0x81b58593985385b1b16581b561b5b185))).map Grid.toRows)
private def box27943_13_gram32_run0 : Option (Grid 12) := box27943_13_gram32_run0Rows.map Grid.ofRows
private theorem box27943_13_gram32_run0_eq : (box27943_13_gram22_right.bind (run row27943Orientation.signs 8 0x81b58593985385b1b16581b561b5b185)) = box27943_13_gram32_run0 := by decide +kernel

private theorem box27943_13_gram32_run : box27943_13_gram22_right.bind (run row27943Orientation.signs 8 0x81b58593985385b1b16581b561b5b185) = box27943_13_gram32_run0 :=
  box27943_13_gram32_run0_eq

def box27943_13_gram32 : Tree 12 := .close 8 0x81b58593985385b1b16581b561b5b185
private theorem box27943_13_gram32_checked : box27943_13_gram32.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27943_13_gram32_run (by decide +kernel)

def box27943_13_gram22 : Tree 12 := .split 2 0x98b3b093 1 11 (86180356310133) box27943_13_gram23 box27943_13_gram32
private theorem box27943_13_gram22_checked : box27943_13_gram22.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_13_gram22_run box27943_13_gram22_left_eq box27943_13_gram22_right_eq box27943_13_gram23_checked box27943_13_gram32_checked

def box27943_13_gram0 : Tree 12 := .split 6 0x21303210213032102130b781 3 11 (-118321138968951) box27943_13_gram1 box27943_13_gram22
private theorem box27943_13_gram0_checked : box27943_13_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_13_start = true :=
  Tree.checkToFrom_split_eq box27943_13_gram0_run box27943_13_gram0_left_eq box27943_13_gram0_right_eq box27943_13_gram1_checked box27943_13_gram22_checked

def box27943_13 : CoherenceTree 12 := .box box27943_13_gram0

theorem box27943_13_checked : box27943_13.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27943_13_gram0)
    box27943_13_start_eq box27943_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
