module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12107_1_start : Option (Grid 12) := box12107_1_startRows.map Grid.ofRows
private theorem box12107_1_start_eq : (some (angleStart row12107Pattern row12107Cuts (204157319045446, 204526754952379))) = box12107_1_start := by decide +kernel

private def box12107_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_1_start.bind (run row12107Orientation.signs 22 0x4031213043103210b3a792b6b296403121303210a3b7b3a792b6b296849143912130a3b792b6b29661949174))).map Grid.toRows)
private def box12107_1_gram0_run0 : Option (Grid 12) := box12107_1_gram0_run0Rows.map Grid.ofRows
private theorem box12107_1_gram0_run0_eq : (box12107_1_start.bind (run row12107Orientation.signs 22 0x4031213043103210b3a792b6b296403121303210a3b7b3a792b6b296849143912130a3b792b6b29661949174)) = box12107_1_gram0_run0 := by decide +kernel

private theorem box12107_1_gram0_run : box12107_1_start.bind (run row12107Orientation.signs 22 0x4031213043103210b3a792b6b296403121303210a3b7b3a792b6b296849143912130a3b792b6b29661949174) = box12107_1_gram0_run0 :=
  box12107_1_gram0_run0_eq

private def box12107_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_1_gram0_run0 0 0 4 8 (121815948249721) false).map Grid.toRows)
private def box12107_1_gram0_left : Option (Grid 12) := box12107_1_gram0_leftRows.map Grid.ofRows
private theorem box12107_1_gram0_left_eq : splitChild? row12107Orientation.signs box12107_1_gram0_run0 0 0 4 8 (121815948249721) false = box12107_1_gram0_left := by decide +kernel

private def box12107_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_1_gram0_run0 0 0 4 8 (121815948249721) true).map Grid.toRows)
private def box12107_1_gram0_right : Option (Grid 12) := box12107_1_gram0_rightRows.map Grid.ofRows
private theorem box12107_1_gram0_right_eq : splitChild? row12107Orientation.signs box12107_1_gram0_run0 0 0 4 8 (121815948249721) true = box12107_1_gram0_right := by decide +kernel

private def box12107_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_1_gram0_left.bind (run row12107Orientation.signs 13 0x923121303210219792b6b2969271934172304310708440314310))).map Grid.toRows)
private def box12107_1_gram1_run0 : Option (Grid 12) := box12107_1_gram1_run0Rows.map Grid.ofRows
private theorem box12107_1_gram1_run0_eq : (box12107_1_gram0_left.bind (run row12107Orientation.signs 13 0x923121303210219792b6b2969271934172304310708440314310)) = box12107_1_gram1_run0 := by decide +kernel

private theorem box12107_1_gram1_run : box12107_1_gram0_left.bind (run row12107Orientation.signs 13 0x923121303210219792b6b2969271934172304310708440314310) = box12107_1_gram1_run0 :=
  box12107_1_gram1_run0_eq

def box12107_1_gram1 : Tree 12 := .close 13 0x923121303210219792b6b2969271934172304310708440314310
private theorem box12107_1_gram1_checked : box12107_1_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box12107_1_gram1_run (by decide +kernel)

private def box12107_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_1_gram0_right.bind (run row12107Orientation.signs 12 0x431040314310b0984031431090414031431040314310b4a8))).map Grid.toRows)
private def box12107_1_gram2_run0 : Option (Grid 12) := box12107_1_gram2_run0Rows.map Grid.ofRows
private theorem box12107_1_gram2_run0_eq : (box12107_1_gram0_right.bind (run row12107Orientation.signs 12 0x431040314310b0984031431090414031431040314310b4a8)) = box12107_1_gram2_run0 := by decide +kernel

private theorem box12107_1_gram2_run : box12107_1_gram0_right.bind (run row12107Orientation.signs 12 0x431040314310b0984031431090414031431040314310b4a8) = box12107_1_gram2_run0 :=
  box12107_1_gram2_run0_eq

private def box12107_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_1_gram2_run0 0 0 4 11 (-134075006375210) false).map Grid.toRows)
private def box12107_1_gram2_left : Option (Grid 12) := box12107_1_gram2_leftRows.map Grid.ofRows
private theorem box12107_1_gram2_left_eq : splitChild? row12107Orientation.signs box12107_1_gram2_run0 0 0 4 11 (-134075006375210) false = box12107_1_gram2_left := by decide +kernel

private def box12107_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_1_gram2_run0 0 0 4 11 (-134075006375210) true).map Grid.toRows)
private def box12107_1_gram2_right : Option (Grid 12) := box12107_1_gram2_rightRows.map Grid.ofRows
private theorem box12107_1_gram2_right_eq : splitChild? row12107Orientation.signs box12107_1_gram2_run0 0 0 4 11 (-134075006375210) true = box12107_1_gram2_right := by decide +kernel

private def box12107_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_1_gram2_left.bind (run row12107Orientation.signs 6 0x439142969174a96474ba64b9))).map Grid.toRows)
private def box12107_1_gram3_run0 : Option (Grid 12) := box12107_1_gram3_run0Rows.map Grid.ofRows
private theorem box12107_1_gram3_run0_eq : (box12107_1_gram2_left.bind (run row12107Orientation.signs 6 0x439142969174a96474ba64b9)) = box12107_1_gram3_run0 := by decide +kernel

private theorem box12107_1_gram3_run : box12107_1_gram2_left.bind (run row12107Orientation.signs 6 0x439142969174a96474ba64b9) = box12107_1_gram3_run0 :=
  box12107_1_gram3_run0_eq

private def box12107_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_1_gram3_run0 0 0 4 8 (163171351601050) false).map Grid.toRows)
private def box12107_1_gram3_left : Option (Grid 12) := box12107_1_gram3_leftRows.map Grid.ofRows
private theorem box12107_1_gram3_left_eq : splitChild? row12107Orientation.signs box12107_1_gram3_run0 0 0 4 8 (163171351601050) false = box12107_1_gram3_left := by decide +kernel

private def box12107_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_1_gram3_run0 0 0 4 8 (163171351601050) true).map Grid.toRows)
private def box12107_1_gram3_right : Option (Grid 12) := box12107_1_gram3_rightRows.map Grid.ofRows
private theorem box12107_1_gram3_right_eq : splitChild? row12107Orientation.signs box12107_1_gram3_run0 0 0 4 8 (163171351601050) true = box12107_1_gram3_right := by decide +kernel

private def box12107_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_1_gram3_left.bind (run row12107Orientation.signs 1 0x6084))).map Grid.toRows)
private def box12107_1_gram4_run0 : Option (Grid 12) := box12107_1_gram4_run0Rows.map Grid.ofRows
private theorem box12107_1_gram4_run0_eq : (box12107_1_gram3_left.bind (run row12107Orientation.signs 1 0x6084)) = box12107_1_gram4_run0 := by decide +kernel

private theorem box12107_1_gram4_run : box12107_1_gram3_left.bind (run row12107Orientation.signs 1 0x6084) = box12107_1_gram4_run0 :=
  box12107_1_gram4_run0_eq

private def box12107_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_1_gram4_run0 0 0 4 11 (-169300880663795) false).map Grid.toRows)
private def box12107_1_gram4_left : Option (Grid 12) := box12107_1_gram4_leftRows.map Grid.ofRows
private theorem box12107_1_gram4_left_eq : splitChild? row12107Orientation.signs box12107_1_gram4_run0 0 0 4 11 (-169300880663795) false = box12107_1_gram4_left := by decide +kernel

private def box12107_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_1_gram4_run0 0 0 4 11 (-169300880663795) true).map Grid.toRows)
private def box12107_1_gram4_right : Option (Grid 12) := box12107_1_gram4_rightRows.map Grid.ofRows
private theorem box12107_1_gram4_right_eq : splitChild? row12107Orientation.signs box12107_1_gram4_run0 0 0 4 11 (-169300880663795) true = box12107_1_gram4_right := by decide +kernel

private def box12107_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_1_gram4_left.bind (run row12107Orientation.signs 22 0x621021b992b6b296b196b1a461a460a49174a0749271a04121306120321074ba64b9a197219772b6a9b476b4))).map Grid.toRows)
private def box12107_1_gram5_run0 : Option (Grid 12) := box12107_1_gram5_run0Rows.map Grid.ofRows
private theorem box12107_1_gram5_run0_eq : (box12107_1_gram4_left.bind (run row12107Orientation.signs 22 0x621021b992b6b296b196b1a461a460a49174a0749271a04121306120321074ba64b9a197219772b6a9b476b4)) = box12107_1_gram5_run0 := by decide +kernel

private theorem box12107_1_gram5_run : box12107_1_gram4_left.bind (run row12107Orientation.signs 22 0x621021b992b6b296b196b1a461a460a49174a0749271a04121306120321074ba64b9a197219772b6a9b476b4) = box12107_1_gram5_run0 :=
  box12107_1_gram5_run0_eq

def box12107_1_gram5 : Tree 12 := .close 22 0x621021b992b6b296b196b1a461a460a49174a0749271a04121306120321074ba64b9a197219772b6a9b476b4
private theorem box12107_1_gram5_checked : box12107_1_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box12107_1_gram5_run (by decide +kernel)

private def box12107_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_1_gram4_right.bind (run row12107Orientation.signs 10 0x6120219772b676b461a4917474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_1_gram6_run0 : Option (Grid 12) := box12107_1_gram6_run0Rows.map Grid.ofRows
private theorem box12107_1_gram6_run0_eq : (box12107_1_gram4_right.bind (run row12107Orientation.signs 10 0x6120219772b676b461a4917474ba64b9a197a9b4)) = box12107_1_gram6_run0 := by decide +kernel

private theorem box12107_1_gram6_run : box12107_1_gram4_right.bind (run row12107Orientation.signs 10 0x6120219772b676b461a4917474ba64b9a197a9b4) = box12107_1_gram6_run0 :=
  box12107_1_gram6_run0_eq

def box12107_1_gram6 : Tree 12 := .close 10 0x6120219772b676b461a4917474ba64b9a197a9b4
private theorem box12107_1_gram6_checked : box12107_1_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_1_gram6_run (by decide +kernel)

def box12107_1_gram4 : Tree 12 := .split 1 0x6084 4 11 (-169300880663795) box12107_1_gram5 box12107_1_gram6
private theorem box12107_1_gram4_checked : box12107_1_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box12107_1_gram4_run box12107_1_gram4_left_eq box12107_1_gram4_right_eq box12107_1_gram5_checked box12107_1_gram6_checked

private def box12107_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_1_gram3_right.bind (run row12107Orientation.signs 20 0x72545480421050b875a860a4a074b05487ba50b85498a0858794a864b05493414031958054808640))).map Grid.toRows)
private def box12107_1_gram7_run0 : Option (Grid 12) := box12107_1_gram7_run0Rows.map Grid.ofRows
private theorem box12107_1_gram7_run0_eq : (box12107_1_gram3_right.bind (run row12107Orientation.signs 20 0x72545480421050b875a860a4a074b05487ba50b85498a0858794a864b05493414031958054808640)) = box12107_1_gram7_run0 := by decide +kernel

private theorem box12107_1_gram7_run : box12107_1_gram3_right.bind (run row12107Orientation.signs 20 0x72545480421050b875a860a4a074b05487ba50b85498a0858794a864b05493414031958054808640) = box12107_1_gram7_run0 :=
  box12107_1_gram7_run0_eq

private def box12107_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_1_gram7_run0 0 0 4 11 (-169300880663795) false).map Grid.toRows)
private def box12107_1_gram7_left : Option (Grid 12) := box12107_1_gram7_leftRows.map Grid.ofRows
private theorem box12107_1_gram7_left_eq : splitChild? row12107Orientation.signs box12107_1_gram7_run0 0 0 4 11 (-169300880663795) false = box12107_1_gram7_left := by decide +kernel

private def box12107_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_1_gram7_run0 0 0 4 11 (-169300880663795) true).map Grid.toRows)
private def box12107_1_gram7_right : Option (Grid 12) := box12107_1_gram7_rightRows.map Grid.ofRows
private theorem box12107_1_gram7_right_eq : splitChild? row12107Orientation.signs box12107_1_gram7_run0 0 0 4 11 (-169300880663795) true = box12107_1_gram7_right := by decide +kernel

private def box12107_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_1_gram7_left.bind (run row12107Orientation.signs 18 0x21b992b6b296b196b1a461a4a1749174923121306120321074baa197219772b6a9b476b4))).map Grid.toRows)
private def box12107_1_gram8_run0 : Option (Grid 12) := box12107_1_gram8_run0Rows.map Grid.ofRows
private theorem box12107_1_gram8_run0_eq : (box12107_1_gram7_left.bind (run row12107Orientation.signs 18 0x21b992b6b296b196b1a461a4a1749174923121306120321074baa197219772b6a9b476b4)) = box12107_1_gram8_run0 := by decide +kernel

private theorem box12107_1_gram8_run : box12107_1_gram7_left.bind (run row12107Orientation.signs 18 0x21b992b6b296b196b1a461a4a1749174923121306120321074baa197219772b6a9b476b4) = box12107_1_gram8_run0 :=
  box12107_1_gram8_run0_eq

def box12107_1_gram8 : Tree 12 := .close 18 0x21b992b6b296b196b1a461a4a1749174923121306120321074baa197219772b6a9b476b4
private theorem box12107_1_gram8_checked : box12107_1_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box12107_1_gram8_run (by decide +kernel)

private def box12107_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_1_gram7_right.bind (run row12107Orientation.signs 11 0x6120219772b676b460a491746174a074725474ba64b9))).map Grid.toRows)
private def box12107_1_gram9_run0 : Option (Grid 12) := box12107_1_gram9_run0Rows.map Grid.ofRows
private theorem box12107_1_gram9_run0_eq : (box12107_1_gram7_right.bind (run row12107Orientation.signs 11 0x6120219772b676b460a491746174a074725474ba64b9)) = box12107_1_gram9_run0 := by decide +kernel

private theorem box12107_1_gram9_run : box12107_1_gram7_right.bind (run row12107Orientation.signs 11 0x6120219772b676b460a491746174a074725474ba64b9) = box12107_1_gram9_run0 :=
  box12107_1_gram9_run0_eq

def box12107_1_gram9 : Tree 12 := .close 11 0x6120219772b676b460a491746174a074725474ba64b9
private theorem box12107_1_gram9_checked : box12107_1_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box12107_1_gram9_run (by decide +kernel)

def box12107_1_gram7 : Tree 12 := .split 20 0x72545480421050b875a860a4a074b05487ba50b85498a0858794a864b05493414031958054808640 4 11 (-169300880663795) box12107_1_gram8 box12107_1_gram9
private theorem box12107_1_gram7_checked : box12107_1_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box12107_1_gram7_run box12107_1_gram7_left_eq box12107_1_gram7_right_eq box12107_1_gram8_checked box12107_1_gram9_checked

def box12107_1_gram3 : Tree 12 := .split 6 0x439142969174a96474ba64b9 4 8 (163171351601050) box12107_1_gram4 box12107_1_gram7
private theorem box12107_1_gram3_checked : box12107_1_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12107_1_gram3_run box12107_1_gram3_left_eq box12107_1_gram3_right_eq box12107_1_gram4_checked box12107_1_gram7_checked

private def box12107_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_1_gram2_right.bind (run row12107Orientation.signs 24 0x3210219792b672b632b6b37663749174637176417640b230612074ba64b96397619776b4b084b48084ba74ba64b9b084))).map Grid.toRows)
private def box12107_1_gram10_run0 : Option (Grid 12) := box12107_1_gram10_run0Rows.map Grid.ofRows
private theorem box12107_1_gram10_run0_eq : (box12107_1_gram2_right.bind (run row12107Orientation.signs 24 0x3210219792b672b632b6b37663749174637176417640b230612074ba64b96397619776b4b084b48084ba74ba64b9b084)) = box12107_1_gram10_run0 := by decide +kernel

private theorem box12107_1_gram10_run : box12107_1_gram2_right.bind (run row12107Orientation.signs 24 0x3210219792b672b632b6b37663749174637176417640b230612074ba64b96397619776b4b084b48084ba74ba64b9b084) = box12107_1_gram10_run0 :=
  box12107_1_gram10_run0_eq

def box12107_1_gram10 : Tree 12 := .close 24 0x3210219792b672b632b6b37663749174637176417640b230612074ba64b96397619776b4b084b48084ba74ba64b9b084
private theorem box12107_1_gram10_checked : box12107_1_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box12107_1_gram10_run (by decide +kernel)

def box12107_1_gram2 : Tree 12 := .split 12 0x431040314310b0984031431090414031431040314310b4a8 4 11 (-134075006375210) box12107_1_gram3 box12107_1_gram10
private theorem box12107_1_gram2_checked : box12107_1_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_1_gram2_run box12107_1_gram2_left_eq box12107_1_gram2_right_eq box12107_1_gram3_checked box12107_1_gram10_checked

def box12107_1_gram0 : Tree 12 := .split 22 0x4031213043103210b3a792b6b296403121303210a3b7b3a792b6b296849143912130a3b792b6b29661949174 4 8 (121815948249721) box12107_1_gram1 box12107_1_gram2
private theorem box12107_1_gram0_checked : box12107_1_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_1_start = true :=
  Tree.checkToFrom_split_eq box12107_1_gram0_run box12107_1_gram0_left_eq box12107_1_gram0_right_eq box12107_1_gram1_checked box12107_1_gram2_checked

def box12107_1 : CoherenceTree 12 := .box box12107_1_gram0

theorem box12107_1_checked : box12107_1.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12107_1_gram0)
    box12107_1_start_eq box12107_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
