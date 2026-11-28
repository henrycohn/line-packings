module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box13233_0_start : Option (Grid 12) := box13233_0_startRows.map Grid.ofRows
private theorem box13233_0_start_eq : (some (angleStart row13233Pattern row13233Cuts (203787883138514, 204157319045446))) = box13233_0_start := by decide +kernel

private def box13233_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_0_start.bind (run row13233Orientation.signs 12 0x2130321021303210a971b741b041b1979174403121303210))).map Grid.toRows)
private def box13233_0_gram0_run0 : Option (Grid 12) := box13233_0_gram0_run0Rows.map Grid.ofRows
private theorem box13233_0_gram0_run0_eq : (box13233_0_start.bind (run row13233Orientation.signs 12 0x2130321021303210a971b741b041b1979174403121303210)) = box13233_0_gram0_run0 := by decide +kernel

private theorem box13233_0_gram0_run : box13233_0_start.bind (run row13233Orientation.signs 12 0x2130321021303210a971b741b041b1979174403121303210) = box13233_0_gram0_run0 :=
  box13233_0_gram0_run0_eq

private def box13233_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_0_gram0_run0 0 0 4 8 (108883598559678) false).map Grid.toRows)
private def box13233_0_gram0_left : Option (Grid 12) := box13233_0_gram0_leftRows.map Grid.ofRows
private theorem box13233_0_gram0_left_eq : splitChild? row13233Orientation.signs box13233_0_gram0_run0 0 0 4 8 (108883598559678) false = box13233_0_gram0_left := by decide +kernel

private def box13233_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_0_gram0_run0 0 0 4 8 (108883598559678) true).map Grid.toRows)
private def box13233_0_gram0_right : Option (Grid 12) := box13233_0_gram0_rightRows.map Grid.ofRows
private theorem box13233_0_gram0_right_eq : splitChild? row13233Orientation.signs box13233_0_gram0_run0 0 0 4 8 (108883598559678) true = box13233_0_gram0_right := by decide +kernel

private def box13233_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_0_gram0_left.bind (run row13233Orientation.signs 9 0x304143877483847343104031431040314387))).map Grid.toRows)
private def box13233_0_gram1_run0 : Option (Grid 12) := box13233_0_gram1_run0Rows.map Grid.ofRows
private theorem box13233_0_gram1_run0_eq : (box13233_0_gram0_left.bind (run row13233Orientation.signs 9 0x304143877483847343104031431040314387)) = box13233_0_gram1_run0 := by decide +kernel

private theorem box13233_0_gram1_run : box13233_0_gram0_left.bind (run row13233Orientation.signs 9 0x304143877483847343104031431040314387) = box13233_0_gram1_run0 :=
  box13233_0_gram1_run0_eq

def box13233_0_gram1 : Tree 12 := .close 9 0x304143877483847343104031431040314387
private theorem box13233_0_gram1_checked : box13233_0_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box13233_0_gram1_run (by decide +kernel)

private def box13233_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_0_gram0_right.bind (run row13233Orientation.signs 2 0x64a8a894))).map Grid.toRows)
private def box13233_0_gram2_run0 : Option (Grid 12) := box13233_0_gram2_run0Rows.map Grid.ofRows
private theorem box13233_0_gram2_run0_eq : (box13233_0_gram0_right.bind (run row13233Orientation.signs 2 0x64a8a894)) = box13233_0_gram2_run0 := by decide +kernel

private theorem box13233_0_gram2_run : box13233_0_gram0_right.bind (run row13233Orientation.signs 2 0x64a8a894) = box13233_0_gram2_run0 :=
  box13233_0_gram2_run0_eq

private def box13233_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_0_gram2_run0 0 0 8 10 (-61052993708142) false).map Grid.toRows)
private def box13233_0_gram2_left : Option (Grid 12) := box13233_0_gram2_leftRows.map Grid.ofRows
private theorem box13233_0_gram2_left_eq : splitChild? row13233Orientation.signs box13233_0_gram2_run0 0 0 8 10 (-61052993708142) false = box13233_0_gram2_left := by decide +kernel

private def box13233_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_0_gram2_run0 0 0 8 10 (-61052993708142) true).map Grid.toRows)
private def box13233_0_gram2_right : Option (Grid 12) := box13233_0_gram2_rightRows.map Grid.ofRows
private theorem box13233_0_gram2_right_eq : splitChild? row13233Orientation.signs box13233_0_gram2_run0 0 0 8 10 (-61052993708142) true = box13233_0_gram2_right := by decide +kernel

private def box13233_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_0_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4))).map Grid.toRows)
private def box13233_0_gram3_run0 : Option (Grid 12) := box13233_0_gram3_run0Rows.map Grid.ofRows
private theorem box13233_0_gram3_run0_eq : (box13233_0_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4)) = box13233_0_gram3_run0 := by decide +kernel

private theorem box13233_0_gram3_run : box13233_0_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4) = box13233_0_gram3_run0 :=
  box13233_0_gram3_run0_eq

def box13233_0_gram3 : Tree 12 := .close 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4
private theorem box13233_0_gram3_checked : box13233_0_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box13233_0_gram3_run (by decide +kernel)

private def box13233_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_0_gram2_right.bind (run row13233Orientation.signs 1 0xa387))).map Grid.toRows)
private def box13233_0_gram4_run0 : Option (Grid 12) := box13233_0_gram4_run0Rows.map Grid.ofRows
private theorem box13233_0_gram4_run0_eq : (box13233_0_gram2_right.bind (run row13233Orientation.signs 1 0xa387)) = box13233_0_gram4_run0 := by decide +kernel

private theorem box13233_0_gram4_run : box13233_0_gram2_right.bind (run row13233Orientation.signs 1 0xa387) = box13233_0_gram4_run0 :=
  box13233_0_gram4_run0_eq

private def box13233_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_0_gram4_run0 0 0 4 8 (144558291570721) false).map Grid.toRows)
private def box13233_0_gram4_left : Option (Grid 12) := box13233_0_gram4_leftRows.map Grid.ofRows
private theorem box13233_0_gram4_left_eq : splitChild? row13233Orientation.signs box13233_0_gram4_run0 0 0 4 8 (144558291570721) false = box13233_0_gram4_left := by decide +kernel

private def box13233_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_0_gram4_run0 0 0 4 8 (144558291570721) true).map Grid.toRows)
private def box13233_0_gram4_right : Option (Grid 12) := box13233_0_gram4_rightRows.map Grid.ofRows
private theorem box13233_0_gram4_right_eq : splitChild? row13233Orientation.signs box13233_0_gram4_run0 0 0 4 8 (144558291570721) true = box13233_0_gram4_right := by decide +kernel

private def box13233_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_0_gram4_left.bind (run row13233Orientation.signs 1 0x8694))).map Grid.toRows)
private def box13233_0_gram5_run0 : Option (Grid 12) := box13233_0_gram5_run0Rows.map Grid.ofRows
private theorem box13233_0_gram5_run0_eq : (box13233_0_gram4_left.bind (run row13233Orientation.signs 1 0x8694)) = box13233_0_gram5_run0 := by decide +kernel

private theorem box13233_0_gram5_run : box13233_0_gram4_left.bind (run row13233Orientation.signs 1 0x8694) = box13233_0_gram5_run0 :=
  box13233_0_gram5_run0_eq

private def box13233_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_0_gram5_run0 0 0 8 10 (-37331435891026) false).map Grid.toRows)
private def box13233_0_gram5_left : Option (Grid 12) := box13233_0_gram5_leftRows.map Grid.ofRows
private theorem box13233_0_gram5_left_eq : splitChild? row13233Orientation.signs box13233_0_gram5_run0 0 0 8 10 (-37331435891026) false = box13233_0_gram5_left := by decide +kernel

private def box13233_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_0_gram5_run0 0 0 8 10 (-37331435891026) true).map Grid.toRows)
private def box13233_0_gram5_right : Option (Grid 12) := box13233_0_gram5_rightRows.map Grid.ofRows
private theorem box13233_0_gram5_right_eq : splitChild? row13233Orientation.signs box13233_0_gram5_run0 0 0 8 10 (-37331435891026) true = box13233_0_gram5_right := by decide +kernel

private def box13233_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_0_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_0_gram6_run0 : Option (Grid 12) := box13233_0_gram6_run0Rows.map Grid.ofRows
private theorem box13233_0_gram6_run0_eq : (box13233_0_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_0_gram6_run0 := by decide +kernel

private theorem box13233_0_gram6_run : box13233_0_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_0_gram6_run0 :=
  box13233_0_gram6_run0_eq

def box13233_0_gram6 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_0_gram6_checked : box13233_0_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box13233_0_gram6_run (by decide +kernel)

private def box13233_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_0_gram5_right.bind (run row13233Orientation.signs 32 0x8041403184904310409890a6a0b4814380414031431060a8b096a0b49084905280414031431060a850a892a66081904180414031a2306120431060b8b0a84381a081408161a8b086619481a386b9a387a087b8a4a984))).map Grid.toRows)
private def box13233_0_gram7_run0 : Option (Grid 12) := box13233_0_gram7_run0Rows.map Grid.ofRows
private theorem box13233_0_gram7_run0_eq : (box13233_0_gram5_right.bind (run row13233Orientation.signs 32 0x8041403184904310409890a6a0b4814380414031431060a8b096a0b49084905280414031431060a850a892a66081904180414031a2306120431060b8b0a84381a081408161a8b086619481a386b9a387a087b8a4a984)) = box13233_0_gram7_run0 := by decide +kernel

private def box13233_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_0_gram7_run0.bind (run row13233Orientation.signs 11 0x8041403184904310409890a6a0b48143804140314310))).map Grid.toRows)
private def box13233_0_gram7_run32 : Option (Grid 12) := box13233_0_gram7_run32Rows.map Grid.ofRows
private theorem box13233_0_gram7_run32_eq : (box13233_0_gram7_run0.bind (run row13233Orientation.signs 11 0x8041403184904310409890a6a0b48143804140314310)) = box13233_0_gram7_run32 := by decide +kernel

private theorem box13233_0_gram7_run : box13233_0_gram5_right.bind (run row13233Orientation.signs 43 0x8041403184904310409890a6a0b4814380414031431060a8b096a0b49084905280414031431060a850a892a66081904180414031a2306120431060b8b0a84381a081408161a8b086619481a386b9a387a087b8a4a984) = box13233_0_gram7_run32 :=
  run_from_eq row13233Orientation.signs 32 11 0x8041403184904310409890a6a0b4814380414031431060a8b096a0b49084905280414031431060a850a892a66081904180414031a2306120431060b8b0a84381a081408161a8b086619481a386b9a387a087b8a4a984 box13233_0_gram7_run0_eq (box13233_0_gram7_run32_eq)

def box13233_0_gram7 : Tree 12 := .close 43 0x8041403184904310409890a6a0b4814380414031431060a8b096a0b49084905280414031431060a850a892a66081904180414031a2306120431060b8b0a84381a081408161a8b086619481a386b9a387a087b8a4a984
private theorem box13233_0_gram7_checked : box13233_0_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box13233_0_gram7_run (by decide +kernel)

def box13233_0_gram5 : Tree 12 := .split 1 0x8694 8 10 (-37331435891026) box13233_0_gram6 box13233_0_gram7
private theorem box13233_0_gram5_checked : box13233_0_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box13233_0_gram5_run box13233_0_gram5_left_eq box13233_0_gram5_right_eq box13233_0_gram6_checked box13233_0_gram7_checked

private def box13233_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_0_gram4_right.bind (run row13233Orientation.signs 22 0x409890a64031431084ba60a8a0b4a0314031431060b8b0864385a183a041403186b954874385b8a481a45483))).map Grid.toRows)
private def box13233_0_gram8_run0 : Option (Grid 12) := box13233_0_gram8_run0Rows.map Grid.ofRows
private theorem box13233_0_gram8_run0_eq : (box13233_0_gram4_right.bind (run row13233Orientation.signs 22 0x409890a64031431084ba60a8a0b4a0314031431060b8b0864385a183a041403186b954874385b8a481a45483)) = box13233_0_gram8_run0 := by decide +kernel

private theorem box13233_0_gram8_run : box13233_0_gram4_right.bind (run row13233Orientation.signs 22 0x409890a64031431084ba60a8a0b4a0314031431060b8b0864385a183a041403186b954874385b8a481a45483) = box13233_0_gram8_run0 :=
  box13233_0_gram8_run0_eq

def box13233_0_gram8 : Tree 12 := .close 22 0x409890a64031431084ba60a8a0b4a0314031431060b8b0864385a183a041403186b954874385b8a481a45483
private theorem box13233_0_gram8_checked : box13233_0_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box13233_0_gram8_run (by decide +kernel)

def box13233_0_gram4 : Tree 12 := .split 1 0xa387 4 8 (144558291570721) box13233_0_gram5 box13233_0_gram8
private theorem box13233_0_gram4_checked : box13233_0_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box13233_0_gram4_run box13233_0_gram4_left_eq box13233_0_gram4_right_eq box13233_0_gram5_checked box13233_0_gram8_checked

def box13233_0_gram2 : Tree 12 := .split 2 0x64a8a894 8 10 (-61052993708142) box13233_0_gram3 box13233_0_gram4
private theorem box13233_0_gram2_checked : box13233_0_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_0_gram2_run box13233_0_gram2_left_eq box13233_0_gram2_right_eq box13233_0_gram3_checked box13233_0_gram4_checked

def box13233_0_gram0 : Tree 12 := .split 12 0x2130321021303210a971b741b041b1979174403121303210 4 8 (108883598559678) box13233_0_gram1 box13233_0_gram2
private theorem box13233_0_gram0_checked : box13233_0_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_0_start = true :=
  Tree.checkToFrom_split_eq box13233_0_gram0_run box13233_0_gram0_left_eq box13233_0_gram0_right_eq box13233_0_gram1_checked box13233_0_gram2_checked

def box13233_0 : CoherenceTree 12 := .box box13233_0_gram0

theorem box13233_0_checked : box13233_0.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box13233_0_gram0)
    box13233_0_start_eq box13233_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
