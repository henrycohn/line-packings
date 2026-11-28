module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box23832_1_start : Option (Grid 12) := box23832_1_startRows.map Grid.ofRows
private theorem box23832_1_start_eq : (some (angleStart row23832Pattern row23832Cuts (204526754952379, 205265626766245))) = box23832_1_start := by decide +kernel

private def box23832_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_1_start.bind (run row23832Orientation.signs 18 0x215321303210b08321538051502121303210b1987385918595b3b0939583215321303210))).map Grid.toRows)
private def box23832_1_gram0_run0 : Option (Grid 12) := box23832_1_gram0_run0Rows.map Grid.ofRows
private theorem box23832_1_gram0_run0_eq : (box23832_1_start.bind (run row23832Orientation.signs 18 0x215321303210b08321538051502121303210b1987385918595b3b0939583215321303210)) = box23832_1_gram0_run0 := by decide +kernel

private theorem box23832_1_gram0_run : box23832_1_start.bind (run row23832Orientation.signs 18 0x215321303210b08321538051502121303210b1987385918595b3b0939583215321303210) = box23832_1_gram0_run0 :=
  box23832_1_gram0_run0_eq

private def box23832_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_1_gram0_run0 0 0 1 11 (128704090757045) false).map Grid.toRows)
private def box23832_1_gram0_left : Option (Grid 12) := box23832_1_gram0_leftRows.map Grid.ofRows
private theorem box23832_1_gram0_left_eq : splitChild? row23832Orientation.signs box23832_1_gram0_run0 0 0 1 11 (128704090757045) false = box23832_1_gram0_left := by decide +kernel

private def box23832_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_1_gram0_run0 0 0 1 11 (128704090757045) true).map Grid.toRows)
private def box23832_1_gram0_right : Option (Grid 12) := box23832_1_gram0_rightRows.map Grid.ofRows
private theorem box23832_1_gram0_right_eq : splitChild? row23832Orientation.signs box23832_1_gram0_run0 0 0 1 11 (128704090757045) true = box23832_1_gram0_right := by decide +kernel

private def box23832_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_1_gram0_left.bind (run row23832Orientation.signs 16 0x82312130321021b882b381b321b3b13232b1b2312130321021b5b25321303210))).map Grid.toRows)
private def box23832_1_gram1_run0 : Option (Grid 12) := box23832_1_gram1_run0Rows.map Grid.ofRows
private theorem box23832_1_gram1_run0_eq : (box23832_1_gram0_left.bind (run row23832Orientation.signs 16 0x82312130321021b882b381b321b3b13232b1b2312130321021b5b25321303210)) = box23832_1_gram1_run0 := by decide +kernel

private theorem box23832_1_gram1_run : box23832_1_gram0_left.bind (run row23832Orientation.signs 16 0x82312130321021b882b381b321b3b13232b1b2312130321021b5b25321303210) = box23832_1_gram1_run0 :=
  box23832_1_gram1_run0_eq

def box23832_1_gram1 : Tree 12 := .close 16 0x82312130321021b882b381b321b3b13232b1b2312130321021b5b25321303210
private theorem box23832_1_gram1_checked : box23832_1_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_1_gram1_run (by decide +kernel)

private def box23832_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_1_gram0_right.bind (run row23832Orientation.signs 11 0x9083b253409132b0b69091b580b3b253b05150213210))).map Grid.toRows)
private def box23832_1_gram2_run0 : Option (Grid 12) := box23832_1_gram2_run0Rows.map Grid.ofRows
private theorem box23832_1_gram2_run0_eq : (box23832_1_gram0_right.bind (run row23832Orientation.signs 11 0x9083b253409132b0b69091b580b3b253b05150213210)) = box23832_1_gram2_run0 := by decide +kernel

private theorem box23832_1_gram2_run : box23832_1_gram0_right.bind (run row23832Orientation.signs 11 0x9083b253409132b0b69091b580b3b253b05150213210) = box23832_1_gram2_run0 :=
  box23832_1_gram2_run0_eq

private def box23832_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_1_gram2_run0 0 0 1 11 (152933942432362) false).map Grid.toRows)
private def box23832_1_gram2_left : Option (Grid 12) := box23832_1_gram2_leftRows.map Grid.ofRows
private theorem box23832_1_gram2_left_eq : splitChild? row23832Orientation.signs box23832_1_gram2_run0 0 0 1 11 (152933942432362) false = box23832_1_gram2_left := by decide +kernel

private def box23832_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_1_gram2_run0 0 0 1 11 (152933942432362) true).map Grid.toRows)
private def box23832_1_gram2_right : Option (Grid 12) := box23832_1_gram2_rightRows.map Grid.ofRows
private theorem box23832_1_gram2_right_eq : splitChild? row23832Orientation.signs box23832_1_gram2_run0 0 0 1 11 (152933942432362) true = box23832_1_gram2_right := by decide +kernel

private def box23832_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_1_gram2_left.bind (run row23832Orientation.signs 30 0x907676a4709464b0b690749064a774a676a4709460b2409194b064b0b6907490649076b870949083b25360b2b732409194b032b0b69080b360b2b051))).map Grid.toRows)
private def box23832_1_gram3_run0 : Option (Grid 12) := box23832_1_gram3_run0Rows.map Grid.ofRows
private theorem box23832_1_gram3_run0_eq : (box23832_1_gram2_left.bind (run row23832Orientation.signs 30 0x907676a4709464b0b690749064a774a676a4709460b2409194b064b0b6907490649076b870949083b25360b2b732409194b032b0b69080b360b2b051)) = box23832_1_gram3_run0 := by decide +kernel

private theorem box23832_1_gram3_run : box23832_1_gram2_left.bind (run row23832Orientation.signs 30 0x907676a4709464b0b690749064a774a676a4709460b2409194b064b0b6907490649076b870949083b25360b2b732409194b032b0b69080b360b2b051) = box23832_1_gram3_run0 :=
  box23832_1_gram3_run0_eq

def box23832_1_gram3 : Tree 12 := .close 30 0x907676a4709464b0b690749064a774a676a4709460b2409194b064b0b6907490649076b870949083b25360b2b732409194b032b0b69080b360b2b051
private theorem box23832_1_gram3_checked : box23832_1_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box23832_1_gram3_run (by decide +kernel)

private def box23832_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_1_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_1_gram4_run0 : Option (Grid 12) := box23832_1_gram4_run0Rows.map Grid.ofRows
private theorem box23832_1_gram4_run0_eq : (box23832_1_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_1_gram4_run0 := by decide +kernel

private theorem box23832_1_gram4_run : box23832_1_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_1_gram4_run0 :=
  box23832_1_gram4_run0_eq

def box23832_1_gram4 : Tree 12 := .close 1 0xb031
private theorem box23832_1_gram4_checked : box23832_1_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_1_gram4_run (by decide +kernel)

def box23832_1_gram2 : Tree 12 := .split 11 0x9083b253409132b0b69091b580b3b253b05150213210 1 11 (152933942432362) box23832_1_gram3 box23832_1_gram4
private theorem box23832_1_gram2_checked : box23832_1_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_1_gram2_run box23832_1_gram2_left_eq box23832_1_gram2_right_eq box23832_1_gram3_checked box23832_1_gram4_checked

def box23832_1_gram0 : Tree 12 := .split 18 0x215321303210b08321538051502121303210b1987385918595b3b0939583215321303210 1 11 (128704090757045) box23832_1_gram1 box23832_1_gram2
private theorem box23832_1_gram0_checked : box23832_1_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_1_start = true :=
  Tree.checkToFrom_split_eq box23832_1_gram0_run box23832_1_gram0_left_eq box23832_1_gram0_right_eq box23832_1_gram1_checked box23832_1_gram2_checked

def box23832_1 : CoherenceTree 12 := .box box23832_1_gram0

theorem box23832_1_checked : box23832_1.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box23832_1_gram0)
    box23832_1_start_eq box23832_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
