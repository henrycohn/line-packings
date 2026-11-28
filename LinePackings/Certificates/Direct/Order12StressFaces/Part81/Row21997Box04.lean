module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21997 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21997_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21997Pattern row21997Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21997_4_start : Option (Grid 12) := box21997_4_startRows.map Grid.ofRows
private theorem box21997_4_start_eq : (some (angleStart row21997Pattern row21997Cuts (206743370393976, 207112806300908))) = box21997_4_start := by decide +kernel

private def box21997_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_4_start.bind (run row21997Orientation.signs 17 0x215371528051502121303210b27595b385b3b0939583b753b1537153215321303210))).map Grid.toRows)
private def box21997_4_gram0_run0 : Option (Grid 12) := box21997_4_gram0_run0Rows.map Grid.ofRows
private theorem box21997_4_gram0_run0_eq : (box21997_4_start.bind (run row21997Orientation.signs 17 0x215371528051502121303210b27595b385b3b0939583b753b1537153215321303210)) = box21997_4_gram0_run0 := by decide +kernel

private theorem box21997_4_gram0_run : box21997_4_start.bind (run row21997Orientation.signs 17 0x215371528051502121303210b27595b385b3b0939583b753b1537153215321303210) = box21997_4_gram0_run0 :=
  box21997_4_gram0_run0_eq

private def box21997_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_4_gram0_run0 0 0 1 11 (120487075248157) false).map Grid.toRows)
private def box21997_4_gram0_left : Option (Grid 12) := box21997_4_gram0_leftRows.map Grid.ofRows
private theorem box21997_4_gram0_left_eq : splitChild? row21997Orientation.signs box21997_4_gram0_run0 0 0 1 11 (120487075248157) false = box21997_4_gram0_left := by decide +kernel

private def box21997_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_4_gram0_run0 0 0 1 11 (120487075248157) true).map Grid.toRows)
private def box21997_4_gram0_right : Option (Grid 12) := box21997_4_gram0_rightRows.map Grid.ofRows
private theorem box21997_4_gram0_right_eq : splitChild? row21997Orientation.signs box21997_4_gram0_run0 0 0 1 11 (120487075248157) true = box21997_4_gram0_right := by decide +kernel

private def box21997_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_4_gram0_left.bind (run row21997Orientation.signs 8 0xb152b2312130321021b5b25321303210))).map Grid.toRows)
private def box21997_4_gram1_run0 : Option (Grid 12) := box21997_4_gram1_run0Rows.map Grid.ofRows
private theorem box21997_4_gram1_run0_eq : (box21997_4_gram0_left.bind (run row21997Orientation.signs 8 0xb152b2312130321021b5b25321303210)) = box21997_4_gram1_run0 := by decide +kernel

private theorem box21997_4_gram1_run : box21997_4_gram0_left.bind (run row21997Orientation.signs 8 0xb152b2312130321021b5b25321303210) = box21997_4_gram1_run0 :=
  box21997_4_gram1_run0_eq

def box21997_4_gram1 : Tree 12 := .close 8 0xb152b2312130321021b5b25321303210
private theorem box21997_4_gram1_checked : box21997_4_gram1.checkToFrom row21997Orientation.signs (fun _ => false) box21997_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box21997_4_gram1_run (by decide +kernel)

private def box21997_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_4_gram0_right.bind (run row21997Orientation.signs 10 0xa1977190b083709191b580b3b051502121303210))).map Grid.toRows)
private def box21997_4_gram2_run0 : Option (Grid 12) := box21997_4_gram2_run0Rows.map Grid.ofRows
private theorem box21997_4_gram2_run0_eq : (box21997_4_gram0_right.bind (run row21997Orientation.signs 10 0xa1977190b083709191b580b3b051502121303210)) = box21997_4_gram2_run0 := by decide +kernel

private theorem box21997_4_gram2_run : box21997_4_gram0_right.bind (run row21997Orientation.signs 10 0xa1977190b083709191b580b3b051502121303210) = box21997_4_gram2_run0 :=
  box21997_4_gram2_run0_eq

private def box21997_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_4_gram2_run0 0 0 1 11 (144056438180705) false).map Grid.toRows)
private def box21997_4_gram2_left : Option (Grid 12) := box21997_4_gram2_leftRows.map Grid.ofRows
private theorem box21997_4_gram2_left_eq : splitChild? row21997Orientation.signs box21997_4_gram2_run0 0 0 1 11 (144056438180705) false = box21997_4_gram2_left := by decide +kernel

private def box21997_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_4_gram2_run0 0 0 1 11 (144056438180705) true).map Grid.toRows)
private def box21997_4_gram2_right : Option (Grid 12) := box21997_4_gram2_rightRows.map Grid.ofRows
private theorem box21997_4_gram2_right_eq : splitChild? row21997Orientation.signs box21997_4_gram2_run0 0 0 1 11 (144056438180705) true = box21997_4_gram2_right := by decide +kernel

private def box21997_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_4_gram2_left.bind (run row21997Orientation.signs 23 0x21b5b253b6402130321021b5b253b4a0a0917091a6903210a09721b59083b253a0917091b69071a991b580b3b051))).map Grid.toRows)
private def box21997_4_gram3_run0 : Option (Grid 12) := box21997_4_gram3_run0Rows.map Grid.ofRows
private theorem box21997_4_gram3_run0_eq : (box21997_4_gram2_left.bind (run row21997Orientation.signs 23 0x21b5b253b6402130321021b5b253b4a0a0917091a6903210a09721b59083b253a0917091b69071a991b580b3b051)) = box21997_4_gram3_run0 := by decide +kernel

private theorem box21997_4_gram3_run : box21997_4_gram2_left.bind (run row21997Orientation.signs 23 0x21b5b253b6402130321021b5b253b4a0a0917091a6903210a09721b59083b253a0917091b69071a991b580b3b051) = box21997_4_gram3_run0 :=
  box21997_4_gram3_run0_eq

private def box21997_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_4_gram3_run0 0 0 1 11 (132271756714431) false).map Grid.toRows)
private def box21997_4_gram3_left : Option (Grid 12) := box21997_4_gram3_leftRows.map Grid.ofRows
private theorem box21997_4_gram3_left_eq : splitChild? row21997Orientation.signs box21997_4_gram3_run0 0 0 1 11 (132271756714431) false = box21997_4_gram3_left := by decide +kernel

private def box21997_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_4_gram3_run0 0 0 1 11 (132271756714431) true).map Grid.toRows)
private def box21997_4_gram3_right : Option (Grid 12) := box21997_4_gram3_rightRows.map Grid.ofRows
private theorem box21997_4_gram3_right_eq : splitChild? row21997Orientation.signs box21997_4_gram3_run0 0 0 1 11 (132271756714431) true = box21997_4_gram3_right := by decide +kernel

private def box21997_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_4_gram3_left.bind (run row21997Orientation.signs 32 0xb164b6a0b4a0b690b490619094606194a094a06490b360b240b1b031a6b094b0b4a0b6909460b6409083b25360b2a091b0515031b4a0b690b640a640321091b521b595b380b3b25360b253b1b05121303210))).map Grid.toRows)
private def box21997_4_gram4_run0 : Option (Grid 12) := box21997_4_gram4_run0Rows.map Grid.ofRows
private theorem box21997_4_gram4_run0_eq : (box21997_4_gram3_left.bind (run row21997Orientation.signs 32 0xb164b6a0b4a0b690b490619094606194a094a06490b360b240b1b031a6b094b0b4a0b6909460b6409083b25360b2a091b0515031b4a0b690b640a640321091b521b595b380b3b25360b253b1b05121303210)) = box21997_4_gram4_run0 := by decide +kernel

private def box21997_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_4_gram4_run0.bind (run row21997Orientation.signs 9 0xb164b6a0b4a0b690b490619094606194a094))).map Grid.toRows)
private def box21997_4_gram4_run32 : Option (Grid 12) := box21997_4_gram4_run32Rows.map Grid.ofRows
private theorem box21997_4_gram4_run32_eq : (box21997_4_gram4_run0.bind (run row21997Orientation.signs 9 0xb164b6a0b4a0b690b490619094606194a094)) = box21997_4_gram4_run32 := by decide +kernel

private theorem box21997_4_gram4_run : box21997_4_gram3_left.bind (run row21997Orientation.signs 41 0xb164b6a0b4a0b690b490619094606194a094a06490b360b240b1b031a6b094b0b4a0b6909460b6409083b25360b2a091b0515031b4a0b690b640a640321091b521b595b380b3b25360b253b1b05121303210) = box21997_4_gram4_run32 :=
  run_from_eq row21997Orientation.signs 32 9 0xb164b6a0b4a0b690b490619094606194a094a06490b360b240b1b031a6b094b0b4a0b6909460b6409083b25360b2a091b0515031b4a0b690b640a640321091b521b595b380b3b25360b253b1b05121303210 box21997_4_gram4_run0_eq (box21997_4_gram4_run32_eq)

def box21997_4_gram4 : Tree 12 := .close 41 0xb164b6a0b4a0b690b490619094606194a094a06490b360b240b1b031a6b094b0b4a0b6909460b6409083b25360b2a091b0515031b4a0b690b640a640321091b521b595b380b3b25360b253b1b05121303210
private theorem box21997_4_gram4_checked : box21997_4_gram4.checkToFrom row21997Orientation.signs (fun _ => false) box21997_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box21997_4_gram4_run (by decide +kernel)

private def box21997_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_4_gram3_right.bind (run row21997Orientation.signs 27 0xa960a64060a9a096a094a064908360b24091a6b094b0b4a0b6909460a640a09791b595b390b380b3b25360b253b140b1b051b0313210))).map Grid.toRows)
private def box21997_4_gram5_run0 : Option (Grid 12) := box21997_4_gram5_run0Rows.map Grid.ofRows
private theorem box21997_4_gram5_run0_eq : (box21997_4_gram3_right.bind (run row21997Orientation.signs 27 0xa960a64060a9a096a094a064908360b24091a6b094b0b4a0b6909460a640a09791b595b390b380b3b25360b253b140b1b051b0313210)) = box21997_4_gram5_run0 := by decide +kernel

private theorem box21997_4_gram5_run : box21997_4_gram3_right.bind (run row21997Orientation.signs 27 0xa960a64060a9a096a094a064908360b24091a6b094b0b4a0b6909460a640a09791b595b390b380b3b25360b253b140b1b051b0313210) = box21997_4_gram5_run0 :=
  box21997_4_gram5_run0_eq

def box21997_4_gram5 : Tree 12 := .close 27 0xa960a64060a9a096a094a064908360b24091a6b094b0b4a0b6909460a640a09791b595b390b380b3b25360b253b140b1b051b0313210
private theorem box21997_4_gram5_checked : box21997_4_gram5.checkToFrom row21997Orientation.signs (fun _ => false) box21997_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box21997_4_gram5_run (by decide +kernel)

def box21997_4_gram3 : Tree 12 := .split 23 0x21b5b253b6402130321021b5b253b4a0a0917091a6903210a09721b59083b253a0917091b69071a991b580b3b051 1 11 (132271756714431) box21997_4_gram4 box21997_4_gram5
private theorem box21997_4_gram3_checked : box21997_4_gram3.checkToFrom row21997Orientation.signs (fun _ => false) box21997_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box21997_4_gram3_run box21997_4_gram3_left_eq box21997_4_gram3_right_eq box21997_4_gram4_checked box21997_4_gram5_checked

private def box21997_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_4_gram2_right.bind (run row21997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21997_4_gram6_run0 : Option (Grid 12) := box21997_4_gram6_run0Rows.map Grid.ofRows
private theorem box21997_4_gram6_run0_eq : (box21997_4_gram2_right.bind (run row21997Orientation.signs 1 0xb031)) = box21997_4_gram6_run0 := by decide +kernel

private theorem box21997_4_gram6_run : box21997_4_gram2_right.bind (run row21997Orientation.signs 1 0xb031) = box21997_4_gram6_run0 :=
  box21997_4_gram6_run0_eq

def box21997_4_gram6 : Tree 12 := .close 1 0xb031
private theorem box21997_4_gram6_checked : box21997_4_gram6.checkToFrom row21997Orientation.signs (fun _ => false) box21997_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box21997_4_gram6_run (by decide +kernel)

def box21997_4_gram2 : Tree 12 := .split 10 0xa1977190b083709191b580b3b051502121303210 1 11 (144056438180705) box21997_4_gram3 box21997_4_gram6
private theorem box21997_4_gram2_checked : box21997_4_gram2.checkToFrom row21997Orientation.signs (fun _ => false) box21997_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21997_4_gram2_run box21997_4_gram2_left_eq box21997_4_gram2_right_eq box21997_4_gram3_checked box21997_4_gram6_checked

def box21997_4_gram0 : Tree 12 := .split 17 0x215371528051502121303210b27595b385b3b0939583b753b1537153215321303210 1 11 (120487075248157) box21997_4_gram1 box21997_4_gram2
private theorem box21997_4_gram0_checked : box21997_4_gram0.checkToFrom row21997Orientation.signs (fun _ => false) box21997_4_start = true :=
  Tree.checkToFrom_split_eq box21997_4_gram0_run box21997_4_gram0_left_eq box21997_4_gram0_right_eq box21997_4_gram1_checked box21997_4_gram2_checked

def box21997_4 : CoherenceTree 12 := .box box21997_4_gram0

theorem box21997_4_checked : box21997_4.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21997Pattern) (s := row21997Orientation.signs) (cuts := row21997Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21997_4_gram0)
    box21997_4_start_eq box21997_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
