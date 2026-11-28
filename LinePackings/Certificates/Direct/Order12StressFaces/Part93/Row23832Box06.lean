module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box23832_6_start : Option (Grid 12) := box23832_6_startRows.map Grid.ofRows
private theorem box23832_6_start_eq : (some (angleStart row23832Pattern row23832Cuts (206743370393976, 207112806300908))) = box23832_6_start := by decide +kernel

private def box23832_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_6_start.bind (run row23832Orientation.signs 12 0x21303210215332102153805150212130321085b3b0932153))).map Grid.toRows)
private def box23832_6_gram0_run0 : Option (Grid 12) := box23832_6_gram0_run0Rows.map Grid.ofRows
private theorem box23832_6_gram0_run0_eq : (box23832_6_start.bind (run row23832Orientation.signs 12 0x21303210215332102153805150212130321085b3b0932153)) = box23832_6_gram0_run0 := by decide +kernel

private theorem box23832_6_gram0_run : box23832_6_start.bind (run row23832Orientation.signs 12 0x21303210215332102153805150212130321085b3b0932153) = box23832_6_gram0_run0 :=
  box23832_6_gram0_run0_eq

private def box23832_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_6_gram0_run0 0 0 1 11 (120487075248157) false).map Grid.toRows)
private def box23832_6_gram0_left : Option (Grid 12) := box23832_6_gram0_leftRows.map Grid.ofRows
private theorem box23832_6_gram0_left_eq : splitChild? row23832Orientation.signs box23832_6_gram0_run0 0 0 1 11 (120487075248157) false = box23832_6_gram0_left := by decide +kernel

private def box23832_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_6_gram0_run0 0 0 1 11 (120487075248157) true).map Grid.toRows)
private def box23832_6_gram0_right : Option (Grid 12) := box23832_6_gram0_rightRows.map Grid.ofRows
private theorem box23832_6_gram0_right_eq : splitChild? row23832Orientation.signs box23832_6_gram0_run0 0 0 1 11 (120487075248157) true = box23832_6_gram0_right := by decide +kernel

private def box23832_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_6_gram0_left.bind (run row23832Orientation.signs 7 0xb152b2312130321021b5b2533210))).map Grid.toRows)
private def box23832_6_gram1_run0 : Option (Grid 12) := box23832_6_gram1_run0Rows.map Grid.ofRows
private theorem box23832_6_gram1_run0_eq : (box23832_6_gram0_left.bind (run row23832Orientation.signs 7 0xb152b2312130321021b5b2533210)) = box23832_6_gram1_run0 := by decide +kernel

private theorem box23832_6_gram1_run : box23832_6_gram0_left.bind (run row23832Orientation.signs 7 0xb152b2312130321021b5b2533210) = box23832_6_gram1_run0 :=
  box23832_6_gram1_run0_eq

def box23832_6_gram1 : Tree 12 := .close 7 0xb152b2312130321021b5b2533210
private theorem box23832_6_gram1_checked : box23832_6_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_6_gram1_run (by decide +kernel)

private theorem box23832_6_gram2_run : box23832_6_gram0_right.bind (run row23832Orientation.signs 0 0x0) = box23832_6_gram0_right :=
  run_from_zero row23832Orientation.signs 0 box23832_6_gram0_right

private def box23832_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_6_gram0_right 0 0 1 11 (144056438180705) false).map Grid.toRows)
private def box23832_6_gram2_left : Option (Grid 12) := box23832_6_gram2_leftRows.map Grid.ofRows
private theorem box23832_6_gram2_left_eq : splitChild? row23832Orientation.signs box23832_6_gram0_right 0 0 1 11 (144056438180705) false = box23832_6_gram2_left := by decide +kernel

private def box23832_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_6_gram0_right 0 0 1 11 (144056438180705) true).map Grid.toRows)
private def box23832_6_gram2_right : Option (Grid 12) := box23832_6_gram2_rightRows.map Grid.ofRows
private theorem box23832_6_gram2_right_eq : splitChild? row23832Orientation.signs box23832_6_gram0_right 0 0 1 11 (144056438180705) true = box23832_6_gram2_right := by decide +kernel

private def box23832_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_6_gram2_left.bind (run row23832Orientation.signs 5 0x2130321021b5b2533210))).map Grid.toRows)
private def box23832_6_gram3_run0 : Option (Grid 12) := box23832_6_gram3_run0Rows.map Grid.ofRows
private theorem box23832_6_gram3_run0_eq : (box23832_6_gram2_left.bind (run row23832Orientation.signs 5 0x2130321021b5b2533210)) = box23832_6_gram3_run0 := by decide +kernel

private theorem box23832_6_gram3_run : box23832_6_gram2_left.bind (run row23832Orientation.signs 5 0x2130321021b5b2533210) = box23832_6_gram3_run0 :=
  box23832_6_gram3_run0_eq

private def box23832_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_6_gram3_run0 0 0 1 11 (132271756714431) false).map Grid.toRows)
private def box23832_6_gram3_left : Option (Grid 12) := box23832_6_gram3_leftRows.map Grid.ofRows
private theorem box23832_6_gram3_left_eq : splitChild? row23832Orientation.signs box23832_6_gram3_run0 0 0 1 11 (132271756714431) false = box23832_6_gram3_left := by decide +kernel

private def box23832_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_6_gram3_run0 0 0 1 11 (132271756714431) true).map Grid.toRows)
private def box23832_6_gram3_right : Option (Grid 12) := box23832_6_gram3_rightRows.map Grid.ofRows
private theorem box23832_6_gram3_right_eq : splitChild? row23832Orientation.signs box23832_6_gram3_run0 0 0 1 11 (132271756714431) true = box23832_6_gram3_right := by decide +kernel

private def box23832_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_6_gram3_left.bind (run row23832Orientation.signs 32 0x907676a4709460b264b0b690749097b876b864a774a676a460b2b73294b064b032b0b6907490649076b873b8709490b3b25360b2b732b03194b0b690321073b821b5b25360b2b732b051405153415031b6902130321021b57385b25354b153b143b150b1b051502121303210))).map Grid.toRows)
private def box23832_6_gram4_run0 : Option (Grid 12) := box23832_6_gram4_run0Rows.map Grid.ofRows
private theorem box23832_6_gram4_run0_eq : (box23832_6_gram3_left.bind (run row23832Orientation.signs 32 0x907676a4709460b264b0b690749097b876b864a774a676a460b2b73294b064b032b0b6907490649076b873b8709490b3b25360b2b732b03194b0b690321073b821b5b25360b2b732b051405153415031b6902130321021b57385b25354b153b143b150b1b051502121303210)) = box23832_6_gram4_run0 := by decide +kernel

private def box23832_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_6_gram4_run0.bind (run row23832Orientation.signs 22 0x907676a4709460b264b0b690749097b876b864a774a676a460b2b73294b064b032b0b6907490649076b873b8))).map Grid.toRows)
private def box23832_6_gram4_run32 : Option (Grid 12) := box23832_6_gram4_run32Rows.map Grid.ofRows
private theorem box23832_6_gram4_run32_eq : (box23832_6_gram4_run0.bind (run row23832Orientation.signs 22 0x907676a4709460b264b0b690749097b876b864a774a676a460b2b73294b064b032b0b6907490649076b873b8)) = box23832_6_gram4_run32 := by decide +kernel

private theorem box23832_6_gram4_run : box23832_6_gram3_left.bind (run row23832Orientation.signs 54 0x907676a4709460b264b0b690749097b876b864a774a676a460b2b73294b064b032b0b6907490649076b873b8709490b3b25360b2b732b03194b0b690321073b821b5b25360b2b732b051405153415031b6902130321021b57385b25354b153b143b150b1b051502121303210) = box23832_6_gram4_run32 :=
  run_from_eq row23832Orientation.signs 32 22 0x907676a4709460b264b0b690749097b876b864a774a676a460b2b73294b064b032b0b6907490649076b873b8709490b3b25360b2b732b03194b0b690321073b821b5b25360b2b732b051405153415031b6902130321021b57385b25354b153b143b150b1b051502121303210 box23832_6_gram4_run0_eq (box23832_6_gram4_run32_eq)

def box23832_6_gram4 : Tree 12 := .close 54 0x907676a4709460b264b0b690749097b876b864a774a676a460b2b73294b064b032b0b6907490649076b873b8709490b3b25360b2b732b03194b0b690321073b821b5b25360b2b732b051405153415031b6902130321021b57385b25354b153b143b150b1b051502121303210
private theorem box23832_6_gram4_checked : box23832_6_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box23832_6_gram4_run (by decide +kernel)

private def box23832_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_6_gram3_right.bind (run row23832Orientation.signs 32 0x428774a676a482b374534253753264b032b0b690649076b873b8b785738585b384b39083b25360b2b732845143514051534132b0b690738585b390b380b3b25354b153b143b150b1b051b03150213210))).map Grid.toRows)
private def box23832_6_gram5_run0 : Option (Grid 12) := box23832_6_gram5_run0Rows.map Grid.ofRows
private theorem box23832_6_gram5_run0_eq : (box23832_6_gram3_right.bind (run row23832Orientation.signs 32 0x428774a676a482b374534253753264b032b0b690649076b873b8b785738585b384b39083b25360b2b732845143514051534132b0b690738585b390b380b3b25354b153b143b150b1b051b03150213210)) = box23832_6_gram5_run0 := by decide +kernel

private def box23832_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_6_gram5_run0.bind (run row23832Orientation.signs 8 0x428774a676a482b374534253753264b0))).map Grid.toRows)
private def box23832_6_gram5_run32 : Option (Grid 12) := box23832_6_gram5_run32Rows.map Grid.ofRows
private theorem box23832_6_gram5_run32_eq : (box23832_6_gram5_run0.bind (run row23832Orientation.signs 8 0x428774a676a482b374534253753264b0)) = box23832_6_gram5_run32 := by decide +kernel

private theorem box23832_6_gram5_run : box23832_6_gram3_right.bind (run row23832Orientation.signs 40 0x428774a676a482b374534253753264b032b0b690649076b873b8b785738585b384b39083b25360b2b732845143514051534132b0b690738585b390b380b3b25354b153b143b150b1b051b03150213210) = box23832_6_gram5_run32 :=
  run_from_eq row23832Orientation.signs 32 8 0x428774a676a482b374534253753264b032b0b690649076b873b8b785738585b384b39083b25360b2b732845143514051534132b0b690738585b390b380b3b25354b153b143b150b1b051b03150213210 box23832_6_gram5_run0_eq (box23832_6_gram5_run32_eq)

def box23832_6_gram5 : Tree 12 := .close 40 0x428774a676a482b374534253753264b032b0b690649076b873b8b785738585b384b39083b25360b2b732845143514051534132b0b690738585b390b380b3b25354b153b143b150b1b051b03150213210
private theorem box23832_6_gram5_checked : box23832_6_gram5.checkToFrom row23832Orientation.signs (fun _ => false) box23832_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box23832_6_gram5_run (by decide +kernel)

def box23832_6_gram3 : Tree 12 := .split 5 0x2130321021b5b2533210 1 11 (132271756714431) box23832_6_gram4 box23832_6_gram5
private theorem box23832_6_gram3_checked : box23832_6_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box23832_6_gram3_run box23832_6_gram3_left_eq box23832_6_gram3_right_eq box23832_6_gram4_checked box23832_6_gram5_checked

private def box23832_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_6_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_6_gram6_run0 : Option (Grid 12) := box23832_6_gram6_run0Rows.map Grid.ofRows
private theorem box23832_6_gram6_run0_eq : (box23832_6_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_6_gram6_run0 := by decide +kernel

private theorem box23832_6_gram6_run : box23832_6_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_6_gram6_run0 :=
  box23832_6_gram6_run0_eq

def box23832_6_gram6 : Tree 12 := .close 1 0xb031
private theorem box23832_6_gram6_checked : box23832_6_gram6.checkToFrom row23832Orientation.signs (fun _ => false) box23832_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_6_gram6_run (by decide +kernel)

def box23832_6_gram2 : Tree 12 := .split 0 0x0 1 11 (144056438180705) box23832_6_gram3 box23832_6_gram6
private theorem box23832_6_gram2_checked : box23832_6_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_6_gram2_run box23832_6_gram2_left_eq box23832_6_gram2_right_eq box23832_6_gram3_checked box23832_6_gram6_checked

def box23832_6_gram0 : Tree 12 := .split 12 0x21303210215332102153805150212130321085b3b0932153 1 11 (120487075248157) box23832_6_gram1 box23832_6_gram2
private theorem box23832_6_gram0_checked : box23832_6_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_6_start = true :=
  Tree.checkToFrom_split_eq box23832_6_gram0_run box23832_6_gram0_left_eq box23832_6_gram0_right_eq box23832_6_gram1_checked box23832_6_gram2_checked

def box23832_6 : CoherenceTree 12 := .box box23832_6_gram0

theorem box23832_6_checked : box23832_6.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box23832_6_gram0)
    box23832_6_start_eq box23832_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
