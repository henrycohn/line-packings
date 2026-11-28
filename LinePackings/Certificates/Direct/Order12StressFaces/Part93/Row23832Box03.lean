module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box23832_3_start : Option (Grid 12) := box23832_3_startRows.map Grid.ofRows
private theorem box23832_3_start_eq : (some (angleStart row23832Pattern row23832Cuts (205635062673177, 206004498580110))) = box23832_3_start := by decide +kernel

private def box23832_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_3_start.bind (run row23832Orientation.signs 26 0xb132b253215321303210215321303210215321303210b08321538051502121303210b198738595b385b3b0939583215321303210))).map Grid.toRows)
private def box23832_3_gram0_run0 : Option (Grid 12) := box23832_3_gram0_run0Rows.map Grid.ofRows
private theorem box23832_3_gram0_run0_eq : (box23832_3_start.bind (run row23832Orientation.signs 26 0xb132b253215321303210215321303210215321303210b08321538051502121303210b198738595b385b3b0939583215321303210)) = box23832_3_gram0_run0 := by decide +kernel

private theorem box23832_3_gram0_run : box23832_3_start.bind (run row23832Orientation.signs 26 0xb132b253215321303210215321303210215321303210b08321538051502121303210b198738595b385b3b0939583215321303210) = box23832_3_gram0_run0 :=
  box23832_3_gram0_run0_eq

private def box23832_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_3_gram0_run0 0 0 1 11 (126680980770064) false).map Grid.toRows)
private def box23832_3_gram0_left : Option (Grid 12) := box23832_3_gram0_leftRows.map Grid.ofRows
private theorem box23832_3_gram0_left_eq : splitChild? row23832Orientation.signs box23832_3_gram0_run0 0 0 1 11 (126680980770064) false = box23832_3_gram0_left := by decide +kernel

private def box23832_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_3_gram0_run0 0 0 1 11 (126680980770064) true).map Grid.toRows)
private def box23832_3_gram0_right : Option (Grid 12) := box23832_3_gram0_rightRows.map Grid.ofRows
private theorem box23832_3_gram0_right_eq : splitChild? row23832Orientation.signs box23832_3_gram0_run0 0 0 1 11 (126680980770064) true = box23832_3_gram0_right := by decide +kernel

private def box23832_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_3_gram0_left.bind (run row23832Orientation.signs 19 0x10b3b083b13232b1b051b2318031502121303210b19891b521b581b380b3b132b05121303210))).map Grid.toRows)
private def box23832_3_gram1_run0 : Option (Grid 12) := box23832_3_gram1_run0Rows.map Grid.ofRows
private theorem box23832_3_gram1_run0_eq : (box23832_3_gram0_left.bind (run row23832Orientation.signs 19 0x10b3b083b13232b1b051b2318031502121303210b19891b521b581b380b3b132b05121303210)) = box23832_3_gram1_run0 := by decide +kernel

private theorem box23832_3_gram1_run : box23832_3_gram0_left.bind (run row23832Orientation.signs 19 0x10b3b083b13232b1b051b2318031502121303210b19891b521b581b380b3b132b05121303210) = box23832_3_gram1_run0 :=
  box23832_3_gram1_run0_eq

def box23832_3_gram1 : Tree 12 := .close 19 0x10b3b083b13232b1b051b2318031502121303210b19891b521b581b380b3b132b05121303210
private theorem box23832_3_gram1_checked : box23832_3_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_3_gram1_run (by decide +kernel)

private def box23832_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_3_gram0_right.bind (run row23832Orientation.signs 26 0x73b8b73273b8b73273b8b73273b8b73273b8b73273b8b25332102153b732b6902130321073b8b2532153b732b051502121303210))).map Grid.toRows)
private def box23832_3_gram2_run0 : Option (Grid 12) := box23832_3_gram2_run0Rows.map Grid.ofRows
private theorem box23832_3_gram2_run0_eq : (box23832_3_gram0_right.bind (run row23832Orientation.signs 26 0x73b8b73273b8b73273b8b73273b8b73273b8b73273b8b25332102153b732b6902130321073b8b2532153b732b051502121303210)) = box23832_3_gram2_run0 := by decide +kernel

private theorem box23832_3_gram2_run : box23832_3_gram0_right.bind (run row23832Orientation.signs 26 0x73b8b73273b8b73273b8b73273b8b73273b8b73273b8b25332102153b732b6902130321073b8b2532153b732b051502121303210) = box23832_3_gram2_run0 :=
  box23832_3_gram2_run0_eq

private def box23832_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_3_gram2_run0 0 0 1 11 (149169936425664) false).map Grid.toRows)
private def box23832_3_gram2_left : Option (Grid 12) := box23832_3_gram2_leftRows.map Grid.ofRows
private theorem box23832_3_gram2_left_eq : splitChild? row23832Orientation.signs box23832_3_gram2_run0 0 0 1 11 (149169936425664) false = box23832_3_gram2_left := by decide +kernel

private def box23832_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_3_gram2_run0 0 0 1 11 (149169936425664) true).map Grid.toRows)
private def box23832_3_gram2_right : Option (Grid 12) := box23832_3_gram2_rightRows.map Grid.ofRows
private theorem box23832_3_gram2_right_eq : splitChild? row23832Orientation.signs box23832_3_gram2_run0 0 0 1 11 (149169936425664) true = box23832_3_gram2_right := by decide +kernel

private def box23832_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_3_gram2_left.bind (run row23832Orientation.signs 32 0xb2412130428774a621b576a482b3b253849194b032b07490649097b876b864a774a676a4b25360b2b7327091409194b032b0b6907490649053b997b876b873b891b571857194709495b3b25360b2b732409194b032b0b6907490719053b973b891b57385709495b384b39083b25360b2b732435140519541534132b0b69073b880b360b2b73254b143b150b1b051))).map Grid.toRows)
private def box23832_3_gram3_run0 : Option (Grid 12) := box23832_3_gram3_run0Rows.map Grid.ofRows
private theorem box23832_3_gram3_run0_eq : (box23832_3_gram2_left.bind (run row23832Orientation.signs 32 0xb2412130428774a621b576a482b3b253849194b032b07490649097b876b864a774a676a4b25360b2b7327091409194b032b0b6907490649053b997b876b873b891b571857194709495b3b25360b2b732409194b032b0b6907490719053b973b891b57385709495b384b39083b25360b2b732435140519541534132b0b69073b880b360b2b73254b143b150b1b051)) = box23832_3_gram3_run0 := by decide +kernel

private def box23832_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_3_gram3_run0.bind (run row23832Orientation.signs 32 0xb2412130428774a621b576a482b3b253849194b032b07490649097b876b864a774a676a4b25360b2b7327091409194b032b0b6907490649053b997b876b873b891b571857194709495b3b25360b2))).map Grid.toRows)
private def box23832_3_gram3_run32 : Option (Grid 12) := box23832_3_gram3_run32Rows.map Grid.ofRows
private theorem box23832_3_gram3_run32_eq : (box23832_3_gram3_run0.bind (run row23832Orientation.signs 32 0xb2412130428774a621b576a482b3b253849194b032b07490649097b876b864a774a676a4b25360b2b7327091409194b032b0b6907490649053b997b876b873b891b571857194709495b3b25360b2)) = box23832_3_gram3_run32 := by decide +kernel

private def box23832_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_3_gram3_run32.bind (run row23832Orientation.signs 7 0xb2412130428774a621b576a482b3))).map Grid.toRows)
private def box23832_3_gram3_run64 : Option (Grid 12) := box23832_3_gram3_run64Rows.map Grid.ofRows
private theorem box23832_3_gram3_run64_eq : (box23832_3_gram3_run32.bind (run row23832Orientation.signs 7 0xb2412130428774a621b576a482b3)) = box23832_3_gram3_run64 := by decide +kernel

private theorem box23832_3_gram3_run : box23832_3_gram2_left.bind (run row23832Orientation.signs 71 0xb2412130428774a621b576a482b3b253849194b032b07490649097b876b864a774a676a4b25360b2b7327091409194b032b0b6907490649053b997b876b873b891b571857194709495b3b25360b2b732409194b032b0b6907490719053b973b891b57385709495b384b39083b25360b2b732435140519541534132b0b69073b880b360b2b73254b143b150b1b051) = box23832_3_gram3_run64 :=
  run_from_eq row23832Orientation.signs 32 39 0xb2412130428774a621b576a482b3b253849194b032b07490649097b876b864a774a676a4b25360b2b7327091409194b032b0b6907490649053b997b876b873b891b571857194709495b3b25360b2b732409194b032b0b6907490719053b973b891b57385709495b384b39083b25360b2b732435140519541534132b0b69073b880b360b2b73254b143b150b1b051 box23832_3_gram3_run0_eq (run_from_eq row23832Orientation.signs 32 7 0xb2412130428774a621b576a482b3b253849194b032b07490649097b876b864a774a676a4b25360b2b7327091409194b032b0b6907490649053b997b876b873b891b571857194709495b3b25360b2 box23832_3_gram3_run32_eq (box23832_3_gram3_run64_eq))

def box23832_3_gram3 : Tree 12 := .close 71 0xb2412130428774a621b576a482b3b253849194b032b07490649097b876b864a774a676a4b25360b2b7327091409194b032b0b6907490649053b997b876b873b891b571857194709495b3b25360b2b732409194b032b0b6907490719053b973b891b57385709495b384b39083b25360b2b732435140519541534132b0b69073b880b360b2b73254b143b150b1b051
private theorem box23832_3_gram3_checked : box23832_3_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box23832_3_gram3_run (by decide +kernel)

private def box23832_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_3_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_3_gram4_run0 : Option (Grid 12) := box23832_3_gram4_run0Rows.map Grid.ofRows
private theorem box23832_3_gram4_run0_eq : (box23832_3_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_3_gram4_run0 := by decide +kernel

private theorem box23832_3_gram4_run : box23832_3_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_3_gram4_run0 :=
  box23832_3_gram4_run0_eq

def box23832_3_gram4 : Tree 12 := .close 1 0xb031
private theorem box23832_3_gram4_checked : box23832_3_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_3_gram4_run (by decide +kernel)

def box23832_3_gram2 : Tree 12 := .split 26 0x73b8b73273b8b73273b8b73273b8b73273b8b73273b8b25332102153b732b6902130321073b8b2532153b732b051502121303210 1 11 (149169936425664) box23832_3_gram3 box23832_3_gram4
private theorem box23832_3_gram2_checked : box23832_3_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_3_gram2_run box23832_3_gram2_left_eq box23832_3_gram2_right_eq box23832_3_gram3_checked box23832_3_gram4_checked

def box23832_3_gram0 : Tree 12 := .split 26 0xb132b253215321303210215321303210215321303210b08321538051502121303210b198738595b385b3b0939583215321303210 1 11 (126680980770064) box23832_3_gram1 box23832_3_gram2
private theorem box23832_3_gram0_checked : box23832_3_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_3_start = true :=
  Tree.checkToFrom_split_eq box23832_3_gram0_run box23832_3_gram0_left_eq box23832_3_gram0_right_eq box23832_3_gram1_checked box23832_3_gram2_checked

def box23832_3 : CoherenceTree 12 := .box box23832_3_gram0

theorem box23832_3_checked : box23832_3.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box23832_3_gram0)
    box23832_3_start_eq box23832_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
