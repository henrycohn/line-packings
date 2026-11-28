module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box23832_2_start : Option (Grid 12) := box23832_2_startRows.map Grid.ofRows
private theorem box23832_2_start_eq : (some (angleStart row23832Pattern row23832Cuts (205265626766245, 205635062673177))) = box23832_2_start := by decide +kernel

private def box23832_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_2_start.bind (run row23832Orientation.signs 27 0xb2532153b13221303210215321303210b253215321303210215321303210b19821538051502121303210738595b3b093958321532130))).map Grid.toRows)
private def box23832_2_gram0_run0 : Option (Grid 12) := box23832_2_gram0_run0Rows.map Grid.ofRows
private theorem box23832_2_gram0_run0_eq : (box23832_2_start.bind (run row23832Orientation.signs 27 0xb2532153b13221303210215321303210b253215321303210215321303210b19821538051502121303210738595b3b093958321532130)) = box23832_2_gram0_run0 := by decide +kernel

private theorem box23832_2_gram0_run : box23832_2_start.bind (run row23832Orientation.signs 27 0xb2532153b13221303210215321303210b253215321303210215321303210b19821538051502121303210738595b3b093958321532130) = box23832_2_gram0_run0 :=
  box23832_2_gram0_run0_eq

private def box23832_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_2_gram0_run0 0 0 1 11 (128678173786832) false).map Grid.toRows)
private def box23832_2_gram0_left : Option (Grid 12) := box23832_2_gram0_leftRows.map Grid.ofRows
private theorem box23832_2_gram0_left_eq : splitChild? row23832Orientation.signs box23832_2_gram0_run0 0 0 1 11 (128678173786832) false = box23832_2_gram0_left := by decide +kernel

private def box23832_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_2_gram0_run0 0 0 1 11 (128678173786832) true).map Grid.toRows)
private def box23832_2_gram0_right : Option (Grid 12) := box23832_2_gram0_rightRows.map Grid.ofRows
private theorem box23832_2_gram0_right_eq : splitChild? row23832Orientation.signs box23832_2_gram0_run0 0 0 1 11 (128678173786832) true = box23832_2_gram0_right := by decide +kernel

private def box23832_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_2_gram0_left.bind (run row23832Orientation.signs 19 0x10b3b083b13232b1b051b2318031502121303210b19891b521b581b380b3b132b05121303210))).map Grid.toRows)
private def box23832_2_gram1_run0 : Option (Grid 12) := box23832_2_gram1_run0Rows.map Grid.ofRows
private theorem box23832_2_gram1_run0_eq : (box23832_2_gram0_left.bind (run row23832Orientation.signs 19 0x10b3b083b13232b1b051b2318031502121303210b19891b521b581b380b3b132b05121303210)) = box23832_2_gram1_run0 := by decide +kernel

private theorem box23832_2_gram1_run : box23832_2_gram0_left.bind (run row23832Orientation.signs 19 0x10b3b083b13232b1b051b2318031502121303210b19891b521b581b380b3b132b05121303210) = box23832_2_gram1_run0 :=
  box23832_2_gram1_run0_eq

def box23832_2_gram1 : Tree 12 := .close 19 0x10b3b083b13232b1b051b2318031502121303210b19891b521b581b380b3b132b05121303210
private theorem box23832_2_gram1_checked : box23832_2_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_2_gram1_run (by decide +kernel)

private def box23832_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_2_gram0_right.bind (run row23832Orientation.signs 32 0x73b8b73273b8b732719073b87194b7327490321073b882b3b2532153b7322130321073b82153b73240912130321073b89083b2532153b732b6902130321073b891b5718580b3b2532153b732b051502121303210))).map Grid.toRows)
private def box23832_2_gram2_run0 : Option (Grid 12) := box23832_2_gram2_run0Rows.map Grid.ofRows
private theorem box23832_2_gram2_run0_eq : (box23832_2_gram0_right.bind (run row23832Orientation.signs 32 0x73b8b73273b8b732719073b87194b7327490321073b882b3b2532153b7322130321073b82153b73240912130321073b89083b2532153b732b6902130321073b891b5718580b3b2532153b732b051502121303210)) = box23832_2_gram2_run0 := by decide +kernel

private def box23832_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_2_gram2_run0.bind (run row23832Orientation.signs 10 0x73b8b73273b8b732719073b87194b73274903210))).map Grid.toRows)
private def box23832_2_gram2_run32 : Option (Grid 12) := box23832_2_gram2_run32Rows.map Grid.ofRows
private theorem box23832_2_gram2_run32_eq : (box23832_2_gram2_run0.bind (run row23832Orientation.signs 10 0x73b8b73273b8b732719073b87194b73274903210)) = box23832_2_gram2_run32 := by decide +kernel

private theorem box23832_2_gram2_run : box23832_2_gram0_right.bind (run row23832Orientation.signs 42 0x73b8b73273b8b732719073b87194b7327490321073b882b3b2532153b7322130321073b82153b73240912130321073b89083b2532153b732b6902130321073b891b5718580b3b2532153b732b051502121303210) = box23832_2_gram2_run32 :=
  run_from_eq row23832Orientation.signs 32 10 0x73b8b73273b8b732719073b87194b7327490321073b882b3b2532153b7322130321073b82153b73240912130321073b89083b2532153b732b6902130321073b891b5718580b3b2532153b732b051502121303210 box23832_2_gram2_run0_eq (box23832_2_gram2_run32_eq)

private def box23832_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_2_gram2_run32 0 0 1 11 (150833098581890) false).map Grid.toRows)
private def box23832_2_gram2_left : Option (Grid 12) := box23832_2_gram2_leftRows.map Grid.ofRows
private theorem box23832_2_gram2_left_eq : splitChild? row23832Orientation.signs box23832_2_gram2_run32 0 0 1 11 (150833098581890) false = box23832_2_gram2_left := by decide +kernel

private def box23832_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_2_gram2_run32 0 0 1 11 (150833098581890) true).map Grid.toRows)
private def box23832_2_gram2_right : Option (Grid 12) := box23832_2_gram2_rightRows.map Grid.ofRows
private theorem box23832_2_gram2_right_eq : splitChild? row23832Orientation.signs box23832_2_gram2_run32 0 0 1 11 (150833098581890) true = box23832_2_gram2_right := by decide +kernel

private def box23832_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_2_gram2_left.bind (run row23832Orientation.signs 32 0x8076867576a4709465b260b26592b0427532703274914091954194b042b032b0b69064909460b640924085b997b876b873b864a7428774a691b5718576a4719495b392b382b3b25360b2b732753284917491409194b064b032b0b6906490719085b953b976b873b891b573857194709495b384b39083b253425360b2b7327491409143519541534194b032b0b690428780b360b254b143b1b051))).map Grid.toRows)
private def box23832_2_gram3_run0 : Option (Grid 12) := box23832_2_gram3_run0Rows.map Grid.ofRows
private theorem box23832_2_gram3_run0_eq : (box23832_2_gram2_left.bind (run row23832Orientation.signs 32 0x8076867576a4709465b260b26592b0427532703274914091954194b042b032b0b69064909460b640924085b997b876b873b864a7428774a691b5718576a4719495b392b382b3b25360b2b732753284917491409194b064b032b0b6906490719085b953b976b873b891b573857194709495b384b39083b253425360b2b7327491409143519541534194b032b0b690428780b360b254b143b1b051)) = box23832_2_gram3_run0 := by decide +kernel

private def box23832_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_2_gram3_run0.bind (run row23832Orientation.signs 32 0x8076867576a4709465b260b26592b0427532703274914091954194b042b032b0b69064909460b640924085b997b876b873b864a7428774a691b5718576a4719495b392b382b3b25360b2b732753284917491409194b064b032b0))).map Grid.toRows)
private def box23832_2_gram3_run32 : Option (Grid 12) := box23832_2_gram3_run32Rows.map Grid.ofRows
private theorem box23832_2_gram3_run32_eq : (box23832_2_gram3_run0.bind (run row23832Orientation.signs 32 0x8076867576a4709465b260b26592b0427532703274914091954194b042b032b0b69064909460b640924085b997b876b873b864a7428774a691b5718576a4719495b392b382b3b25360b2b732753284917491409194b064b032b0)) = box23832_2_gram3_run32 := by decide +kernel

private def box23832_2_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_2_gram3_run32.bind (run row23832Orientation.signs 13 0x8076867576a4709465b260b26592b04275327032749140919541))).map Grid.toRows)
private def box23832_2_gram3_run64 : Option (Grid 12) := box23832_2_gram3_run64Rows.map Grid.ofRows
private theorem box23832_2_gram3_run64_eq : (box23832_2_gram3_run32.bind (run row23832Orientation.signs 13 0x8076867576a4709465b260b26592b04275327032749140919541)) = box23832_2_gram3_run64 := by decide +kernel

private theorem box23832_2_gram3_run : box23832_2_gram2_left.bind (run row23832Orientation.signs 77 0x8076867576a4709465b260b26592b0427532703274914091954194b042b032b0b69064909460b640924085b997b876b873b864a7428774a691b5718576a4719495b392b382b3b25360b2b732753284917491409194b064b032b0b6906490719085b953b976b873b891b573857194709495b384b39083b253425360b2b7327491409143519541534194b032b0b690428780b360b254b143b1b051) = box23832_2_gram3_run64 :=
  run_from_eq row23832Orientation.signs 32 45 0x8076867576a4709465b260b26592b0427532703274914091954194b042b032b0b69064909460b640924085b997b876b873b864a7428774a691b5718576a4719495b392b382b3b25360b2b732753284917491409194b064b032b0b6906490719085b953b976b873b891b573857194709495b384b39083b253425360b2b7327491409143519541534194b032b0b690428780b360b254b143b1b051 box23832_2_gram3_run0_eq (run_from_eq row23832Orientation.signs 32 13 0x8076867576a4709465b260b26592b0427532703274914091954194b042b032b0b69064909460b640924085b997b876b873b864a7428774a691b5718576a4719495b392b382b3b25360b2b732753284917491409194b064b032b0 box23832_2_gram3_run32_eq (box23832_2_gram3_run64_eq))

def box23832_2_gram3 : Tree 12 := .close 77 0x8076867576a4709465b260b26592b0427532703274914091954194b042b032b0b69064909460b640924085b997b876b873b864a7428774a691b5718576a4719495b392b382b3b25360b2b732753284917491409194b064b032b0b6906490719085b953b976b873b891b573857194709495b384b39083b253425360b2b7327491409143519541534194b032b0b690428780b360b254b143b1b051
private theorem box23832_2_gram3_checked : box23832_2_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box23832_2_gram3_run (by decide +kernel)

private def box23832_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_2_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_2_gram4_run0 : Option (Grid 12) := box23832_2_gram4_run0Rows.map Grid.ofRows
private theorem box23832_2_gram4_run0_eq : (box23832_2_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_2_gram4_run0 := by decide +kernel

private theorem box23832_2_gram4_run : box23832_2_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_2_gram4_run0 :=
  box23832_2_gram4_run0_eq

def box23832_2_gram4 : Tree 12 := .close 1 0xb031
private theorem box23832_2_gram4_checked : box23832_2_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_2_gram4_run (by decide +kernel)

def box23832_2_gram2 : Tree 12 := .split 42 0x73b8b73273b8b732719073b87194b7327490321073b882b3b2532153b7322130321073b82153b73240912130321073b89083b2532153b732b6902130321073b891b5718580b3b2532153b732b051502121303210 1 11 (150833098581890) box23832_2_gram3 box23832_2_gram4
private theorem box23832_2_gram2_checked : box23832_2_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_2_gram2_run box23832_2_gram2_left_eq box23832_2_gram2_right_eq box23832_2_gram3_checked box23832_2_gram4_checked

def box23832_2_gram0 : Tree 12 := .split 27 0xb2532153b13221303210215321303210b253215321303210215321303210b19821538051502121303210738595b3b093958321532130 1 11 (128678173786832) box23832_2_gram1 box23832_2_gram2
private theorem box23832_2_gram0_checked : box23832_2_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_2_start = true :=
  Tree.checkToFrom_split_eq box23832_2_gram0_run box23832_2_gram0_left_eq box23832_2_gram0_right_eq box23832_2_gram1_checked box23832_2_gram2_checked

def box23832_2 : CoherenceTree 12 := .box box23832_2_gram0

theorem box23832_2_checked : box23832_2.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box23832_2_gram0)
    box23832_2_start_eq box23832_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
