module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28709 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28709_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28709Pattern row28709Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box28709_4_start : Option (Grid 12) := box28709_4_startRows.map Grid.ofRows
private theorem box28709_4_start_eq : (some (angleStart row28709Pattern row28709Cuts (208221114021707, 208590549928640))) = box28709_4_start := by decide +kernel

private def box28709_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_4_start.bind (run row28709Orientation.signs 9 0x43a9b398649794a086b9b9a8b9a3409194a0))).map Grid.toRows)
private def box28709_4_gram0_run0 : Option (Grid 12) := box28709_4_gram0_run0Rows.map Grid.ofRows
private theorem box28709_4_gram0_run0_eq : (box28709_4_start.bind (run row28709Orientation.signs 9 0x43a9b398649794a086b9b9a8b9a3409194a0)) = box28709_4_gram0_run0 := by decide +kernel

private theorem box28709_4_gram0_run : box28709_4_start.bind (run row28709Orientation.signs 9 0x43a9b398649794a086b9b9a8b9a3409194a0) = box28709_4_gram0_run0 :=
  box28709_4_gram0_run0_eq

private def box28709_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_4_gram0_run0 0 0 1 10 (169529791457216) false).map Grid.toRows)
private def box28709_4_gram0_left : Option (Grid 12) := box28709_4_gram0_leftRows.map Grid.ofRows
private theorem box28709_4_gram0_left_eq : splitChild? row28709Orientation.signs box28709_4_gram0_run0 0 0 1 10 (169529791457216) false = box28709_4_gram0_left := by decide +kernel

private def box28709_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_4_gram0_run0 0 0 1 10 (169529791457216) true).map Grid.toRows)
private def box28709_4_gram0_right : Option (Grid 12) := box28709_4_gram0_rightRows.map Grid.ofRows
private theorem box28709_4_gram0_right_eq : splitChild? row28709Orientation.signs box28709_4_gram0_run0 0 0 1 10 (169529791457216) true = box28709_4_gram0_right := by decide +kernel

private def box28709_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_4_gram0_left.bind (run row28709Orientation.signs 32 0x70627691709160a997b8b9a8b7a8a6976175a7947194a6b375b391a37563b653a1439043763275b14391a78173815341a03132b094a0ba40762043a9b0a8619773947194609454b391a381a39083b273a143b04390437381a0318031403194a03270ba4043a997b8b28771b473947094b78494a384a381a39083a143b04390438491649173914391b09170914091827197b8b7a8b0a8b198719491a381a380a3a14343a1a781a031))).map Grid.toRows)
private def box28709_4_gram1_run0 : Option (Grid 12) := box28709_4_gram1_run0Rows.map Grid.ofRows
private theorem box28709_4_gram1_run0_eq : (box28709_4_gram0_left.bind (run row28709Orientation.signs 32 0x70627691709160a997b8b9a8b7a8a6976175a7947194a6b375b391a37563b653a1439043763275b14391a78173815341a03132b094a0ba40762043a9b0a8619773947194609454b391a381a39083b273a143b04390437381a0318031403194a03270ba4043a997b8b28771b473947094b78494a384a381a39083a143b04390438491649173914391b09170914091827197b8b7a8b0a8b198719491a381a380a3a14343a1a781a031)) = box28709_4_gram1_run0 := by decide +kernel

private def box28709_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_4_gram1_run0.bind (run row28709Orientation.signs 32 0x70627691709160a997b8b9a8b7a8a6976175a7947194a6b375b391a37563b653a1439043763275b14391a78173815341a03132b094a0ba40762043a9b0a8619773947194609454b391a381a39083b273a143b04390437381a0318031403194a03270ba4043a997b8))).map Grid.toRows)
private def box28709_4_gram1_run32 : Option (Grid 12) := box28709_4_gram1_run32Rows.map Grid.ofRows
private theorem box28709_4_gram1_run32_eq : (box28709_4_gram1_run0.bind (run row28709Orientation.signs 32 0x70627691709160a997b8b9a8b7a8a6976175a7947194a6b375b391a37563b653a1439043763275b14391a78173815341a03132b094a0ba40762043a9b0a8619773947194609454b391a381a39083b273a143b04390437381a0318031403194a03270ba4043a997b8)) = box28709_4_gram1_run32 := by decide +kernel

private def box28709_4_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_4_gram1_run32.bind (run row28709Orientation.signs 20 0x70627691709160a997b8b9a8b7a8a6976175a7947194a6b375b391a37563b653a1439043763275b1))).map Grid.toRows)
private def box28709_4_gram1_run64 : Option (Grid 12) := box28709_4_gram1_run64Rows.map Grid.ofRows
private theorem box28709_4_gram1_run64_eq : (box28709_4_gram1_run32.bind (run row28709Orientation.signs 20 0x70627691709160a997b8b9a8b7a8a6976175a7947194a6b375b391a37563b653a1439043763275b1)) = box28709_4_gram1_run64 := by decide +kernel

private theorem box28709_4_gram1_run : box28709_4_gram0_left.bind (run row28709Orientation.signs 84 0x70627691709160a997b8b9a8b7a8a6976175a7947194a6b375b391a37563b653a1439043763275b14391a78173815341a03132b094a0ba40762043a9b0a8619773947194609454b391a381a39083b273a143b04390437381a0318031403194a03270ba4043a997b8b28771b473947094b78494a384a381a39083a143b04390438491649173914391b09170914091827197b8b7a8b0a8b198719491a381a380a3a14343a1a781a031) = box28709_4_gram1_run64 :=
  run_from_eq row28709Orientation.signs 32 52 0x70627691709160a997b8b9a8b7a8a6976175a7947194a6b375b391a37563b653a1439043763275b14391a78173815341a03132b094a0ba40762043a9b0a8619773947194609454b391a381a39083b273a143b04390437381a0318031403194a03270ba4043a997b8b28771b473947094b78494a384a381a39083a143b04390438491649173914391b09170914091827197b8b7a8b0a8b198719491a381a380a3a14343a1a781a031 box28709_4_gram1_run0_eq (run_from_eq row28709Orientation.signs 32 20 0x70627691709160a997b8b9a8b7a8a6976175a7947194a6b375b391a37563b653a1439043763275b14391a78173815341a03132b094a0ba40762043a9b0a8619773947194609454b391a381a39083b273a143b04390437381a0318031403194a03270ba4043a997b8 box28709_4_gram1_run32_eq (box28709_4_gram1_run64_eq))

def box28709_4_gram1 : Tree 12 := .close 84 0x70627691709160a997b8b9a8b7a8a6976175a7947194a6b375b391a37563b653a1439043763275b14391a78173815341a03132b094a0ba40762043a9b0a8619773947194609454b391a381a39083b273a143b04390437381a0318031403194a03270ba4043a997b8b28771b473947094b78494a384a381a39083a143b04390438491649173914391b09170914091827197b8b7a8b0a8b198719491a381a380a3a14343a1a781a031
private theorem box28709_4_gram1_checked : box28709_4_gram1.checkToFrom row28709Orientation.signs (fun _ => false) box28709_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box28709_4_gram1_run (by decide +kernel)

private def box28709_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_4_gram0_right.bind (run row28709Orientation.signs 32 0x85ba86a9b9a861b5a6b3ba40b65354b3b043b051b398b19897b8b9a8b7a8ba40b043a781b051a541543143a95043543194a043a954b3409190834391803194a0b19891a381a3a031))).map Grid.toRows)
private def box28709_4_gram2_run0 : Option (Grid 12) := box28709_4_gram2_run0Rows.map Grid.ofRows
private theorem box28709_4_gram2_run0_eq : (box28709_4_gram0_right.bind (run row28709Orientation.signs 32 0x85ba86a9b9a861b5a6b3ba40b65354b3b043b051b398b19897b8b9a8b7a8ba40b043a781b051a541543143a95043543194a043a954b3409190834391803194a0b19891a381a3a031)) = box28709_4_gram2_run0 := by decide +kernel

private def box28709_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_4_gram2_run0.bind (run row28709Orientation.signs 4 0x85ba86a9b9a861b5))).map Grid.toRows)
private def box28709_4_gram2_run32 : Option (Grid 12) := box28709_4_gram2_run32Rows.map Grid.ofRows
private theorem box28709_4_gram2_run32_eq : (box28709_4_gram2_run0.bind (run row28709Orientation.signs 4 0x85ba86a9b9a861b5)) = box28709_4_gram2_run32 := by decide +kernel

private theorem box28709_4_gram2_run : box28709_4_gram0_right.bind (run row28709Orientation.signs 36 0x85ba86a9b9a861b5a6b3ba40b65354b3b043b051b398b19897b8b9a8b7a8ba40b043a781b051a541543143a95043543194a043a954b3409190834391803194a0b19891a381a3a031) = box28709_4_gram2_run32 :=
  run_from_eq row28709Orientation.signs 32 4 0x85ba86a9b9a861b5a6b3ba40b65354b3b043b051b398b19897b8b9a8b7a8ba40b043a781b051a541543143a95043543194a043a954b3409190834391803194a0b19891a381a3a031 box28709_4_gram2_run0_eq (box28709_4_gram2_run32_eq)

private def box28709_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_4_gram2_run32 0 0 1 10 (189060170692928) false).map Grid.toRows)
private def box28709_4_gram2_left : Option (Grid 12) := box28709_4_gram2_leftRows.map Grid.ofRows
private theorem box28709_4_gram2_left_eq : splitChild? row28709Orientation.signs box28709_4_gram2_run32 0 0 1 10 (189060170692928) false = box28709_4_gram2_left := by decide +kernel

private def box28709_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_4_gram2_run32 0 0 1 10 (189060170692928) true).map Grid.toRows)
private def box28709_4_gram2_right : Option (Grid 12) := box28709_4_gram2_rightRows.map Grid.ofRows
private theorem box28709_4_gram2_right_eq : splitChild? row28709Orientation.signs box28709_4_gram2_run32 0 0 1 10 (189060170692928) true = box28709_4_gram2_right := by decide +kernel

private def box28709_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_4_gram2_left.bind (run row28709Orientation.signs 23 0xb0636072706276917091978161b571949083b6539781b0515341803194a043a060a9b398b198719491a381a3a031))).map Grid.toRows)
private def box28709_4_gram3_run0 : Option (Grid 12) := box28709_4_gram3_run0Rows.map Grid.ofRows
private theorem box28709_4_gram3_run0_eq : (box28709_4_gram2_left.bind (run row28709Orientation.signs 23 0xb0636072706276917091978161b571949083b6539781b0515341803194a043a060a9b398b198719491a381a3a031)) = box28709_4_gram3_run0 := by decide +kernel

private theorem box28709_4_gram3_run : box28709_4_gram2_left.bind (run row28709Orientation.signs 23 0xb0636072706276917091978161b571949083b6539781b0515341803194a043a060a9b398b198719491a381a3a031) = box28709_4_gram3_run0 :=
  box28709_4_gram3_run0_eq

def box28709_4_gram3 : Tree 12 := .close 23 0xb0636072706276917091978161b571949083b6539781b0515341803194a043a060a9b398b198719491a381a3a031
private theorem box28709_4_gram3_checked : box28709_4_gram3.checkToFrom row28709Orientation.signs (fun _ => false) box28709_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box28709_4_gram3_run (by decide +kernel)

private def box28709_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_4_gram2_right.bind (run row28709Orientation.signs 28 0x709676946094906464b390836072706264914391709140919781768194a0762060a9618571947094609464b391a381a390a380a343a1a031))).map Grid.toRows)
private def box28709_4_gram4_run0 : Option (Grid 12) := box28709_4_gram4_run0Rows.map Grid.ofRows
private theorem box28709_4_gram4_run0_eq : (box28709_4_gram2_right.bind (run row28709Orientation.signs 28 0x709676946094906464b390836072706264914391709140919781768194a0762060a9618571947094609464b391a381a390a380a343a1a031)) = box28709_4_gram4_run0 := by decide +kernel

private theorem box28709_4_gram4_run : box28709_4_gram2_right.bind (run row28709Orientation.signs 28 0x709676946094906464b390836072706264914391709140919781768194a0762060a9618571947094609464b391a381a390a380a343a1a031) = box28709_4_gram4_run0 :=
  box28709_4_gram4_run0_eq

def box28709_4_gram4 : Tree 12 := .close 28 0x709676946094906464b390836072706264914391709140919781768194a0762060a9618571947094609464b391a381a390a380a343a1a031
private theorem box28709_4_gram4_checked : box28709_4_gram4.checkToFrom row28709Orientation.signs (fun _ => false) box28709_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box28709_4_gram4_run (by decide +kernel)

def box28709_4_gram2 : Tree 12 := .split 36 0x85ba86a9b9a861b5a6b3ba40b65354b3b043b051b398b19897b8b9a8b7a8ba40b043a781b051a541543143a95043543194a043a954b3409190834391803194a0b19891a381a3a031 1 10 (189060170692928) box28709_4_gram3 box28709_4_gram4
private theorem box28709_4_gram2_checked : box28709_4_gram2.checkToFrom row28709Orientation.signs (fun _ => false) box28709_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box28709_4_gram2_run box28709_4_gram2_left_eq box28709_4_gram2_right_eq box28709_4_gram3_checked box28709_4_gram4_checked

def box28709_4_gram0 : Tree 12 := .split 9 0x43a9b398649794a086b9b9a8b9a3409194a0 1 10 (169529791457216) box28709_4_gram1 box28709_4_gram2
private theorem box28709_4_gram0_checked : box28709_4_gram0.checkToFrom row28709Orientation.signs (fun _ => false) box28709_4_start = true :=
  Tree.checkToFrom_split_eq box28709_4_gram0_run box28709_4_gram0_left_eq box28709_4_gram0_right_eq box28709_4_gram1_checked box28709_4_gram2_checked

def box28709_4 : CoherenceTree 12 := .box box28709_4_gram0

theorem box28709_4_checked : box28709_4.withAngles row28709Pattern row28709Orientation.signs row28709Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28709Pattern) (s := row28709Orientation.signs) (cuts := row28709Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box28709_4_gram0)
    box28709_4_start_eq box28709_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
