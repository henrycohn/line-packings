module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17094 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17094_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17094Pattern row17094Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box17094_7_start : Option (Grid 12) := box17094_7_startRows.map Grid.ofRows
private theorem box17094_7_start_eq : (some (angleStart row17094Pattern row17094Cuts (207851678114774, 208221114021707))) = box17094_7_start := by decide +kernel

private def box17094_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_7_start.bind (run row17094Orientation.signs 1 0xa6b7))).map Grid.toRows)
private def box17094_7_gram0_run0 : Option (Grid 12) := box17094_7_gram0_run0Rows.map Grid.ofRows
private theorem box17094_7_gram0_run0_eq : (box17094_7_start.bind (run row17094Orientation.signs 1 0xa6b7)) = box17094_7_gram0_run0 := by decide +kernel

private theorem box17094_7_gram0_run : box17094_7_start.bind (run row17094Orientation.signs 1 0xa6b7) = box17094_7_gram0_run0 :=
  box17094_7_gram0_run0_eq

private def box17094_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_7_gram0_run0 0 0 4 7 (-131280148111517) false).map Grid.toRows)
private def box17094_7_gram0_left : Option (Grid 12) := box17094_7_gram0_leftRows.map Grid.ofRows
private theorem box17094_7_gram0_left_eq : splitChild? row17094Orientation.signs box17094_7_gram0_run0 0 0 4 7 (-131280148111517) false = box17094_7_gram0_left := by decide +kernel

private def box17094_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_7_gram0_run0 0 0 4 7 (-131280148111517) true).map Grid.toRows)
private def box17094_7_gram0_right : Option (Grid 12) := box17094_7_gram0_rightRows.map Grid.ofRows
private theorem box17094_7_gram0_right_eq : splitChild? row17094Orientation.signs box17094_7_gram0_run0 0 0 4 7 (-131280148111517) true = box17094_7_gram0_right := by decide +kernel

private theorem box17094_7_gram1_run : box17094_7_gram0_left.bind (run row17094Orientation.signs 0 0x0) = box17094_7_gram0_left :=
  run_from_zero row17094Orientation.signs 0 box17094_7_gram0_left

private def box17094_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_7_gram0_left 0 0 4 7 (-169750631066612) false).map Grid.toRows)
private def box17094_7_gram1_left : Option (Grid 12) := box17094_7_gram1_leftRows.map Grid.ofRows
private theorem box17094_7_gram1_left_eq : splitChild? row17094Orientation.signs box17094_7_gram0_left 0 0 4 7 (-169750631066612) false = box17094_7_gram1_left := by decide +kernel

private def box17094_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_7_gram0_left 0 0 4 7 (-169750631066612) true).map Grid.toRows)
private def box17094_7_gram1_right : Option (Grid 12) := box17094_7_gram1_rightRows.map Grid.ofRows
private theorem box17094_7_gram1_right_eq : splitChild? row17094Orientation.signs box17094_7_gram0_left 0 0 4 7 (-169750631066612) true = box17094_7_gram1_right := by decide +kernel

private def box17094_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_7_gram1_left.bind (run row17094Orientation.signs 14 0x879598b7718487a17164b8a287a2a6b7b276a276b7a471a461a4a674))).map Grid.toRows)
private def box17094_7_gram2_run0 : Option (Grid 12) := box17094_7_gram2_run0Rows.map Grid.ofRows
private theorem box17094_7_gram2_run0_eq : (box17094_7_gram1_left.bind (run row17094Orientation.signs 14 0x879598b7718487a17164b8a287a2a6b7b276a276b7a471a461a4a674)) = box17094_7_gram2_run0 := by decide +kernel

private theorem box17094_7_gram2_run : box17094_7_gram1_left.bind (run row17094Orientation.signs 14 0x879598b7718487a17164b8a287a2a6b7b276a276b7a471a461a4a674) = box17094_7_gram2_run0 :=
  box17094_7_gram2_run0_eq

private def box17094_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_7_gram2_run0 0 0 4 7 (-188985872544160) false).map Grid.toRows)
private def box17094_7_gram2_left : Option (Grid 12) := box17094_7_gram2_leftRows.map Grid.ofRows
private theorem box17094_7_gram2_left_eq : splitChild? row17094Orientation.signs box17094_7_gram2_run0 0 0 4 7 (-188985872544160) false = box17094_7_gram2_left := by decide +kernel

private def box17094_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_7_gram2_run0 0 0 4 7 (-188985872544160) true).map Grid.toRows)
private def box17094_7_gram2_right : Option (Grid 12) := box17094_7_gram2_rightRows.map Grid.ofRows
private theorem box17094_7_gram2_right_eq : splitChild? row17094Orientation.signs box17094_7_gram2_run0 0 0 4 7 (-188985872544160) true = box17094_7_gram2_right := by decide +kernel

private def box17094_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_7_gram2_left.bind (run row17094Orientation.signs 24 0x42b5b2a4a27474bab79898b7b8a797b642b58795b6a47562654287a198b7a6b765b797b6b2764276b7a4b6a471a4a674))).map Grid.toRows)
private def box17094_7_gram3_run0 : Option (Grid 12) := box17094_7_gram3_run0Rows.map Grid.ofRows
private theorem box17094_7_gram3_run0_eq : (box17094_7_gram2_left.bind (run row17094Orientation.signs 24 0x42b5b2a4a27474bab79898b7b8a797b642b58795b6a47562654287a198b7a6b765b797b6b2764276b7a4b6a471a4a674)) = box17094_7_gram3_run0 := by decide +kernel

private theorem box17094_7_gram3_run : box17094_7_gram2_left.bind (run row17094Orientation.signs 24 0x42b5b2a4a27474bab79898b7b8a797b642b58795b6a47562654287a198b7a6b765b797b6b2764276b7a4b6a471a4a674) = box17094_7_gram3_run0 :=
  box17094_7_gram3_run0_eq

def box17094_7_gram3 : Tree 12 := .close 24 0x42b5b2a4a27474bab79898b7b8a797b642b58795b6a47562654287a198b7a6b765b797b6b2764276b7a4b6a471a4a674
private theorem box17094_7_gram3_checked : box17094_7_gram3.checkToFrom row17094Orientation.signs (fun _ => false) box17094_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box17094_7_gram3_run (by decide +kernel)

private def box17094_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_7_gram2_right.bind (run row17094Orientation.signs 6 0x42b5b2a442b5b2a4a2744276))).map Grid.toRows)
private def box17094_7_gram4_run0 : Option (Grid 12) := box17094_7_gram4_run0Rows.map Grid.ofRows
private theorem box17094_7_gram4_run0_eq : (box17094_7_gram2_right.bind (run row17094Orientation.signs 6 0x42b5b2a442b5b2a4a2744276)) = box17094_7_gram4_run0 := by decide +kernel

private theorem box17094_7_gram4_run : box17094_7_gram2_right.bind (run row17094Orientation.signs 6 0x42b5b2a442b5b2a4a2744276) = box17094_7_gram4_run0 :=
  box17094_7_gram4_run0_eq

def box17094_7_gram4 : Tree 12 := .close 6 0x42b5b2a442b5b2a4a2744276
private theorem box17094_7_gram4_checked : box17094_7_gram4.checkToFrom row17094Orientation.signs (fun _ => false) box17094_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box17094_7_gram4_run (by decide +kernel)

def box17094_7_gram2 : Tree 12 := .split 14 0x879598b7718487a17164b8a287a2a6b7b276a276b7a471a461a4a674 4 7 (-188985872544160) box17094_7_gram3 box17094_7_gram4
private theorem box17094_7_gram2_checked : box17094_7_gram2.checkToFrom row17094Orientation.signs (fun _ => false) box17094_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box17094_7_gram2_run box17094_7_gram2_left_eq box17094_7_gram2_right_eq box17094_7_gram3_checked box17094_7_gram4_checked

private def box17094_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_7_gram1_right.bind (run row17094Orientation.signs 32 0x1083804384a281a28042432140212130321082a7a27642b58795b2a4218484a2a6727562a6426542213065b782a797b6a27642b58795b6a4a6727562a642321098ba65b7a9b697b6b276a276a985b975a5b4b6a4a964a6727562a642a54298b765b794b754b797b694b65476a276b6a4b8a287a2a672a64265b7b276a276b6a42184a672a6426542a2764276b7a4a674))).map Grid.toRows)
private def box17094_7_gram5_run0 : Option (Grid 12) := box17094_7_gram5_run0Rows.map Grid.ofRows
private theorem box17094_7_gram5_run0_eq : (box17094_7_gram1_right.bind (run row17094Orientation.signs 32 0x1083804384a281a28042432140212130321082a7a27642b58795b2a4218484a2a6727562a6426542213065b782a797b6a27642b58795b6a4a6727562a642321098ba65b7a9b697b6b276a276a985b975a5b4b6a4a964a6727562a642a54298b765b794b754b797b694b65476a276b6a4b8a287a2a672a64265b7b276a276b6a42184a672a6426542a2764276b7a4a674)) = box17094_7_gram5_run0 := by decide +kernel

private def box17094_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_7_gram5_run0.bind (run row17094Orientation.signs 32 0x1083804384a281a28042432140212130321082a7a27642b58795b2a4218484a2a6727562a6426542213065b782a797b6a27642b58795b6a4a6727562a642321098ba65b7a9b697b6b276a276a985b975))).map Grid.toRows)
private def box17094_7_gram5_run32 : Option (Grid 12) := box17094_7_gram5_run32Rows.map Grid.ofRows
private theorem box17094_7_gram5_run32_eq : (box17094_7_gram5_run0.bind (run row17094Orientation.signs 32 0x1083804384a281a28042432140212130321082a7a27642b58795b2a4218484a2a6727562a6426542213065b782a797b6a27642b58795b6a4a6727562a642321098ba65b7a9b697b6b276a276a985b975)) = box17094_7_gram5_run32 := by decide +kernel

private def box17094_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_7_gram5_run32.bind (run row17094Orientation.signs 8 0x1083804384a281a28042432140212130))).map Grid.toRows)
private def box17094_7_gram5_run64 : Option (Grid 12) := box17094_7_gram5_run64Rows.map Grid.ofRows
private theorem box17094_7_gram5_run64_eq : (box17094_7_gram5_run32.bind (run row17094Orientation.signs 8 0x1083804384a281a28042432140212130)) = box17094_7_gram5_run64 := by decide +kernel

private theorem box17094_7_gram5_run : box17094_7_gram1_right.bind (run row17094Orientation.signs 72 0x1083804384a281a28042432140212130321082a7a27642b58795b2a4218484a2a6727562a6426542213065b782a797b6a27642b58795b6a4a6727562a642321098ba65b7a9b697b6b276a276a985b975a5b4b6a4a964a6727562a642a54298b765b794b754b797b694b65476a276b6a4b8a287a2a672a64265b7b276a276b6a42184a672a6426542a2764276b7a4a674) = box17094_7_gram5_run64 :=
  run_from_eq row17094Orientation.signs 32 40 0x1083804384a281a28042432140212130321082a7a27642b58795b2a4218484a2a6727562a6426542213065b782a797b6a27642b58795b6a4a6727562a642321098ba65b7a9b697b6b276a276a985b975a5b4b6a4a964a6727562a642a54298b765b794b754b797b694b65476a276b6a4b8a287a2a672a64265b7b276a276b6a42184a672a6426542a2764276b7a4a674 box17094_7_gram5_run0_eq (run_from_eq row17094Orientation.signs 32 8 0x1083804384a281a28042432140212130321082a7a27642b58795b2a4218484a2a6727562a6426542213065b782a797b6a27642b58795b6a4a6727562a642321098ba65b7a9b697b6b276a276a985b975 box17094_7_gram5_run32_eq (box17094_7_gram5_run64_eq))

def box17094_7_gram5 : Tree 12 := .close 72 0x1083804384a281a28042432140212130321082a7a27642b58795b2a4218484a2a6727562a6426542213065b782a797b6a27642b58795b6a4a6727562a642321098ba65b7a9b697b6b276a276a985b975a5b4b6a4a964a6727562a642a54298b765b794b754b797b694b65476a276b6a4b8a287a2a672a64265b7b276a276b6a42184a672a6426542a2764276b7a4a674
private theorem box17094_7_gram5_checked : box17094_7_gram5.checkToFrom row17094Orientation.signs (fun _ => false) box17094_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box17094_7_gram5_run (by decide +kernel)

def box17094_7_gram1 : Tree 12 := .split 0 0x0 4 7 (-169750631066612) box17094_7_gram2 box17094_7_gram5
private theorem box17094_7_gram1_checked : box17094_7_gram1.checkToFrom row17094Orientation.signs (fun _ => false) box17094_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box17094_7_gram1_run box17094_7_gram1_left_eq box17094_7_gram1_right_eq box17094_7_gram2_checked box17094_7_gram5_checked

private def box17094_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_7_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674))).map Grid.toRows)
private def box17094_7_gram6_run0 : Option (Grid 12) := box17094_7_gram6_run0Rows.map Grid.ofRows
private theorem box17094_7_gram6_run0_eq : (box17094_7_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674)) = box17094_7_gram6_run0 := by decide +kernel

private theorem box17094_7_gram6_run : box17094_7_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674) = box17094_7_gram6_run0 :=
  box17094_7_gram6_run0_eq

def box17094_7_gram6 : Tree 12 := .close 2 0x62a7a674
private theorem box17094_7_gram6_checked : box17094_7_gram6.checkToFrom row17094Orientation.signs (fun _ => false) box17094_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box17094_7_gram6_run (by decide +kernel)

def box17094_7_gram0 : Tree 12 := .split 1 0xa6b7 4 7 (-131280148111517) box17094_7_gram1 box17094_7_gram6
private theorem box17094_7_gram0_checked : box17094_7_gram0.checkToFrom row17094Orientation.signs (fun _ => false) box17094_7_start = true :=
  Tree.checkToFrom_split_eq box17094_7_gram0_run box17094_7_gram0_left_eq box17094_7_gram0_right_eq box17094_7_gram1_checked box17094_7_gram6_checked

def box17094_7 : CoherenceTree 12 := .box box17094_7_gram0

theorem box17094_7_checked : box17094_7.withAngles row17094Pattern row17094Orientation.signs row17094Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17094Pattern) (s := row17094Orientation.signs) (cuts := row17094Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box17094_7_gram0)
    box17094_7_start_eq box17094_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
