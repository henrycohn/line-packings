module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17094 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17094_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17094Pattern row17094Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box17094_5_start : Option (Grid 12) := box17094_5_startRows.map Grid.ofRows
private theorem box17094_5_start_eq : (some (angleStart row17094Pattern row17094Cuts (207112806300908, 207482242207841))) = box17094_5_start := by decide +kernel

private def box17094_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_5_start.bind (run row17094Orientation.signs 1 0xa6b7))).map Grid.toRows)
private def box17094_5_gram0_run0 : Option (Grid 12) := box17094_5_gram0_run0Rows.map Grid.ofRows
private theorem box17094_5_gram0_run0_eq : (box17094_5_start.bind (run row17094Orientation.signs 1 0xa6b7)) = box17094_5_gram0_run0 := by decide +kernel

private theorem box17094_5_gram0_run : box17094_5_start.bind (run row17094Orientation.signs 1 0xa6b7) = box17094_5_gram0_run0 :=
  box17094_5_gram0_run0_eq

private def box17094_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_5_gram0_run0 0 0 4 7 (-130003205782059) false).map Grid.toRows)
private def box17094_5_gram0_left : Option (Grid 12) := box17094_5_gram0_leftRows.map Grid.ofRows
private theorem box17094_5_gram0_left_eq : splitChild? row17094Orientation.signs box17094_5_gram0_run0 0 0 4 7 (-130003205782059) false = box17094_5_gram0_left := by decide +kernel

private def box17094_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_5_gram0_run0 0 0 4 7 (-130003205782059) true).map Grid.toRows)
private def box17094_5_gram0_right : Option (Grid 12) := box17094_5_gram0_rightRows.map Grid.ofRows
private theorem box17094_5_gram0_right_eq : splitChild? row17094Orientation.signs box17094_5_gram0_run0 0 0 4 7 (-130003205782059) true = box17094_5_gram0_right := by decide +kernel

private theorem box17094_5_gram1_run : box17094_5_gram0_left.bind (run row17094Orientation.signs 0 0x0) = box17094_5_gram0_left :=
  run_from_zero row17094Orientation.signs 0 box17094_5_gram0_left

private def box17094_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_5_gram0_left 0 0 4 7 (-168742723994950) false).map Grid.toRows)
private def box17094_5_gram1_left : Option (Grid 12) := box17094_5_gram1_leftRows.map Grid.ofRows
private theorem box17094_5_gram1_left_eq : splitChild? row17094Orientation.signs box17094_5_gram0_left 0 0 4 7 (-168742723994950) false = box17094_5_gram1_left := by decide +kernel

private def box17094_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_5_gram0_left 0 0 4 7 (-168742723994950) true).map Grid.toRows)
private def box17094_5_gram1_right : Option (Grid 12) := box17094_5_gram1_rightRows.map Grid.ofRows
private theorem box17094_5_gram1_right_eq : splitChild? row17094Orientation.signs box17094_5_gram0_left 0 0 4 7 (-168742723994950) true = box17094_5_gram1_right := by decide +kernel

private def box17094_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_5_gram1_left.bind (run row17094Orientation.signs 15 0x71a8879598b787a1b841716487a2b142b276a2764276b7a471a461a4a674))).map Grid.toRows)
private def box17094_5_gram2_run0 : Option (Grid 12) := box17094_5_gram2_run0Rows.map Grid.ofRows
private theorem box17094_5_gram2_run0_eq : (box17094_5_gram1_left.bind (run row17094Orientation.signs 15 0x71a8879598b787a1b841716487a2b142b276a2764276b7a471a461a4a674)) = box17094_5_gram2_run0 := by decide +kernel

private theorem box17094_5_gram2_run : box17094_5_gram1_left.bind (run row17094Orientation.signs 15 0x71a8879598b787a1b841716487a2b142b276a2764276b7a471a461a4a674) = box17094_5_gram2_run0 :=
  box17094_5_gram2_run0_eq

private def box17094_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_5_gram2_run0 0 0 4 7 (-188112483101396) false).map Grid.toRows)
private def box17094_5_gram2_left : Option (Grid 12) := box17094_5_gram2_leftRows.map Grid.ofRows
private theorem box17094_5_gram2_left_eq : splitChild? row17094Orientation.signs box17094_5_gram2_run0 0 0 4 7 (-188112483101396) false = box17094_5_gram2_left := by decide +kernel

private def box17094_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_5_gram2_run0 0 0 4 7 (-188112483101396) true).map Grid.toRows)
private def box17094_5_gram2_right : Option (Grid 12) := box17094_5_gram2_rightRows.map Grid.ofRows
private theorem box17094_5_gram2_right_eq : splitChild? row17094Orientation.signs box17094_5_gram2_run0 0 0 4 7 (-188112483101396) true = box17094_5_gram2_right := by decide +kernel

private def box17094_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_5_gram2_left.bind (run row17094Orientation.signs 22 0xb976b9859785b6a47562654287a1b84184ba98b7a6b765b7b8a781a7b89797b64276b7a4b6a471a4a674b174))).map Grid.toRows)
private def box17094_5_gram3_run0 : Option (Grid 12) := box17094_5_gram3_run0Rows.map Grid.ofRows
private theorem box17094_5_gram3_run0_eq : (box17094_5_gram2_left.bind (run row17094Orientation.signs 22 0xb976b9859785b6a47562654287a1b84184ba98b7a6b765b7b8a781a7b89797b64276b7a4b6a471a4a674b174)) = box17094_5_gram3_run0 := by decide +kernel

private theorem box17094_5_gram3_run : box17094_5_gram2_left.bind (run row17094Orientation.signs 22 0xb976b9859785b6a47562654287a1b84184ba98b7a6b765b7b8a781a7b89797b64276b7a4b6a471a4a674b174) = box17094_5_gram3_run0 :=
  box17094_5_gram3_run0_eq

def box17094_5_gram3 : Tree 12 := .close 22 0xb976b9859785b6a47562654287a1b84184ba98b7a6b765b7b8a781a7b89797b64276b7a4b6a471a4a674b174
private theorem box17094_5_gram3_checked : box17094_5_gram3.checkToFrom row17094Orientation.signs (fun _ => false) box17094_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box17094_5_gram3_run (by decide +kernel)

private def box17094_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_5_gram2_right.bind (run row17094Orientation.signs 6 0x42b5b2a442b5b2a4a2744276))).map Grid.toRows)
private def box17094_5_gram4_run0 : Option (Grid 12) := box17094_5_gram4_run0Rows.map Grid.ofRows
private theorem box17094_5_gram4_run0_eq : (box17094_5_gram2_right.bind (run row17094Orientation.signs 6 0x42b5b2a442b5b2a4a2744276)) = box17094_5_gram4_run0 := by decide +kernel

private theorem box17094_5_gram4_run : box17094_5_gram2_right.bind (run row17094Orientation.signs 6 0x42b5b2a442b5b2a4a2744276) = box17094_5_gram4_run0 :=
  box17094_5_gram4_run0_eq

def box17094_5_gram4 : Tree 12 := .close 6 0x42b5b2a442b5b2a4a2744276
private theorem box17094_5_gram4_checked : box17094_5_gram4.checkToFrom row17094Orientation.signs (fun _ => false) box17094_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box17094_5_gram4_run (by decide +kernel)

def box17094_5_gram2 : Tree 12 := .split 15 0x71a8879598b787a1b841716487a2b142b276a2764276b7a471a461a4a674 4 7 (-188112483101396) box17094_5_gram3 box17094_5_gram4
private theorem box17094_5_gram2_checked : box17094_5_gram2.checkToFrom row17094Orientation.signs (fun _ => false) box17094_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box17094_5_gram2_run box17094_5_gram2_left_eq box17094_5_gram2_right_eq box17094_5_gram3_checked box17094_5_gram4_checked

private def box17094_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_5_gram1_right.bind (run row17094Orientation.signs 32 0x104343a2a3824062a342403143212130321021a882a7a27642b58795a6727562a64265422130321098ba65b7a9b697b6b276a27642b5b975b6a4a964a983a3824382a6727562a642a3212130321098b765b794b797b6b276a276b6a4b8a2a672a642b276a276b6a4218487a2a672a6426542a2764276b7a4a674))).map Grid.toRows)
private def box17094_5_gram5_run0 : Option (Grid 12) := box17094_5_gram5_run0Rows.map Grid.ofRows
private theorem box17094_5_gram5_run0_eq : (box17094_5_gram1_right.bind (run row17094Orientation.signs 32 0x104343a2a3824062a342403143212130321021a882a7a27642b58795a6727562a64265422130321098ba65b7a9b697b6b276a27642b5b975b6a4a964a983a3824382a6727562a642a3212130321098b765b794b797b6b276a276b6a4b8a2a672a642b276a276b6a4218487a2a672a6426542a2764276b7a4a674)) = box17094_5_gram5_run0 := by decide +kernel

private def box17094_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_5_gram5_run0.bind (run row17094Orientation.signs 29 0x104343a2a3824062a342403143212130321021a882a7a27642b58795a6727562a64265422130321098ba65b7a9b697b6b276a27642b5b975b6a4))).map Grid.toRows)
private def box17094_5_gram5_run32 : Option (Grid 12) := box17094_5_gram5_run32Rows.map Grid.ofRows
private theorem box17094_5_gram5_run32_eq : (box17094_5_gram5_run0.bind (run row17094Orientation.signs 29 0x104343a2a3824062a342403143212130321021a882a7a27642b58795a6727562a64265422130321098ba65b7a9b697b6b276a27642b5b975b6a4)) = box17094_5_gram5_run32 := by decide +kernel

private theorem box17094_5_gram5_run : box17094_5_gram1_right.bind (run row17094Orientation.signs 61 0x104343a2a3824062a342403143212130321021a882a7a27642b58795a6727562a64265422130321098ba65b7a9b697b6b276a27642b5b975b6a4a964a983a3824382a6727562a642a3212130321098b765b794b797b6b276a276b6a4b8a2a672a642b276a276b6a4218487a2a672a6426542a2764276b7a4a674) = box17094_5_gram5_run32 :=
  run_from_eq row17094Orientation.signs 32 29 0x104343a2a3824062a342403143212130321021a882a7a27642b58795a6727562a64265422130321098ba65b7a9b697b6b276a27642b5b975b6a4a964a983a3824382a6727562a642a3212130321098b765b794b797b6b276a276b6a4b8a2a672a642b276a276b6a4218487a2a672a6426542a2764276b7a4a674 box17094_5_gram5_run0_eq (box17094_5_gram5_run32_eq)

def box17094_5_gram5 : Tree 12 := .close 61 0x104343a2a3824062a342403143212130321021a882a7a27642b58795a6727562a64265422130321098ba65b7a9b697b6b276a27642b5b975b6a4a964a983a3824382a6727562a642a3212130321098b765b794b797b6b276a276b6a4b8a2a672a642b276a276b6a4218487a2a672a6426542a2764276b7a4a674
private theorem box17094_5_gram5_checked : box17094_5_gram5.checkToFrom row17094Orientation.signs (fun _ => false) box17094_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box17094_5_gram5_run (by decide +kernel)

def box17094_5_gram1 : Tree 12 := .split 0 0x0 4 7 (-168742723994950) box17094_5_gram2 box17094_5_gram5
private theorem box17094_5_gram1_checked : box17094_5_gram1.checkToFrom row17094Orientation.signs (fun _ => false) box17094_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17094_5_gram1_run box17094_5_gram1_left_eq box17094_5_gram1_right_eq box17094_5_gram2_checked box17094_5_gram5_checked

private def box17094_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_5_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674))).map Grid.toRows)
private def box17094_5_gram6_run0 : Option (Grid 12) := box17094_5_gram6_run0Rows.map Grid.ofRows
private theorem box17094_5_gram6_run0_eq : (box17094_5_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674)) = box17094_5_gram6_run0 := by decide +kernel

private theorem box17094_5_gram6_run : box17094_5_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674) = box17094_5_gram6_run0 :=
  box17094_5_gram6_run0_eq

def box17094_5_gram6 : Tree 12 := .close 2 0x62a7a674
private theorem box17094_5_gram6_checked : box17094_5_gram6.checkToFrom row17094Orientation.signs (fun _ => false) box17094_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box17094_5_gram6_run (by decide +kernel)

def box17094_5_gram0 : Tree 12 := .split 1 0xa6b7 4 7 (-130003205782059) box17094_5_gram1 box17094_5_gram6
private theorem box17094_5_gram0_checked : box17094_5_gram0.checkToFrom row17094Orientation.signs (fun _ => false) box17094_5_start = true :=
  Tree.checkToFrom_split_eq box17094_5_gram0_run box17094_5_gram0_left_eq box17094_5_gram0_right_eq box17094_5_gram1_checked box17094_5_gram6_checked

def box17094_5 : CoherenceTree 12 := .box box17094_5_gram0

theorem box17094_5_checked : box17094_5.withAngles row17094Pattern row17094Orientation.signs row17094Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17094Pattern) (s := row17094Orientation.signs) (cuts := row17094Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17094_5_gram0)
    box17094_5_start_eq box17094_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
