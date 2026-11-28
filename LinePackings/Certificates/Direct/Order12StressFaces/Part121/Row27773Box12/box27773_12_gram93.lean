module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

/-! # Gram checks for row 27773 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram59_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_12_gram93_run0 : Option (Grid 12) := box27773_12_gram93_run0Rows.map Grid.ofRows
private theorem box27773_12_gram93_run0_eq : (box27773_12_gram59_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_12_gram93_run0 := by decide +kernel

private theorem box27773_12_gram93_run : box27773_12_gram59_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_12_gram93_run0 :=
  box27773_12_gram93_run0_eq

private def box27773_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram93_run0 0 0 1 2 (58688933045736) false).map Grid.toRows)
private def box27773_12_gram93_left : Option (Grid 12) := box27773_12_gram93_leftRows.map Grid.ofRows
private theorem box27773_12_gram93_left_eq : splitChild? row27773Orientation.signs box27773_12_gram93_run0 0 0 1 2 (58688933045736) false = box27773_12_gram93_left := by decide +kernel

private def box27773_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram93_run0 0 0 1 2 (58688933045736) true).map Grid.toRows)
private def box27773_12_gram93_right : Option (Grid 12) := box27773_12_gram93_rightRows.map Grid.ofRows
private theorem box27773_12_gram93_right_eq : splitChild? row27773Orientation.signs box27773_12_gram93_run0 0 0 1 2 (58688933045736) true = box27773_12_gram93_right := by decide +kernel

private theorem box27773_12_gram94_run : box27773_12_gram93_left.bind (run row27773Orientation.signs 0 0x0) = box27773_12_gram93_left :=
  run_from_zero row27773Orientation.signs 0 box27773_12_gram93_left

private def box27773_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram93_left 0 0 0 5 (186348308375781) false).map Grid.toRows)
private def box27773_12_gram94_left : Option (Grid 12) := box27773_12_gram94_leftRows.map Grid.ofRows
private theorem box27773_12_gram94_left_eq : splitChild? row27773Orientation.signs box27773_12_gram93_left 0 0 0 5 (186348308375781) false = box27773_12_gram94_left := by decide +kernel

private def box27773_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram93_left 0 0 0 5 (186348308375781) true).map Grid.toRows)
private def box27773_12_gram94_right : Option (Grid 12) := box27773_12_gram94_rightRows.map Grid.ofRows
private theorem box27773_12_gram94_right_eq : splitChild? row27773Orientation.signs box27773_12_gram93_left 0 0 0 5 (186348308375781) true = box27773_12_gram94_right := by decide +kernel

private def box27773_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram94_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_12_gram95_run0 : Option (Grid 12) := box27773_12_gram95_run0Rows.map Grid.ofRows
private theorem box27773_12_gram95_run0_eq : (box27773_12_gram94_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_12_gram95_run0 := by decide +kernel

private theorem box27773_12_gram95_run : box27773_12_gram94_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_12_gram95_run0 :=
  box27773_12_gram95_run0_eq

def box27773_12_gram95 : Tree 12 := .close 3 0x304143505310
private theorem box27773_12_gram95_checked : box27773_12_gram95.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram94_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram95_run (by decide +kernel)

private def box27773_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram94_right.bind (run row27773Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27773_12_gram96_run0 : Option (Grid 12) := box27773_12_gram96_run0Rows.map Grid.ofRows
private theorem box27773_12_gram96_run0_eq : (box27773_12_gram94_right.bind (run row27773Orientation.signs 3 0x543143505310)) = box27773_12_gram96_run0 := by decide +kernel

private theorem box27773_12_gram96_run : box27773_12_gram94_right.bind (run row27773Orientation.signs 3 0x543143505310) = box27773_12_gram96_run0 :=
  box27773_12_gram96_run0_eq

def box27773_12_gram96 : Tree 12 := .close 3 0x543143505310
private theorem box27773_12_gram96_checked : box27773_12_gram96.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram94_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram96_run (by decide +kernel)

def box27773_12_gram94 : Tree 12 := .split 0 0x0 0 5 (186348308375781) box27773_12_gram95 box27773_12_gram96
private theorem box27773_12_gram94_checked : box27773_12_gram94.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram93_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram94_run box27773_12_gram94_left_eq box27773_12_gram94_right_eq box27773_12_gram95_checked box27773_12_gram96_checked

private def box27773_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram93_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_12_gram97_run0 : Option (Grid 12) := box27773_12_gram97_run0Rows.map Grid.ofRows
private theorem box27773_12_gram97_run0_eq : (box27773_12_gram93_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_12_gram97_run0 := by decide +kernel

private theorem box27773_12_gram97_run : box27773_12_gram93_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_12_gram97_run0 :=
  box27773_12_gram97_run0_eq

def box27773_12_gram97 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_12_gram97_checked : box27773_12_gram97.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram93_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram97_run (by decide +kernel)

def box27773_12_gram93 : Tree 12 := .split 2 0x43904051 1 2 (58688933045736) box27773_12_gram94 box27773_12_gram97
theorem box27773_12_gram93_checked : box27773_12_gram93.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram93_run box27773_12_gram93_left_eq box27773_12_gram93_right_eq box27773_12_gram94_checked box27773_12_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
