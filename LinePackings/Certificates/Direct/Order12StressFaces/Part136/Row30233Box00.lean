module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30233_0_start : Option (Grid 12) := box30233_0_startRows.map Grid.ofRows
private theorem box30233_0_start_eq : (some (angleStart row30233Pattern row30233Cuts (203787883138514, 204157319045446))) = box30233_0_start := by decide +kernel

private def box30233_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_0_start.bind (run row30233Orientation.signs 10 0x32a7a36232a7a3623140b398a386607240313270))).map Grid.toRows)
private def box30233_0_gram0_run0 : Option (Grid 12) := box30233_0_gram0_run0Rows.map Grid.ofRows
private theorem box30233_0_gram0_run0_eq : (box30233_0_start.bind (run row30233Orientation.signs 10 0x32a7a36232a7a3623140b398a386607240313270)) = box30233_0_gram0_run0 := by decide +kernel

private theorem box30233_0_gram0_run : box30233_0_start.bind (run row30233Orientation.signs 10 0x32a7a36232a7a3623140b398a386607240313270) = box30233_0_gram0_run0 :=
  box30233_0_gram0_run0_eq

private def box30233_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_0_gram0_run0 0 0 0 6 (124298901499677) false).map Grid.toRows)
private def box30233_0_gram0_left : Option (Grid 12) := box30233_0_gram0_leftRows.map Grid.ofRows
private theorem box30233_0_gram0_left_eq : splitChild? row30233Orientation.signs box30233_0_gram0_run0 0 0 0 6 (124298901499677) false = box30233_0_gram0_left := by decide +kernel

private def box30233_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_0_gram0_run0 0 0 0 6 (124298901499677) true).map Grid.toRows)
private def box30233_0_gram0_right : Option (Grid 12) := box30233_0_gram0_rightRows.map Grid.ofRows
private theorem box30233_0_gram0_right_eq : splitChild? row30233Orientation.signs box30233_0_gram0_run0 0 0 0 6 (124298901499677) true = box30233_0_gram0_right := by decide +kernel

private def box30233_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_0_gram0_left.bind (run row30233Orientation.signs 29 0xb18381b031808130b31031b8b3a8a38780a6a086b083867387a260a2a072ba8172a087608230813080a6a08660a2a072a062a086a083a0638063))).map Grid.toRows)
private def box30233_0_gram1_run0 : Option (Grid 12) := box30233_0_gram1_run0Rows.map Grid.ofRows
private theorem box30233_0_gram1_run0_eq : (box30233_0_gram0_left.bind (run row30233Orientation.signs 29 0xb18381b031808130b31031b8b3a8a38780a6a086b083867387a260a2a072ba8172a087608230813080a6a08660a2a072a062a086a083a0638063)) = box30233_0_gram1_run0 := by decide +kernel

private theorem box30233_0_gram1_run : box30233_0_gram0_left.bind (run row30233Orientation.signs 29 0xb18381b031808130b31031b8b3a8a38780a6a086b083867387a260a2a072ba8172a087608230813080a6a08660a2a072a062a086a083a0638063) = box30233_0_gram1_run0 :=
  box30233_0_gram1_run0_eq

def box30233_0_gram1 : Tree 12 := .close 29 0xb18381b031808130b31031b8b3a8a38780a6a086b083867387a260a2a072ba8172a087608230813080a6a08660a2a072a062a086a083a0638063
private theorem box30233_0_gram1_checked : box30233_0_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box30233_0_gram1_run (by decide +kernel)

private def box30233_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_0_gram0_right.bind (run row30233Orientation.signs 1 0x5062))).map Grid.toRows)
private def box30233_0_gram2_run0 : Option (Grid 12) := box30233_0_gram2_run0Rows.map Grid.ofRows
private theorem box30233_0_gram2_run0_eq : (box30233_0_gram0_right.bind (run row30233Orientation.signs 1 0x5062)) = box30233_0_gram2_run0 := by decide +kernel

private theorem box30233_0_gram2_run : box30233_0_gram0_right.bind (run row30233Orientation.signs 1 0x5062) = box30233_0_gram2_run0 :=
  box30233_0_gram2_run0_eq

private def box30233_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_0_gram2_run0 0 0 1 3 (76557402536023) false).map Grid.toRows)
private def box30233_0_gram2_left : Option (Grid 12) := box30233_0_gram2_leftRows.map Grid.ofRows
private theorem box30233_0_gram2_left_eq : splitChild? row30233Orientation.signs box30233_0_gram2_run0 0 0 1 3 (76557402536023) false = box30233_0_gram2_left := by decide +kernel

private def box30233_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_0_gram2_run0 0 0 1 3 (76557402536023) true).map Grid.toRows)
private def box30233_0_gram2_right : Option (Grid 12) := box30233_0_gram2_rightRows.map Grid.ofRows
private theorem box30233_0_gram2_right_eq : splitChild? row30233Orientation.signs box30233_0_gram2_run0 0 0 1 3 (76557402536023) true = box30233_0_gram2_right := by decide +kernel

private theorem box30233_0_gram3_run : box30233_0_gram2_left.bind (run row30233Orientation.signs 0 0x0) = box30233_0_gram2_left :=
  run_from_zero row30233Orientation.signs 0 box30233_0_gram2_left

private def box30233_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_0_gram2_left 0 0 0 6 (164228110272561) false).map Grid.toRows)
private def box30233_0_gram3_left : Option (Grid 12) := box30233_0_gram3_leftRows.map Grid.ofRows
private theorem box30233_0_gram3_left_eq : splitChild? row30233Orientation.signs box30233_0_gram2_left 0 0 0 6 (164228110272561) false = box30233_0_gram3_left := by decide +kernel

private def box30233_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_0_gram2_left 0 0 0 6 (164228110272561) true).map Grid.toRows)
private def box30233_0_gram3_right : Option (Grid 12) := box30233_0_gram3_rightRows.map Grid.ofRows
private theorem box30233_0_gram3_right_eq : splitChild? row30233Orientation.signs box30233_0_gram2_left 0 0 0 6 (164228110272561) true = box30233_0_gram3_right := by decide +kernel

private def box30233_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_0_gram3_left.bind (run row30233Orientation.signs 8 0xa0838073a06287a3a0637063a3723260))).map Grid.toRows)
private def box30233_0_gram4_run0 : Option (Grid 12) := box30233_0_gram4_run0Rows.map Grid.ofRows
private theorem box30233_0_gram4_run0_eq : (box30233_0_gram3_left.bind (run row30233Orientation.signs 8 0xa0838073a06287a3a0637063a3723260)) = box30233_0_gram4_run0 := by decide +kernel

private theorem box30233_0_gram4_run : box30233_0_gram3_left.bind (run row30233Orientation.signs 8 0xa0838073a06287a3a0637063a3723260) = box30233_0_gram4_run0 :=
  box30233_0_gram4_run0_eq

def box30233_0_gram4 : Tree 12 := .close 8 0xa0838073a06287a3a0637063a3723260
private theorem box30233_0_gram4_checked : box30233_0_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box30233_0_gram4_run (by decide +kernel)

private def box30233_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_0_gram3_right.bind (run row30233Orientation.signs 2 0x60323260))).map Grid.toRows)
private def box30233_0_gram5_run0 : Option (Grid 12) := box30233_0_gram5_run0Rows.map Grid.ofRows
private theorem box30233_0_gram5_run0_eq : (box30233_0_gram3_right.bind (run row30233Orientation.signs 2 0x60323260)) = box30233_0_gram5_run0 := by decide +kernel

private theorem box30233_0_gram5_run : box30233_0_gram3_right.bind (run row30233Orientation.signs 2 0x60323260) = box30233_0_gram5_run0 :=
  box30233_0_gram5_run0_eq

def box30233_0_gram5 : Tree 12 := .close 2 0x60323260
private theorem box30233_0_gram5_checked : box30233_0_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box30233_0_gram5_run (by decide +kernel)

def box30233_0_gram3 : Tree 12 := .split 0 0x0 0 6 (164228110272561) box30233_0_gram4 box30233_0_gram5
private theorem box30233_0_gram3_checked : box30233_0_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box30233_0_gram3_run box30233_0_gram3_left_eq box30233_0_gram3_right_eq box30233_0_gram4_checked box30233_0_gram5_checked

private def box30233_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_0_gram2_right.bind (run row30233Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box30233_0_gram6_run0 : Option (Grid 12) := box30233_0_gram6_run0Rows.map Grid.ofRows
private theorem box30233_0_gram6_run0_eq : (box30233_0_gram2_right.bind (run row30233Orientation.signs 2 0x50212130)) = box30233_0_gram6_run0 := by decide +kernel

private theorem box30233_0_gram6_run : box30233_0_gram2_right.bind (run row30233Orientation.signs 2 0x50212130) = box30233_0_gram6_run0 :=
  box30233_0_gram6_run0_eq

def box30233_0_gram6 : Tree 12 := .close 2 0x50212130
private theorem box30233_0_gram6_checked : box30233_0_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box30233_0_gram6_run (by decide +kernel)

def box30233_0_gram2 : Tree 12 := .split 1 0x5062 1 3 (76557402536023) box30233_0_gram3 box30233_0_gram6
private theorem box30233_0_gram2_checked : box30233_0_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_0_gram2_run box30233_0_gram2_left_eq box30233_0_gram2_right_eq box30233_0_gram3_checked box30233_0_gram6_checked

def box30233_0_gram0 : Tree 12 := .split 10 0x32a7a36232a7a3623140b398a386607240313270 0 6 (124298901499677) box30233_0_gram1 box30233_0_gram2
private theorem box30233_0_gram0_checked : box30233_0_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_0_start = true :=
  Tree.checkToFrom_split_eq box30233_0_gram0_run box30233_0_gram0_left_eq box30233_0_gram0_right_eq box30233_0_gram1_checked box30233_0_gram2_checked

def box30233_0 : CoherenceTree 12 := .box box30233_0_gram0

theorem box30233_0_checked : box30233_0.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30233_0_gram0)
    box30233_0_start_eq box30233_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
