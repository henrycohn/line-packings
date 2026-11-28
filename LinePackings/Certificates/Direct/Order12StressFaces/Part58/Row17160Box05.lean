module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17160 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17160_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17160Pattern row17160Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box17160_5_start : Option (Grid 12) := box17160_5_startRows.map Grid.ofRows
private theorem box17160_5_start_eq : (some (angleStart row17160Pattern row17160Cuts (207112806300908, 207482242207841))) = box17160_5_start := by decide +kernel

private def box17160_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_5_start.bind (run row17160Orientation.signs 22 0xa276a672a681a27661a4a672a276a672a681a27661a4a672a276a672a276a672a276a672a276a68174b66184))).map Grid.toRows)
private def box17160_5_gram0_run0 : Option (Grid 12) := box17160_5_gram0_run0Rows.map Grid.ofRows
private theorem box17160_5_gram0_run0_eq : (box17160_5_start.bind (run row17160Orientation.signs 22 0xa276a672a681a27661a4a672a276a672a681a27661a4a672a276a672a276a672a276a672a276a68174b66184)) = box17160_5_gram0_run0 := by decide +kernel

private theorem box17160_5_gram0_run : box17160_5_start.bind (run row17160Orientation.signs 22 0xa276a672a681a27661a4a672a276a672a681a27661a4a672a276a672a276a672a276a672a276a68174b66184) = box17160_5_gram0_run0 :=
  box17160_5_gram0_run0_eq

private def box17160_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_5_gram0_run0 0 0 4 7 (-130003205782059) false).map Grid.toRows)
private def box17160_5_gram0_left : Option (Grid 12) := box17160_5_gram0_leftRows.map Grid.ofRows
private theorem box17160_5_gram0_left_eq : splitChild? row17160Orientation.signs box17160_5_gram0_run0 0 0 4 7 (-130003205782059) false = box17160_5_gram0_left := by decide +kernel

private def box17160_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_5_gram0_run0 0 0 4 7 (-130003205782059) true).map Grid.toRows)
private def box17160_5_gram0_right : Option (Grid 12) := box17160_5_gram0_rightRows.map Grid.ofRows
private theorem box17160_5_gram0_right_eq : splitChild? row17160Orientation.signs box17160_5_gram0_run0 0 0 4 7 (-130003205782059) true = box17160_5_gram0_right := by decide +kernel

private def box17160_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_5_gram0_left.bind (run row17160Orientation.signs 4 0xa276a672a68161a4))).map Grid.toRows)
private def box17160_5_gram1_run0 : Option (Grid 12) := box17160_5_gram1_run0Rows.map Grid.ofRows
private theorem box17160_5_gram1_run0_eq : (box17160_5_gram0_left.bind (run row17160Orientation.signs 4 0xa276a672a68161a4)) = box17160_5_gram1_run0 := by decide +kernel

private theorem box17160_5_gram1_run : box17160_5_gram0_left.bind (run row17160Orientation.signs 4 0xa276a672a68161a4) = box17160_5_gram1_run0 :=
  box17160_5_gram1_run0_eq

private def box17160_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_5_gram1_run0 0 0 4 7 (-168742723994950) false).map Grid.toRows)
private def box17160_5_gram1_left : Option (Grid 12) := box17160_5_gram1_leftRows.map Grid.ofRows
private theorem box17160_5_gram1_left_eq : splitChild? row17160Orientation.signs box17160_5_gram1_run0 0 0 4 7 (-168742723994950) false = box17160_5_gram1_left := by decide +kernel

private def box17160_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_5_gram1_run0 0 0 4 7 (-168742723994950) true).map Grid.toRows)
private def box17160_5_gram1_right : Option (Grid 12) := box17160_5_gram1_rightRows.map Grid.ofRows
private theorem box17160_5_gram1_right_eq : splitChild? row17160Orientation.signs box17160_5_gram1_run0 0 0 4 7 (-168742723994950) true = box17160_5_gram1_right := by decide +kernel

private def box17160_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_5_gram1_left.bind (run row17160Orientation.signs 3 0xa68161a4a674))).map Grid.toRows)
private def box17160_5_gram2_run0 : Option (Grid 12) := box17160_5_gram2_run0Rows.map Grid.ofRows
private theorem box17160_5_gram2_run0_eq : (box17160_5_gram1_left.bind (run row17160Orientation.signs 3 0xa68161a4a674)) = box17160_5_gram2_run0 := by decide +kernel

private theorem box17160_5_gram2_run : box17160_5_gram1_left.bind (run row17160Orientation.signs 3 0xa68161a4a674) = box17160_5_gram2_run0 :=
  box17160_5_gram2_run0_eq

private def box17160_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_5_gram2_run0 0 0 4 7 (-188112483101396) false).map Grid.toRows)
private def box17160_5_gram2_left : Option (Grid 12) := box17160_5_gram2_leftRows.map Grid.ofRows
private theorem box17160_5_gram2_left_eq : splitChild? row17160Orientation.signs box17160_5_gram2_run0 0 0 4 7 (-188112483101396) false = box17160_5_gram2_left := by decide +kernel

private def box17160_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_5_gram2_run0 0 0 4 7 (-188112483101396) true).map Grid.toRows)
private def box17160_5_gram2_right : Option (Grid 12) := box17160_5_gram2_rightRows.map Grid.ofRows
private theorem box17160_5_gram2_right_eq : splitChild? row17160Orientation.signs box17160_5_gram2_run0 0 0 4 7 (-188112483101396) true = box17160_5_gram2_right := by decide +kernel

private def box17160_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_5_gram2_left.bind (run row17160Orientation.signs 5 0x61a881a6a18661a4a674))).map Grid.toRows)
private def box17160_5_gram3_run0 : Option (Grid 12) := box17160_5_gram3_run0Rows.map Grid.ofRows
private theorem box17160_5_gram3_run0_eq : (box17160_5_gram2_left.bind (run row17160Orientation.signs 5 0x61a881a6a18661a4a674)) = box17160_5_gram3_run0 := by decide +kernel

private theorem box17160_5_gram3_run : box17160_5_gram2_left.bind (run row17160Orientation.signs 5 0x61a881a6a18661a4a674) = box17160_5_gram3_run0 :=
  box17160_5_gram3_run0_eq

def box17160_5_gram3 : Tree 12 := .close 5 0x61a881a6a18661a4a674
private theorem box17160_5_gram3_checked : box17160_5_gram3.checkToFrom row17160Orientation.signs (fun _ => false) box17160_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box17160_5_gram3_run (by decide +kernel)

private def box17160_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_5_gram2_right.bind (run row17160Orientation.signs 6 0x42b5b2a442b5b2a4a2744276))).map Grid.toRows)
private def box17160_5_gram4_run0 : Option (Grid 12) := box17160_5_gram4_run0Rows.map Grid.ofRows
private theorem box17160_5_gram4_run0_eq : (box17160_5_gram2_right.bind (run row17160Orientation.signs 6 0x42b5b2a442b5b2a4a2744276)) = box17160_5_gram4_run0 := by decide +kernel

private theorem box17160_5_gram4_run : box17160_5_gram2_right.bind (run row17160Orientation.signs 6 0x42b5b2a442b5b2a4a2744276) = box17160_5_gram4_run0 :=
  box17160_5_gram4_run0_eq

def box17160_5_gram4 : Tree 12 := .close 6 0x42b5b2a442b5b2a4a2744276
private theorem box17160_5_gram4_checked : box17160_5_gram4.checkToFrom row17160Orientation.signs (fun _ => false) box17160_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box17160_5_gram4_run (by decide +kernel)

def box17160_5_gram2 : Tree 12 := .split 3 0xa68161a4a674 4 7 (-188112483101396) box17160_5_gram3 box17160_5_gram4
private theorem box17160_5_gram2_checked : box17160_5_gram2.checkToFrom row17160Orientation.signs (fun _ => false) box17160_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box17160_5_gram2_run box17160_5_gram2_left_eq box17160_5_gram2_right_eq box17160_5_gram3_checked box17160_5_gram4_checked

private def box17160_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_5_gram1_right.bind (run row17160Orientation.signs 27 0x42b5b2a4a264a672a27642b5a672a642b276a27642b5b6a4a672a642b276a276b6a4a672a642a276a672a642a2764276b7a4a674a672))).map Grid.toRows)
private def box17160_5_gram5_run0 : Option (Grid 12) := box17160_5_gram5_run0Rows.map Grid.ofRows
private theorem box17160_5_gram5_run0_eq : (box17160_5_gram1_right.bind (run row17160Orientation.signs 27 0x42b5b2a4a264a672a27642b5a672a642b276a27642b5b6a4a672a642b276a276b6a4a672a642a276a672a642a2764276b7a4a674a672)) = box17160_5_gram5_run0 := by decide +kernel

private theorem box17160_5_gram5_run : box17160_5_gram1_right.bind (run row17160Orientation.signs 27 0x42b5b2a4a264a672a27642b5a672a642b276a27642b5b6a4a672a642b276a276b6a4a672a642a276a672a642a2764276b7a4a674a672) = box17160_5_gram5_run0 :=
  box17160_5_gram5_run0_eq

def box17160_5_gram5 : Tree 12 := .close 27 0x42b5b2a4a264a672a27642b5a672a642b276a27642b5b6a4a672a642b276a276b6a4a672a642a276a672a642a2764276b7a4a674a672
private theorem box17160_5_gram5_checked : box17160_5_gram5.checkToFrom row17160Orientation.signs (fun _ => false) box17160_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box17160_5_gram5_run (by decide +kernel)

def box17160_5_gram1 : Tree 12 := .split 4 0xa276a672a68161a4 4 7 (-168742723994950) box17160_5_gram2 box17160_5_gram5
private theorem box17160_5_gram1_checked : box17160_5_gram1.checkToFrom row17160Orientation.signs (fun _ => false) box17160_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17160_5_gram1_run box17160_5_gram1_left_eq box17160_5_gram1_right_eq box17160_5_gram2_checked box17160_5_gram5_checked

private def box17160_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_5_gram0_right.bind (run row17160Orientation.signs 4 0x42a7a276a674a672))).map Grid.toRows)
private def box17160_5_gram6_run0 : Option (Grid 12) := box17160_5_gram6_run0Rows.map Grid.ofRows
private theorem box17160_5_gram6_run0_eq : (box17160_5_gram0_right.bind (run row17160Orientation.signs 4 0x42a7a276a674a672)) = box17160_5_gram6_run0 := by decide +kernel

private theorem box17160_5_gram6_run : box17160_5_gram0_right.bind (run row17160Orientation.signs 4 0x42a7a276a674a672) = box17160_5_gram6_run0 :=
  box17160_5_gram6_run0_eq

def box17160_5_gram6 : Tree 12 := .close 4 0x42a7a276a674a672
private theorem box17160_5_gram6_checked : box17160_5_gram6.checkToFrom row17160Orientation.signs (fun _ => false) box17160_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box17160_5_gram6_run (by decide +kernel)

def box17160_5_gram0 : Tree 12 := .split 22 0xa276a672a681a27661a4a672a276a672a681a27661a4a672a276a672a276a672a276a672a276a68174b66184 4 7 (-130003205782059) box17160_5_gram1 box17160_5_gram6
private theorem box17160_5_gram0_checked : box17160_5_gram0.checkToFrom row17160Orientation.signs (fun _ => false) box17160_5_start = true :=
  Tree.checkToFrom_split_eq box17160_5_gram0_run box17160_5_gram0_left_eq box17160_5_gram0_right_eq box17160_5_gram1_checked box17160_5_gram6_checked

def box17160_5 : CoherenceTree 12 := .box box17160_5_gram0

theorem box17160_5_checked : box17160_5.withAngles row17160Pattern row17160Orientation.signs row17160Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17160Pattern) (s := row17160Orientation.signs) (cuts := row17160Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17160_5_gram0)
    box17160_5_start_eq box17160_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
