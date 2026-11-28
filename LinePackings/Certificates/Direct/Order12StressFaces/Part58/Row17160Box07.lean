module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17160 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17160_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17160Pattern row17160Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box17160_7_start : Option (Grid 12) := box17160_7_startRows.map Grid.ofRows
private theorem box17160_7_start_eq : (some (angleStart row17160Pattern row17160Cuts (207851678114774, 208221114021707))) = box17160_7_start := by decide +kernel

private def box17160_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_7_start.bind (run row17160Orientation.signs 1 0x6184))).map Grid.toRows)
private def box17160_7_gram0_run0 : Option (Grid 12) := box17160_7_gram0_run0Rows.map Grid.ofRows
private theorem box17160_7_gram0_run0_eq : (box17160_7_start.bind (run row17160Orientation.signs 1 0x6184)) = box17160_7_gram0_run0 := by decide +kernel

private theorem box17160_7_gram0_run : box17160_7_start.bind (run row17160Orientation.signs 1 0x6184) = box17160_7_gram0_run0 :=
  box17160_7_gram0_run0_eq

private def box17160_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_7_gram0_run0 0 0 4 7 (-131280148111517) false).map Grid.toRows)
private def box17160_7_gram0_left : Option (Grid 12) := box17160_7_gram0_leftRows.map Grid.ofRows
private theorem box17160_7_gram0_left_eq : splitChild? row17160Orientation.signs box17160_7_gram0_run0 0 0 4 7 (-131280148111517) false = box17160_7_gram0_left := by decide +kernel

private def box17160_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_7_gram0_run0 0 0 4 7 (-131280148111517) true).map Grid.toRows)
private def box17160_7_gram0_right : Option (Grid 12) := box17160_7_gram0_rightRows.map Grid.ofRows
private theorem box17160_7_gram0_right_eq : splitChild? row17160Orientation.signs box17160_7_gram0_run0 0 0 4 7 (-131280148111517) true = box17160_7_gram0_right := by decide +kernel

private theorem box17160_7_gram1_run : box17160_7_gram0_left.bind (run row17160Orientation.signs 0 0x0) = box17160_7_gram0_left :=
  run_from_zero row17160Orientation.signs 0 box17160_7_gram0_left

private def box17160_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_7_gram0_left 0 0 4 7 (-169750631066612) false).map Grid.toRows)
private def box17160_7_gram1_left : Option (Grid 12) := box17160_7_gram1_leftRows.map Grid.ofRows
private theorem box17160_7_gram1_left_eq : splitChild? row17160Orientation.signs box17160_7_gram0_left 0 0 4 7 (-169750631066612) false = box17160_7_gram1_left := by decide +kernel

private def box17160_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_7_gram0_left 0 0 4 7 (-169750631066612) true).map Grid.toRows)
private def box17160_7_gram1_right : Option (Grid 12) := box17160_7_gram1_rightRows.map Grid.ofRows
private theorem box17160_7_gram1_right_eq : splitChild? row17160Orientation.signs box17160_7_gram0_left 0 0 4 7 (-169750631066612) true = box17160_7_gram1_right := by decide +kernel

private def box17160_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_7_gram1_left.bind (run row17160Orientation.signs 2 0xa276a681))).map Grid.toRows)
private def box17160_7_gram2_run0 : Option (Grid 12) := box17160_7_gram2_run0Rows.map Grid.ofRows
private theorem box17160_7_gram2_run0_eq : (box17160_7_gram1_left.bind (run row17160Orientation.signs 2 0xa276a681)) = box17160_7_gram2_run0 := by decide +kernel

private theorem box17160_7_gram2_run : box17160_7_gram1_left.bind (run row17160Orientation.signs 2 0xa276a681) = box17160_7_gram2_run0 :=
  box17160_7_gram2_run0_eq

private def box17160_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_7_gram2_run0 0 0 4 7 (-188985872544160) false).map Grid.toRows)
private def box17160_7_gram2_left : Option (Grid 12) := box17160_7_gram2_leftRows.map Grid.ofRows
private theorem box17160_7_gram2_left_eq : splitChild? row17160Orientation.signs box17160_7_gram2_run0 0 0 4 7 (-188985872544160) false = box17160_7_gram2_left := by decide +kernel

private def box17160_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_7_gram2_run0 0 0 4 7 (-188985872544160) true).map Grid.toRows)
private def box17160_7_gram2_right : Option (Grid 12) := box17160_7_gram2_rightRows.map Grid.ofRows
private theorem box17160_7_gram2_right_eq : splitChild? row17160Orientation.signs box17160_7_gram2_run0 0 0 4 7 (-188985872544160) true = box17160_7_gram2_right := by decide +kernel

private def box17160_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_7_gram2_left.bind (run row17160Orientation.signs 6 0x748687a1716461a4a6748764))).map Grid.toRows)
private def box17160_7_gram3_run0 : Option (Grid 12) := box17160_7_gram3_run0Rows.map Grid.ofRows
private theorem box17160_7_gram3_run0_eq : (box17160_7_gram2_left.bind (run row17160Orientation.signs 6 0x748687a1716461a4a6748764)) = box17160_7_gram3_run0 := by decide +kernel

private theorem box17160_7_gram3_run : box17160_7_gram2_left.bind (run row17160Orientation.signs 6 0x748687a1716461a4a6748764) = box17160_7_gram3_run0 :=
  box17160_7_gram3_run0_eq

def box17160_7_gram3 : Tree 12 := .close 6 0x748687a1716461a4a6748764
private theorem box17160_7_gram3_checked : box17160_7_gram3.checkToFrom row17160Orientation.signs (fun _ => false) box17160_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box17160_7_gram3_run (by decide +kernel)

private def box17160_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_7_gram2_right.bind (run row17160Orientation.signs 6 0x42b5b2a442b5b2a4a2744276))).map Grid.toRows)
private def box17160_7_gram4_run0 : Option (Grid 12) := box17160_7_gram4_run0Rows.map Grid.ofRows
private theorem box17160_7_gram4_run0_eq : (box17160_7_gram2_right.bind (run row17160Orientation.signs 6 0x42b5b2a442b5b2a4a2744276)) = box17160_7_gram4_run0 := by decide +kernel

private theorem box17160_7_gram4_run : box17160_7_gram2_right.bind (run row17160Orientation.signs 6 0x42b5b2a442b5b2a4a2744276) = box17160_7_gram4_run0 :=
  box17160_7_gram4_run0_eq

def box17160_7_gram4 : Tree 12 := .close 6 0x42b5b2a442b5b2a4a2744276
private theorem box17160_7_gram4_checked : box17160_7_gram4.checkToFrom row17160Orientation.signs (fun _ => false) box17160_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box17160_7_gram4_run (by decide +kernel)

def box17160_7_gram2 : Tree 12 := .split 2 0xa276a681 4 7 (-188985872544160) box17160_7_gram3 box17160_7_gram4
private theorem box17160_7_gram2_checked : box17160_7_gram2.checkToFrom row17160Orientation.signs (fun _ => false) box17160_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box17160_7_gram2_run box17160_7_gram2_left_eq box17160_7_gram2_right_eq box17160_7_gram3_checked box17160_7_gram4_checked

private def box17160_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_7_gram1_right.bind (run row17160Orientation.signs 24 0x42b5b2a4a264a67242b5b2a4a27642b5a672a642b276a276b6a4a672a642a276a672a276a672a642a2764276b7a4a674))).map Grid.toRows)
private def box17160_7_gram5_run0 : Option (Grid 12) := box17160_7_gram5_run0Rows.map Grid.ofRows
private theorem box17160_7_gram5_run0_eq : (box17160_7_gram1_right.bind (run row17160Orientation.signs 24 0x42b5b2a4a264a67242b5b2a4a27642b5a672a642b276a276b6a4a672a642a276a672a276a672a642a2764276b7a4a674)) = box17160_7_gram5_run0 := by decide +kernel

private theorem box17160_7_gram5_run : box17160_7_gram1_right.bind (run row17160Orientation.signs 24 0x42b5b2a4a264a67242b5b2a4a27642b5a672a642b276a276b6a4a672a642a276a672a276a672a642a2764276b7a4a674) = box17160_7_gram5_run0 :=
  box17160_7_gram5_run0_eq

def box17160_7_gram5 : Tree 12 := .close 24 0x42b5b2a4a264a67242b5b2a4a27642b5a672a642b276a276b6a4a672a642a276a672a276a672a642a2764276b7a4a674
private theorem box17160_7_gram5_checked : box17160_7_gram5.checkToFrom row17160Orientation.signs (fun _ => false) box17160_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box17160_7_gram5_run (by decide +kernel)

def box17160_7_gram1 : Tree 12 := .split 0 0x0 4 7 (-169750631066612) box17160_7_gram2 box17160_7_gram5
private theorem box17160_7_gram1_checked : box17160_7_gram1.checkToFrom row17160Orientation.signs (fun _ => false) box17160_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box17160_7_gram1_run box17160_7_gram1_left_eq box17160_7_gram1_right_eq box17160_7_gram2_checked box17160_7_gram5_checked

private def box17160_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_7_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674))).map Grid.toRows)
private def box17160_7_gram6_run0 : Option (Grid 12) := box17160_7_gram6_run0Rows.map Grid.ofRows
private theorem box17160_7_gram6_run0_eq : (box17160_7_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674)) = box17160_7_gram6_run0 := by decide +kernel

private theorem box17160_7_gram6_run : box17160_7_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674) = box17160_7_gram6_run0 :=
  box17160_7_gram6_run0_eq

def box17160_7_gram6 : Tree 12 := .close 2 0x62a7a674
private theorem box17160_7_gram6_checked : box17160_7_gram6.checkToFrom row17160Orientation.signs (fun _ => false) box17160_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box17160_7_gram6_run (by decide +kernel)

def box17160_7_gram0 : Tree 12 := .split 1 0x6184 4 7 (-131280148111517) box17160_7_gram1 box17160_7_gram6
private theorem box17160_7_gram0_checked : box17160_7_gram0.checkToFrom row17160Orientation.signs (fun _ => false) box17160_7_start = true :=
  Tree.checkToFrom_split_eq box17160_7_gram0_run box17160_7_gram0_left_eq box17160_7_gram0_right_eq box17160_7_gram1_checked box17160_7_gram6_checked

def box17160_7 : CoherenceTree 12 := .box box17160_7_gram0

theorem box17160_7_checked : box17160_7.withAngles row17160Pattern row17160Orientation.signs row17160Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17160Pattern) (s := row17160Orientation.signs) (cuts := row17160Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box17160_7_gram0)
    box17160_7_start_eq box17160_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
