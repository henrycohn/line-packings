module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22837 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22837_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22837Pattern row22837Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box22837_4_start : Option (Grid 12) := box22837_4_startRows.map Grid.ofRows
private theorem box22837_4_start_eq : (some (angleStart row22837Pattern row22837Cuts (207482242207841, 207851678114774))) = box22837_4_start := by decide +kernel

private def box22837_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_4_start.bind (run row22837Orientation.signs 14 0xb4a1b175a18450315021213032105487a18721535371853121303210))).map Grid.toRows)
private def box22837_4_gram0_run0 : Option (Grid 12) := box22837_4_gram0_run0Rows.map Grid.ofRows
private theorem box22837_4_gram0_run0_eq : (box22837_4_start.bind (run row22837Orientation.signs 14 0xb4a1b175a18450315021213032105487a18721535371853121303210)) = box22837_4_gram0_run0 := by decide +kernel

private theorem box22837_4_gram0_run : box22837_4_start.bind (run row22837Orientation.signs 14 0xb4a1b175a18450315021213032105487a18721535371853121303210) = box22837_4_gram0_run0 :=
  box22837_4_gram0_run0_eq

private def box22837_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_4_gram0_run0 0 0 3 4 (116849378846954) false).map Grid.toRows)
private def box22837_4_gram0_left : Option (Grid 12) := box22837_4_gram0_leftRows.map Grid.ofRows
private theorem box22837_4_gram0_left_eq : splitChild? row22837Orientation.signs box22837_4_gram0_run0 0 0 3 4 (116849378846954) false = box22837_4_gram0_left := by decide +kernel

private def box22837_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_4_gram0_run0 0 0 3 4 (116849378846954) true).map Grid.toRows)
private def box22837_4_gram0_right : Option (Grid 12) := box22837_4_gram0_rightRows.map Grid.ofRows
private theorem box22837_4_gram0_right_eq : splitChild? row22837Orientation.signs box22837_4_gram0_run0 0 0 3 4 (116849378846954) true = box22837_4_gram0_right := by decide +kernel

private def box22837_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_4_gram0_left.bind (run row22837Orientation.signs 15 0x64b5b4757584658486748574548385434351534164905487857485415431))).map Grid.toRows)
private def box22837_4_gram1_run0 : Option (Grid 12) := box22837_4_gram1_run0Rows.map Grid.ofRows
private theorem box22837_4_gram1_run0_eq : (box22837_4_gram0_left.bind (run row22837Orientation.signs 15 0x64b5b4757584658486748574548385434351534164905487857485415431)) = box22837_4_gram1_run0 := by decide +kernel

private theorem box22837_4_gram1_run : box22837_4_gram0_left.bind (run row22837Orientation.signs 15 0x64b5b4757584658486748574548385434351534164905487857485415431) = box22837_4_gram1_run0 :=
  box22837_4_gram1_run0_eq

def box22837_4_gram1 : Tree 12 := .close 15 0x64b5b4757584658486748574548385434351534164905487857485415431
private theorem box22837_4_gram1_checked : box22837_4_gram1.checkToFrom row22837Orientation.signs (fun _ => false) box22837_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box22837_4_gram1_run (by decide +kernel)

private def box22837_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_4_gram0_right.bind (run row22837Orientation.signs 6 0x32102153a0516490a532a341))).map Grid.toRows)
private def box22837_4_gram2_run0 : Option (Grid 12) := box22837_4_gram2_run0Rows.map Grid.ofRows
private theorem box22837_4_gram2_run0_eq : (box22837_4_gram0_right.bind (run row22837Orientation.signs 6 0x32102153a0516490a532a341)) = box22837_4_gram2_run0 := by decide +kernel

private theorem box22837_4_gram2_run : box22837_4_gram0_right.bind (run row22837Orientation.signs 6 0x32102153a0516490a532a341) = box22837_4_gram2_run0 :=
  box22837_4_gram2_run0_eq

private def box22837_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_4_gram2_run0 0 0 3 4 (144009437407764) false).map Grid.toRows)
private def box22837_4_gram2_left : Option (Grid 12) := box22837_4_gram2_leftRows.map Grid.ofRows
private theorem box22837_4_gram2_left_eq : splitChild? row22837Orientation.signs box22837_4_gram2_run0 0 0 3 4 (144009437407764) false = box22837_4_gram2_left := by decide +kernel

private def box22837_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_4_gram2_run0 0 0 3 4 (144009437407764) true).map Grid.toRows)
private def box22837_4_gram2_right : Option (Grid 12) := box22837_4_gram2_rightRows.map Grid.ofRows
private theorem box22837_4_gram2_right_eq : splitChild? row22837Orientation.signs box22837_4_gram2_run0 0 0 3 4 (144009437407764) true = box22837_4_gram2_right := by decide +kernel

private def box22837_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_4_gram2_left.bind (run row22837Orientation.signs 18 0xa9b6b9a3a640b3a9b9a6b375a6747532b3416490a940a6407384a08490438043a3414031))).map Grid.toRows)
private def box22837_4_gram3_run0 : Option (Grid 12) := box22837_4_gram3_run0Rows.map Grid.ofRows
private theorem box22837_4_gram3_run0_eq : (box22837_4_gram2_left.bind (run row22837Orientation.signs 18 0xa9b6b9a3a640b3a9b9a6b375a6747532b3416490a940a6407384a08490438043a3414031)) = box22837_4_gram3_run0 := by decide +kernel

private theorem box22837_4_gram3_run : box22837_4_gram2_left.bind (run row22837Orientation.signs 18 0xa9b6b9a3a640b3a9b9a6b375a6747532b3416490a940a6407384a08490438043a3414031) = box22837_4_gram3_run0 :=
  box22837_4_gram3_run0_eq

def box22837_4_gram3 : Tree 12 := .close 18 0xa9b6b9a3a640b3a9b9a6b375a6747532b3416490a940a6407384a08490438043a3414031
private theorem box22837_4_gram3_checked : box22837_4_gram3.checkToFrom row22837Orientation.signs (fun _ => false) box22837_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box22837_4_gram3_run (by decide +kernel)

private def box22837_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_4_gram2_right.bind (run row22837Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22837_4_gram4_run0 : Option (Grid 12) := box22837_4_gram4_run0Rows.map Grid.ofRows
private theorem box22837_4_gram4_run0_eq : (box22837_4_gram2_right.bind (run row22837Orientation.signs 1 0x8043)) = box22837_4_gram4_run0 := by decide +kernel

private theorem box22837_4_gram4_run : box22837_4_gram2_right.bind (run row22837Orientation.signs 1 0x8043) = box22837_4_gram4_run0 :=
  box22837_4_gram4_run0_eq

def box22837_4_gram4 : Tree 12 := .close 1 0x8043
private theorem box22837_4_gram4_checked : box22837_4_gram4.checkToFrom row22837Orientation.signs (fun _ => false) box22837_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box22837_4_gram4_run (by decide +kernel)

def box22837_4_gram2 : Tree 12 := .split 6 0x32102153a0516490a532a341 3 4 (144009437407764) box22837_4_gram3 box22837_4_gram4
private theorem box22837_4_gram2_checked : box22837_4_gram2.checkToFrom row22837Orientation.signs (fun _ => false) box22837_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box22837_4_gram2_run box22837_4_gram2_left_eq box22837_4_gram2_right_eq box22837_4_gram3_checked box22837_4_gram4_checked

def box22837_4_gram0 : Tree 12 := .split 14 0xb4a1b175a18450315021213032105487a18721535371853121303210 3 4 (116849378846954) box22837_4_gram1 box22837_4_gram2
private theorem box22837_4_gram0_checked : box22837_4_gram0.checkToFrom row22837Orientation.signs (fun _ => false) box22837_4_start = true :=
  Tree.checkToFrom_split_eq box22837_4_gram0_run box22837_4_gram0_left_eq box22837_4_gram0_right_eq box22837_4_gram1_checked box22837_4_gram2_checked

def box22837_4 : CoherenceTree 12 := .box box22837_4_gram0

theorem box22837_4_checked : box22837_4.withAngles row22837Pattern row22837Orientation.signs row22837Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22837Pattern) (s := row22837Orientation.signs) (cuts := row22837Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box22837_4_gram0)
    box22837_4_start_eq box22837_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
