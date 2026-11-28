module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21924 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21924_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21924Pattern row21924Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box21924_0_start : Option (Grid 12) := box21924_0_startRows.map Grid.ofRows
private theorem box21924_0_start_eq : (some (angleStart row21924Pattern row21924Cuts (203787883138514, 205265626766245))) = box21924_0_start := by decide +kernel

private def box21924_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_0_start.bind (run row21924Orientation.signs 11 0x435154818571b48771a4a184b8715487a187b1758531))).map Grid.toRows)
private def box21924_0_gram0_run0 : Option (Grid 12) := box21924_0_gram0_run0Rows.map Grid.ofRows
private theorem box21924_0_gram0_run0_eq : (box21924_0_start.bind (run row21924Orientation.signs 11 0x435154818571b48771a4a184b8715487a187b1758531)) = box21924_0_gram0_run0 := by decide +kernel

private theorem box21924_0_gram0_run : box21924_0_start.bind (run row21924Orientation.signs 11 0x435154818571b48771a4a184b8715487a187b1758531) = box21924_0_gram0_run0 :=
  box21924_0_gram0_run0_eq

private def box21924_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_0_gram0_run0 0 0 3 4 (109036237723908) false).map Grid.toRows)
private def box21924_0_gram0_left : Option (Grid 12) := box21924_0_gram0_leftRows.map Grid.ofRows
private theorem box21924_0_gram0_left_eq : splitChild? row21924Orientation.signs box21924_0_gram0_run0 0 0 3 4 (109036237723908) false = box21924_0_gram0_left := by decide +kernel

private def box21924_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_0_gram0_run0 0 0 3 4 (109036237723908) true).map Grid.toRows)
private def box21924_0_gram0_right : Option (Grid 12) := box21924_0_gram0_rightRows.map Grid.ofRows
private theorem box21924_0_gram0_right_eq : splitChild? row21924Orientation.signs box21924_0_gram0_run0 0 0 3 4 (109036237723908) true = box21924_0_gram0_right := by decide +kernel

private def box21924_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_0_gram0_left.bind (run row21924Orientation.signs 15 0xb85454838543b481435185bab4a85487b875b17575848543a54185415431))).map Grid.toRows)
private def box21924_0_gram1_run0 : Option (Grid 12) := box21924_0_gram1_run0Rows.map Grid.ofRows
private theorem box21924_0_gram1_run0_eq : (box21924_0_gram0_left.bind (run row21924Orientation.signs 15 0xb85454838543b481435185bab4a85487b875b17575848543a54185415431)) = box21924_0_gram1_run0 := by decide +kernel

private theorem box21924_0_gram1_run : box21924_0_gram0_left.bind (run row21924Orientation.signs 15 0xb85454838543b481435185bab4a85487b875b17575848543a54185415431) = box21924_0_gram1_run0 :=
  box21924_0_gram1_run0_eq

def box21924_0_gram1 : Tree 12 := .close 15 0xb85454838543b481435185bab4a85487b875b17575848543a54185415431
private theorem box21924_0_gram1_checked : box21924_0_gram1.checkToFrom row21924Orientation.signs (fun _ => false) box21924_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box21924_0_gram1_run (by decide +kernel)

private def box21924_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_0_gram0_right.bind (run row21924Orientation.signs 10 0x3210215321303210215321303210215321303210))).map Grid.toRows)
private def box21924_0_gram2_run0 : Option (Grid 12) := box21924_0_gram2_run0Rows.map Grid.ofRows
private theorem box21924_0_gram2_run0_eq : (box21924_0_gram0_right.bind (run row21924Orientation.signs 10 0x3210215321303210215321303210215321303210)) = box21924_0_gram2_run0 := by decide +kernel

private theorem box21924_0_gram2_run : box21924_0_gram0_right.bind (run row21924Orientation.signs 10 0x3210215321303210215321303210215321303210) = box21924_0_gram2_run0 :=
  box21924_0_gram2_run0_eq

private def box21924_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_0_gram2_run0 0 0 3 4 (147375598010494) false).map Grid.toRows)
private def box21924_0_gram2_left : Option (Grid 12) := box21924_0_gram2_leftRows.map Grid.ofRows
private theorem box21924_0_gram2_left_eq : splitChild? row21924Orientation.signs box21924_0_gram2_run0 0 0 3 4 (147375598010494) false = box21924_0_gram2_left := by decide +kernel

private def box21924_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_0_gram2_run0 0 0 3 4 (147375598010494) true).map Grid.toRows)
private def box21924_0_gram2_right : Option (Grid 12) := box21924_0_gram2_rightRows.map Grid.ofRows
private theorem box21924_0_gram2_right_eq : splitChild? row21924Orientation.signs box21924_0_gram2_run0 0 0 3 4 (147375598010494) true = box21924_0_gram2_right := by decide +kernel

private def box21924_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_0_gram2_left.bind (run row21924Orientation.signs 17 0xa3b9b3757532a94073a8a084a3b98094a96094609840b3757384a043a341a0414031))).map Grid.toRows)
private def box21924_0_gram3_run0 : Option (Grid 12) := box21924_0_gram3_run0Rows.map Grid.ofRows
private theorem box21924_0_gram3_run0_eq : (box21924_0_gram2_left.bind (run row21924Orientation.signs 17 0xa3b9b3757532a94073a8a084a3b98094a96094609840b3757384a043a341a0414031)) = box21924_0_gram3_run0 := by decide +kernel

private theorem box21924_0_gram3_run : box21924_0_gram2_left.bind (run row21924Orientation.signs 17 0xa3b9b3757532a94073a8a084a3b98094a96094609840b3757384a043a341a0414031) = box21924_0_gram3_run0 :=
  box21924_0_gram3_run0_eq

def box21924_0_gram3 : Tree 12 := .close 17 0xa3b9b3757532a94073a8a084a3b98094a96094609840b3757384a043a341a0414031
private theorem box21924_0_gram3_checked : box21924_0_gram3.checkToFrom row21924Orientation.signs (fun _ => false) box21924_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box21924_0_gram3_run (by decide +kernel)

private def box21924_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_0_gram2_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_0_gram4_run0 : Option (Grid 12) := box21924_0_gram4_run0Rows.map Grid.ofRows
private theorem box21924_0_gram4_run0_eq : (box21924_0_gram2_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_0_gram4_run0 := by decide +kernel

private theorem box21924_0_gram4_run : box21924_0_gram2_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_0_gram4_run0 :=
  box21924_0_gram4_run0_eq

def box21924_0_gram4 : Tree 12 := .close 1 0x8043
private theorem box21924_0_gram4_checked : box21924_0_gram4.checkToFrom row21924Orientation.signs (fun _ => false) box21924_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box21924_0_gram4_run (by decide +kernel)

def box21924_0_gram2 : Tree 12 := .split 10 0x3210215321303210215321303210215321303210 3 4 (147375598010494) box21924_0_gram3 box21924_0_gram4
private theorem box21924_0_gram2_checked : box21924_0_gram2.checkToFrom row21924Orientation.signs (fun _ => false) box21924_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21924_0_gram2_run box21924_0_gram2_left_eq box21924_0_gram2_right_eq box21924_0_gram3_checked box21924_0_gram4_checked

def box21924_0_gram0 : Tree 12 := .split 11 0x435154818571b48771a4a184b8715487a187b1758531 3 4 (109036237723908) box21924_0_gram1 box21924_0_gram2
private theorem box21924_0_gram0_checked : box21924_0_gram0.checkToFrom row21924Orientation.signs (fun _ => false) box21924_0_start = true :=
  Tree.checkToFrom_split_eq box21924_0_gram0_run box21924_0_gram0_left_eq box21924_0_gram0_right_eq box21924_0_gram1_checked box21924_0_gram2_checked

def box21924_0 : CoherenceTree 12 := .box box21924_0_gram0

theorem box21924_0_checked : box21924_0.withAngles row21924Pattern row21924Orientation.signs row21924Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21924Pattern) (s := row21924Orientation.signs) (cuts := row21924Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box21924_0_gram0)
    box21924_0_start_eq box21924_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
