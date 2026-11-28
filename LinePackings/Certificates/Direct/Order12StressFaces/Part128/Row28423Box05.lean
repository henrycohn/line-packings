module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28423 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28423_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28423Pattern row28423Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box28423_5_start : Option (Grid 12) := box28423_5_startRows.map Grid.ofRows
private theorem box28423_5_start_eq : (some (angleStart row28423Pattern row28423Cuts (208590549928640, 208959985835573))) = box28423_5_start := by decide +kernel

private def box28423_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_5_start.bind (run row28423Orientation.signs 18 0x42802180a194a974829071907480a697429792767184b093b4838143a043904380437692))).map Grid.toRows)
private def box28423_5_gram0_run0 : Option (Grid 12) := box28423_5_gram0_run0Rows.map Grid.ofRows
private theorem box28423_5_gram0_run0_eq : (box28423_5_start.bind (run row28423Orientation.signs 18 0x42802180a194a974829071907480a697429792767184b093b4838143a043904380437692)) = box28423_5_gram0_run0 := by decide +kernel

private theorem box28423_5_gram0_run : box28423_5_start.bind (run row28423Orientation.signs 18 0x42802180a194a974829071907480a697429792767184b093b4838143a043904380437692) = box28423_5_gram0_run0 :=
  box28423_5_gram0_run0_eq

private def box28423_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_5_gram0_run0 0 0 10 11 (147863066302750) false).map Grid.toRows)
private def box28423_5_gram0_left : Option (Grid 12) := box28423_5_gram0_leftRows.map Grid.ofRows
private theorem box28423_5_gram0_left_eq : splitChild? row28423Orientation.signs box28423_5_gram0_run0 0 0 10 11 (147863066302750) false = box28423_5_gram0_left := by decide +kernel

private def box28423_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_5_gram0_run0 0 0 10 11 (147863066302750) true).map Grid.toRows)
private def box28423_5_gram0_right : Option (Grid 12) := box28423_5_gram0_rightRows.map Grid.ofRows
private theorem box28423_5_gram0_right_eq : splitChild? row28423Orientation.signs box28423_5_gram0_run0 0 0 10 11 (147863066302750) true = box28423_5_gram0_right := by decide +kernel

private def box28423_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_5_gram0_left.bind (run row28423Orientation.signs 5 0xa841b098a6b3b9a3ba53))).map Grid.toRows)
private def box28423_5_gram1_run0 : Option (Grid 12) := box28423_5_gram1_run0Rows.map Grid.ofRows
private theorem box28423_5_gram1_run0_eq : (box28423_5_gram0_left.bind (run row28423Orientation.signs 5 0xa841b098a6b3b9a3ba53)) = box28423_5_gram1_run0 := by decide +kernel

private theorem box28423_5_gram1_run : box28423_5_gram0_left.bind (run row28423Orientation.signs 5 0xa841b098a6b3b9a3ba53) = box28423_5_gram1_run0 :=
  box28423_5_gram1_run0_eq

private def box28423_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_5_gram1_run0 0 0 1 7 (-45894889764285) false).map Grid.toRows)
private def box28423_5_gram1_left : Option (Grid 12) := box28423_5_gram1_leftRows.map Grid.ofRows
private theorem box28423_5_gram1_left_eq : splitChild? row28423Orientation.signs box28423_5_gram1_run0 0 0 1 7 (-45894889764285) false = box28423_5_gram1_left := by decide +kernel

private def box28423_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_5_gram1_run0 0 0 1 7 (-45894889764285) true).map Grid.toRows)
private def box28423_5_gram1_right : Option (Grid 12) := box28423_5_gram1_rightRows.map Grid.ofRows
private theorem box28423_5_gram1_right_eq : splitChild? row28423Orientation.signs box28423_5_gram1_run0 0 0 1 7 (-45894889764285) true = box28423_5_gram1_right := by decide +kernel

private def box28423_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_5_gram1_left.bind (run row28423Orientation.signs 8 0x807474a07480a087a0b4b48270918271))).map Grid.toRows)
private def box28423_5_gram2_run0 : Option (Grid 12) := box28423_5_gram2_run0Rows.map Grid.ofRows
private theorem box28423_5_gram2_run0_eq : (box28423_5_gram1_left.bind (run row28423Orientation.signs 8 0x807474a07480a087a0b4b48270918271)) = box28423_5_gram2_run0 := by decide +kernel

private theorem box28423_5_gram2_run : box28423_5_gram1_left.bind (run row28423Orientation.signs 8 0x807474a07480a087a0b4b48270918271) = box28423_5_gram2_run0 :=
  box28423_5_gram2_run0_eq

def box28423_5_gram2 : Tree 12 := .close 8 0x807474a07480a087a0b4b48270918271
private theorem box28423_5_gram2_checked : box28423_5_gram2.checkToFrom row28423Orientation.signs (fun _ => false) box28423_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box28423_5_gram2_run (by decide +kernel)

private def box28423_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_5_gram1_right.bind (run row28423Orientation.signs 32 0x76a46492a64276429281827174804280218064a7a2b3b263649270827642a632928182718290428032802180a6979276a974a2b3764282907480428032807180b29692767692649270919781928142818271))).map Grid.toRows)
private def box28423_5_gram3_run0 : Option (Grid 12) := box28423_5_gram3_run0Rows.map Grid.ofRows
private theorem box28423_5_gram3_run0_eq : (box28423_5_gram1_right.bind (run row28423Orientation.signs 32 0x76a46492a64276429281827174804280218064a7a2b3b263649270827642a632928182718290428032802180a6979276a974a2b3764282907480428032807180b29692767692649270919781928142818271)) = box28423_5_gram3_run0 := by decide +kernel

private def box28423_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_5_gram3_run0.bind (run row28423Orientation.signs 9 0x76a46492a642764292818271748042802180))).map Grid.toRows)
private def box28423_5_gram3_run32 : Option (Grid 12) := box28423_5_gram3_run32Rows.map Grid.ofRows
private theorem box28423_5_gram3_run32_eq : (box28423_5_gram3_run0.bind (run row28423Orientation.signs 9 0x76a46492a642764292818271748042802180)) = box28423_5_gram3_run32 := by decide +kernel

private theorem box28423_5_gram3_run : box28423_5_gram1_right.bind (run row28423Orientation.signs 41 0x76a46492a64276429281827174804280218064a7a2b3b263649270827642a632928182718290428032802180a6979276a974a2b3764282907480428032807180b29692767692649270919781928142818271) = box28423_5_gram3_run32 :=
  run_from_eq row28423Orientation.signs 32 9 0x76a46492a64276429281827174804280218064a7a2b3b263649270827642a632928182718290428032802180a6979276a974a2b3764282907480428032807180b29692767692649270919781928142818271 box28423_5_gram3_run0_eq (box28423_5_gram3_run32_eq)

def box28423_5_gram3 : Tree 12 := .close 41 0x76a46492a64276429281827174804280218064a7a2b3b263649270827642a632928182718290428032802180a6979276a974a2b3764282907480428032807180b29692767692649270919781928142818271
private theorem box28423_5_gram3_checked : box28423_5_gram3.checkToFrom row28423Orientation.signs (fun _ => false) box28423_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box28423_5_gram3_run (by decide +kernel)

def box28423_5_gram1 : Tree 12 := .split 5 0xa841b098a6b3b9a3ba53 1 7 (-45894889764285) box28423_5_gram2 box28423_5_gram3
private theorem box28423_5_gram1_checked : box28423_5_gram1.checkToFrom row28423Orientation.signs (fun _ => false) box28423_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box28423_5_gram1_run box28423_5_gram1_left_eq box28423_5_gram1_right_eq box28423_5_gram2_checked box28423_5_gram3_checked

private def box28423_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_5_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53))).map Grid.toRows)
private def box28423_5_gram4_run0 : Option (Grid 12) := box28423_5_gram4_run0Rows.map Grid.ofRows
private theorem box28423_5_gram4_run0_eq : (box28423_5_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53)) = box28423_5_gram4_run0 := by decide +kernel

private theorem box28423_5_gram4_run : box28423_5_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53) = box28423_5_gram4_run0 :=
  box28423_5_gram4_run0_eq

def box28423_5_gram4 : Tree 12 := .close 2 0xa5b3ba53
private theorem box28423_5_gram4_checked : box28423_5_gram4.checkToFrom row28423Orientation.signs (fun _ => false) box28423_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box28423_5_gram4_run (by decide +kernel)

def box28423_5_gram0 : Tree 12 := .split 18 0x42802180a194a974829071907480a697429792767184b093b4838143a043904380437692 10 11 (147863066302750) box28423_5_gram1 box28423_5_gram4
private theorem box28423_5_gram0_checked : box28423_5_gram0.checkToFrom row28423Orientation.signs (fun _ => false) box28423_5_start = true :=
  Tree.checkToFrom_split_eq box28423_5_gram0_run box28423_5_gram0_left_eq box28423_5_gram0_right_eq box28423_5_gram1_checked box28423_5_gram4_checked

def box28423_5 : CoherenceTree 12 := .box box28423_5_gram0

theorem box28423_5_checked : box28423_5.withAngles row28423Pattern row28423Orientation.signs row28423Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28423Pattern) (s := row28423Orientation.signs) (cuts := row28423Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box28423_5_gram0)
    box28423_5_start_eq box28423_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
