module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box18116_2_start : Option (Grid 12) := box18116_2_startRows.map Grid.ofRows
private theorem box18116_2_start_eq : (some (angleStart row18116Pattern row18116Cuts (204526754952379, 204896190859312))) = box18116_2_start := by decide +kernel

private def box18116_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_2_start.bind (run row18116Orientation.signs 22 0x21303210215332102153423121303210215342302130321064972153904354a1748183718041723021303210))).map Grid.toRows)
private def box18116_2_gram0_run0 : Option (Grid 12) := box18116_2_gram0_run0Rows.map Grid.ofRows
private theorem box18116_2_gram0_run0_eq : (box18116_2_start.bind (run row18116Orientation.signs 22 0x21303210215332102153423121303210215342302130321064972153904354a1748183718041723021303210)) = box18116_2_gram0_run0 := by decide +kernel

private theorem box18116_2_gram0_run : box18116_2_start.bind (run row18116Orientation.signs 22 0x21303210215332102153423121303210215342302130321064972153904354a1748183718041723021303210) = box18116_2_gram0_run0 :=
  box18116_2_gram0_run0_eq

private def box18116_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_2_gram0_run0 0 0 4 6 (-116184976641594) false).map Grid.toRows)
private def box18116_2_gram0_left : Option (Grid 12) := box18116_2_gram0_leftRows.map Grid.ofRows
private theorem box18116_2_gram0_left_eq : splitChild? row18116Orientation.signs box18116_2_gram0_run0 0 0 4 6 (-116184976641594) false = box18116_2_gram0_left := by decide +kernel

private def box18116_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_2_gram0_run0 0 0 4 6 (-116184976641594) true).map Grid.toRows)
private def box18116_2_gram0_right : Option (Grid 12) := box18116_2_gram0_rightRows.map Grid.ofRows
private theorem box18116_2_gram0_right_eq : splitChild? row18116Orientation.signs box18116_2_gram0_run0 0 0 4 6 (-116184976641594) true = box18116_2_gram0_right := by decide +kernel

private def box18116_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_2_gram0_left.bind (run row18116Orientation.signs 18 0xa052541060525021213042103210215321303210215332106384a2542153213042103210))).map Grid.toRows)
private def box18116_2_gram1_run0 : Option (Grid 12) := box18116_2_gram1_run0Rows.map Grid.ofRows
private theorem box18116_2_gram1_run0_eq : (box18116_2_gram0_left.bind (run row18116Orientation.signs 18 0xa052541060525021213042103210215321303210215332106384a2542153213042103210)) = box18116_2_gram1_run0 := by decide +kernel

private theorem box18116_2_gram1_run : box18116_2_gram0_left.bind (run row18116Orientation.signs 18 0xa052541060525021213042103210215321303210215332106384a2542153213042103210) = box18116_2_gram1_run0 :=
  box18116_2_gram1_run0_eq

private def box18116_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_2_gram1_run0 0 0 0 6 (97863269242343) false).map Grid.toRows)
private def box18116_2_gram1_left : Option (Grid 12) := box18116_2_gram1_leftRows.map Grid.ofRows
private theorem box18116_2_gram1_left_eq : splitChild? row18116Orientation.signs box18116_2_gram1_run0 0 0 0 6 (97863269242343) false = box18116_2_gram1_left := by decide +kernel

private def box18116_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_2_gram1_run0 0 0 0 6 (97863269242343) true).map Grid.toRows)
private def box18116_2_gram1_right : Option (Grid 12) := box18116_2_gram1_rightRows.map Grid.ofRows
private theorem box18116_2_gram1_right_eq : splitChild? row18116Orientation.signs box18116_2_gram1_run0 0 0 0 6 (97863269242343) true = box18116_2_gram1_right := by decide +kernel

private def box18116_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_2_gram1_left.bind (run row18116Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18116_2_gram2_run0 : Option (Grid 12) := box18116_2_gram2_run0Rows.map Grid.ofRows
private theorem box18116_2_gram2_run0_eq : (box18116_2_gram1_left.bind (run row18116Orientation.signs 1 0x6390)) = box18116_2_gram2_run0 := by decide +kernel

private theorem box18116_2_gram2_run : box18116_2_gram1_left.bind (run row18116Orientation.signs 1 0x6390) = box18116_2_gram2_run0 :=
  box18116_2_gram2_run0_eq

private def box18116_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_2_gram2_run0 0 0 4 6 (-160540583750453) false).map Grid.toRows)
private def box18116_2_gram2_left : Option (Grid 12) := box18116_2_gram2_leftRows.map Grid.ofRows
private theorem box18116_2_gram2_left_eq : splitChild? row18116Orientation.signs box18116_2_gram2_run0 0 0 4 6 (-160540583750453) false = box18116_2_gram2_left := by decide +kernel

private def box18116_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_2_gram2_run0 0 0 4 6 (-160540583750453) true).map Grid.toRows)
private def box18116_2_gram2_right : Option (Grid 12) := box18116_2_gram2_rightRows.map Grid.ofRows
private theorem box18116_2_gram2_right_eq : splitChild? row18116Orientation.signs box18116_2_gram2_run0 0 0 4 6 (-160540583750453) true = box18116_2_gram2_right := by decide +kernel

private def box18116_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_2_gram2_left.bind (run row18116Orientation.signs 7 0x8640809660949084986490648064))).map Grid.toRows)
private def box18116_2_gram3_run0 : Option (Grid 12) := box18116_2_gram3_run0Rows.map Grid.ofRows
private theorem box18116_2_gram3_run0_eq : (box18116_2_gram2_left.bind (run row18116Orientation.signs 7 0x8640809660949084986490648064)) = box18116_2_gram3_run0 := by decide +kernel

private theorem box18116_2_gram3_run : box18116_2_gram2_left.bind (run row18116Orientation.signs 7 0x8640809660949084986490648064) = box18116_2_gram3_run0 :=
  box18116_2_gram3_run0_eq

def box18116_2_gram3 : Tree 12 := .close 7 0x8640809660949084986490648064
private theorem box18116_2_gram3_checked : box18116_2_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box18116_2_gram3_run (by decide +kernel)

private def box18116_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_2_gram2_right.bind (run row18116Orientation.signs 10 0x60a4a084608480646043806263526052a6406540))).map Grid.toRows)
private def box18116_2_gram4_run0 : Option (Grid 12) := box18116_2_gram4_run0Rows.map Grid.ofRows
private theorem box18116_2_gram4_run0_eq : (box18116_2_gram2_right.bind (run row18116Orientation.signs 10 0x60a4a084608480646043806263526052a6406540)) = box18116_2_gram4_run0 := by decide +kernel

private theorem box18116_2_gram4_run : box18116_2_gram2_right.bind (run row18116Orientation.signs 10 0x60a4a084608480646043806263526052a6406540) = box18116_2_gram4_run0 :=
  box18116_2_gram4_run0_eq

def box18116_2_gram4 : Tree 12 := .close 10 0x60a4a084608480646043806263526052a6406540
private theorem box18116_2_gram4_checked : box18116_2_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box18116_2_gram4_run (by decide +kernel)

def box18116_2_gram2 : Tree 12 := .split 1 0x6390 4 6 (-160540583750453) box18116_2_gram3 box18116_2_gram4
private theorem box18116_2_gram2_checked : box18116_2_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_2_gram2_run box18116_2_gram2_left_eq box18116_2_gram2_right_eq box18116_2_gram3_checked box18116_2_gram4_checked

private def box18116_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_2_gram1_right.bind (run row18116Orientation.signs 4 0x6152653263406320))).map Grid.toRows)
private def box18116_2_gram5_run0 : Option (Grid 12) := box18116_2_gram5_run0Rows.map Grid.ofRows
private theorem box18116_2_gram5_run0_eq : (box18116_2_gram1_right.bind (run row18116Orientation.signs 4 0x6152653263406320)) = box18116_2_gram5_run0 := by decide +kernel

private theorem box18116_2_gram5_run : box18116_2_gram1_right.bind (run row18116Orientation.signs 4 0x6152653263406320) = box18116_2_gram5_run0 :=
  box18116_2_gram5_run0_eq

private def box18116_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_2_gram5_run0 0 0 4 6 (-160540583750453) false).map Grid.toRows)
private def box18116_2_gram5_left : Option (Grid 12) := box18116_2_gram5_leftRows.map Grid.ofRows
private theorem box18116_2_gram5_left_eq : splitChild? row18116Orientation.signs box18116_2_gram5_run0 0 0 4 6 (-160540583750453) false = box18116_2_gram5_left := by decide +kernel

private def box18116_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_2_gram5_run0 0 0 4 6 (-160540583750453) true).map Grid.toRows)
private def box18116_2_gram5_right : Option (Grid 12) := box18116_2_gram5_rightRows.map Grid.ofRows
private theorem box18116_2_gram5_right_eq : splitChild? row18116Orientation.signs box18116_2_gram5_run0 0 0 4 6 (-160540583750453) true = box18116_2_gram5_right := by decide +kernel

private def box18116_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_2_gram5_left.bind (run row18116Orientation.signs 9 0x214042868271829392637263839463949864))).map Grid.toRows)
private def box18116_2_gram6_run0 : Option (Grid 12) := box18116_2_gram6_run0Rows.map Grid.ofRows
private theorem box18116_2_gram6_run0_eq : (box18116_2_gram5_left.bind (run row18116Orientation.signs 9 0x214042868271829392637263839463949864)) = box18116_2_gram6_run0 := by decide +kernel

private theorem box18116_2_gram6_run : box18116_2_gram5_left.bind (run row18116Orientation.signs 9 0x214042868271829392637263839463949864) = box18116_2_gram6_run0 :=
  box18116_2_gram6_run0_eq

def box18116_2_gram6 : Tree 12 := .close 9 0x214042868271829392637263839463949864
private theorem box18116_2_gram6_checked : box18116_2_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box18116_2_gram6_run (by decide +kernel)

private def box18116_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_2_gram5_right.bind (run row18116Orientation.signs 13 0x4286827676817261619472637681918661949186619491849864))).map Grid.toRows)
private def box18116_2_gram7_run0 : Option (Grid 12) := box18116_2_gram7_run0Rows.map Grid.ofRows
private theorem box18116_2_gram7_run0_eq : (box18116_2_gram5_right.bind (run row18116Orientation.signs 13 0x4286827676817261619472637681918661949186619491849864)) = box18116_2_gram7_run0 := by decide +kernel

private theorem box18116_2_gram7_run : box18116_2_gram5_right.bind (run row18116Orientation.signs 13 0x4286827676817261619472637681918661949186619491849864) = box18116_2_gram7_run0 :=
  box18116_2_gram7_run0_eq

def box18116_2_gram7 : Tree 12 := .close 13 0x4286827676817261619472637681918661949186619491849864
private theorem box18116_2_gram7_checked : box18116_2_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box18116_2_gram7_run (by decide +kernel)

def box18116_2_gram5 : Tree 12 := .split 4 0x6152653263406320 4 6 (-160540583750453) box18116_2_gram6 box18116_2_gram7
private theorem box18116_2_gram5_checked : box18116_2_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box18116_2_gram5_run box18116_2_gram5_left_eq box18116_2_gram5_right_eq box18116_2_gram6_checked box18116_2_gram7_checked

def box18116_2_gram1 : Tree 12 := .split 18 0xa052541060525021213042103210215321303210215332106384a2542153213042103210 0 6 (97863269242343) box18116_2_gram2 box18116_2_gram5
private theorem box18116_2_gram1_checked : box18116_2_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_2_gram1_run box18116_2_gram1_left_eq box18116_2_gram1_right_eq box18116_2_gram2_checked box18116_2_gram5_checked

private def box18116_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_2_gram0_right.bind (run row18116Orientation.signs 25 0x4296928682717230213042103210986470647263215360525021639021303210649774967486639421536052502121303210))).map Grid.toRows)
private def box18116_2_gram8_run0 : Option (Grid 12) := box18116_2_gram8_run0Rows.map Grid.ofRows
private theorem box18116_2_gram8_run0_eq : (box18116_2_gram0_right.bind (run row18116Orientation.signs 25 0x4296928682717230213042103210986470647263215360525021639021303210649774967486639421536052502121303210)) = box18116_2_gram8_run0 := by decide +kernel

private theorem box18116_2_gram8_run : box18116_2_gram0_right.bind (run row18116Orientation.signs 25 0x4296928682717230213042103210986470647263215360525021639021303210649774967486639421536052502121303210) = box18116_2_gram8_run0 :=
  box18116_2_gram8_run0_eq

def box18116_2_gram8 : Tree 12 := .close 25 0x4296928682717230213042103210986470647263215360525021639021303210649774967486639421536052502121303210
private theorem box18116_2_gram8_checked : box18116_2_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box18116_2_gram8_run (by decide +kernel)

def box18116_2_gram0 : Tree 12 := .split 22 0x21303210215332102153423121303210215342302130321064972153904354a1748183718041723021303210 4 6 (-116184976641594) box18116_2_gram1 box18116_2_gram8
private theorem box18116_2_gram0_checked : box18116_2_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_2_start = true :=
  Tree.checkToFrom_split_eq box18116_2_gram0_run box18116_2_gram0_left_eq box18116_2_gram0_right_eq box18116_2_gram1_checked box18116_2_gram8_checked

def box18116_2 : CoherenceTree 12 := .box box18116_2_gram0

theorem box18116_2_checked : box18116_2.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box18116_2_gram0)
    box18116_2_start_eq box18116_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
