module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17459 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17459_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17459Pattern row17459Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box17459_9_start : Option (Grid 12) := box17459_9_startRows.map Grid.ofRows
private theorem box17459_9_start_eq : (some (angleStart row17459Pattern row17459Cuts (209329421742506, 209698857649439))) = box17459_9_start := by decide +kernel

private def box17459_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_9_start.bind (run row17459Orientation.signs 32 0x40314375739597a6a97597a6a97597a6a97597a6a97597a697a5a975a9b4ba7474b997a6a985a875745373828762508376a28091a29697a5a9b4914384b2ba42213043b93286926461934253))).map Grid.toRows)
private def box17459_9_gram0_run0 : Option (Grid 12) := box17459_9_gram0_run0Rows.map Grid.ofRows
private theorem box17459_9_gram0_run0_eq : (box17459_9_start.bind (run row17459Orientation.signs 32 0x40314375739597a6a97597a6a97597a6a97597a6a97597a697a5a975a9b4ba7474b997a6a985a875745373828762508376a28091a29697a5a9b4914384b2ba42213043b93286926461934253)) = box17459_9_gram0_run0 := by decide +kernel

private def box17459_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_9_gram0_run0.bind (run row17459Orientation.signs 6 0x40314375739597a6a97597a6))).map Grid.toRows)
private def box17459_9_gram0_run32 : Option (Grid 12) := box17459_9_gram0_run32Rows.map Grid.ofRows
private theorem box17459_9_gram0_run32_eq : (box17459_9_gram0_run0.bind (run row17459Orientation.signs 6 0x40314375739597a6a97597a6)) = box17459_9_gram0_run32 := by decide +kernel

private theorem box17459_9_gram0_run : box17459_9_start.bind (run row17459Orientation.signs 38 0x40314375739597a6a97597a6a97597a6a97597a6a97597a697a5a975a9b4ba7474b997a6a985a875745373828762508376a28091a29697a5a9b4914384b2ba42213043b93286926461934253) = box17459_9_gram0_run32 :=
  run_from_eq row17459Orientation.signs 32 6 0x40314375739597a6a97597a6a97597a6a97597a6a97597a697a5a975a9b4ba7474b997a6a985a875745373828762508376a28091a29697a5a9b4914384b2ba42213043b93286926461934253 box17459_9_gram0_run0_eq (box17459_9_gram0_run32_eq)

private def box17459_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_9_gram0_run32 0 0 0 5 (101347424081359) false).map Grid.toRows)
private def box17459_9_gram0_left : Option (Grid 12) := box17459_9_gram0_leftRows.map Grid.ofRows
private theorem box17459_9_gram0_left_eq : splitChild? row17459Orientation.signs box17459_9_gram0_run32 0 0 0 5 (101347424081359) false = box17459_9_gram0_left := by decide +kernel

private def box17459_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_9_gram0_run32 0 0 0 5 (101347424081359) true).map Grid.toRows)
private def box17459_9_gram0_right : Option (Grid 12) := box17459_9_gram0_rightRows.map Grid.ofRows
private theorem box17459_9_gram0_right_eq : splitChild? row17459Orientation.signs box17459_9_gram0_run32 0 0 0 5 (101347424081359) true = box17459_9_gram0_right := by decide +kernel

private def box17459_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_9_gram0_left.bind (run row17459Orientation.signs 4 0x9143b6a7ba7474b9))).map Grid.toRows)
private def box17459_9_gram1_run0 : Option (Grid 12) := box17459_9_gram1_run0Rows.map Grid.ofRows
private theorem box17459_9_gram1_run0_eq : (box17459_9_gram0_left.bind (run row17459Orientation.signs 4 0x9143b6a7ba7474b9)) = box17459_9_gram1_run0 := by decide +kernel

private theorem box17459_9_gram1_run : box17459_9_gram0_left.bind (run row17459Orientation.signs 4 0x9143b6a7ba7474b9) = box17459_9_gram1_run0 :=
  box17459_9_gram1_run0_eq

private def box17459_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_9_gram1_run0 0 0 0 5 (67550653829125) false).map Grid.toRows)
private def box17459_9_gram1_left : Option (Grid 12) := box17459_9_gram1_leftRows.map Grid.ofRows
private theorem box17459_9_gram1_left_eq : splitChild? row17459Orientation.signs box17459_9_gram1_run0 0 0 0 5 (67550653829125) false = box17459_9_gram1_left := by decide +kernel

private def box17459_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_9_gram1_run0 0 0 0 5 (67550653829125) true).map Grid.toRows)
private def box17459_9_gram1_right : Option (Grid 12) := box17459_9_gram1_rightRows.map Grid.ofRows
private theorem box17459_9_gram1_right_eq : splitChild? row17459Orientation.signs box17459_9_gram1_run0 0 0 0 5 (67550653829125) true = box17459_9_gram1_right := by decide +kernel

private def box17459_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_9_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520))).map Grid.toRows)
private def box17459_9_gram2_run0 : Option (Grid 12) := box17459_9_gram2_run0Rows.map Grid.ofRows
private theorem box17459_9_gram2_run0_eq : (box17459_9_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520)) = box17459_9_gram2_run0 := by decide +kernel

private theorem box17459_9_gram2_run : box17459_9_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520) = box17459_9_gram2_run0 :=
  box17459_9_gram2_run0_eq

def box17459_9_gram2 : Tree 12 := .close 5 0x60959053506265906520
private theorem box17459_9_gram2_checked : box17459_9_gram2.checkToFrom row17459Orientation.signs (fun _ => false) box17459_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box17459_9_gram2_run (by decide +kernel)

private def box17459_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_9_gram1_right.bind (run row17459Orientation.signs 31 0x621060b961b8b6a7b09776a261827062b6908690765021303210a2968295709592536052b0816590813021303210b094b054908380534053809121505130))).map Grid.toRows)
private def box17459_9_gram3_run0 : Option (Grid 12) := box17459_9_gram3_run0Rows.map Grid.ofRows
private theorem box17459_9_gram3_run0_eq : (box17459_9_gram1_right.bind (run row17459Orientation.signs 31 0x621060b961b8b6a7b09776a261827062b6908690765021303210a2968295709592536052b0816590813021303210b094b054908380534053809121505130)) = box17459_9_gram3_run0 := by decide +kernel

private theorem box17459_9_gram3_run : box17459_9_gram1_right.bind (run row17459Orientation.signs 31 0x621060b961b8b6a7b09776a261827062b6908690765021303210a2968295709592536052b0816590813021303210b094b054908380534053809121505130) = box17459_9_gram3_run0 :=
  box17459_9_gram3_run0_eq

def box17459_9_gram3 : Tree 12 := .close 31 0x621060b961b8b6a7b09776a261827062b6908690765021303210a2968295709592536052b0816590813021303210b094b054908380534053809121505130
private theorem box17459_9_gram3_checked : box17459_9_gram3.checkToFrom row17459Orientation.signs (fun _ => false) box17459_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box17459_9_gram3_run (by decide +kernel)

def box17459_9_gram1 : Tree 12 := .split 4 0x9143b6a7ba7474b9 0 5 (67550653829125) box17459_9_gram2 box17459_9_gram3
private theorem box17459_9_gram1_checked : box17459_9_gram1.checkToFrom row17459Orientation.signs (fun _ => false) box17459_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box17459_9_gram1_run box17459_9_gram1_left_eq box17459_9_gram1_right_eq box17459_9_gram2_checked box17459_9_gram3_checked

private def box17459_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_9_gram0_right.bind (run row17459Orientation.signs 17 0x60b8b6a7b094b054945376a29031403191804310a286a8b484538053405340314350))).map Grid.toRows)
private def box17459_9_gram4_run0 : Option (Grid 12) := box17459_9_gram4_run0Rows.map Grid.ofRows
private theorem box17459_9_gram4_run0_eq : (box17459_9_gram0_right.bind (run row17459Orientation.signs 17 0x60b8b6a7b094b054945376a29031403191804310a286a8b484538053405340314350)) = box17459_9_gram4_run0 := by decide +kernel

private theorem box17459_9_gram4_run : box17459_9_gram0_right.bind (run row17459Orientation.signs 17 0x60b8b6a7b094b054945376a29031403191804310a286a8b484538053405340314350) = box17459_9_gram4_run0 :=
  box17459_9_gram4_run0_eq

def box17459_9_gram4 : Tree 12 := .close 17 0x60b8b6a7b094b054945376a29031403191804310a286a8b484538053405340314350
private theorem box17459_9_gram4_checked : box17459_9_gram4.checkToFrom row17459Orientation.signs (fun _ => false) box17459_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box17459_9_gram4_run (by decide +kernel)

def box17459_9_gram0 : Tree 12 := .split 38 0x40314375739597a6a97597a6a97597a6a97597a6a97597a697a5a975a9b4ba7474b997a6a985a875745373828762508376a28091a29697a5a9b4914384b2ba42213043b93286926461934253 0 5 (101347424081359) box17459_9_gram1 box17459_9_gram4
private theorem box17459_9_gram0_checked : box17459_9_gram0.checkToFrom row17459Orientation.signs (fun _ => false) box17459_9_start = true :=
  Tree.checkToFrom_split_eq box17459_9_gram0_run box17459_9_gram0_left_eq box17459_9_gram0_right_eq box17459_9_gram1_checked box17459_9_gram4_checked

def box17459_9 : CoherenceTree 12 := .box box17459_9_gram0

theorem box17459_9_checked : box17459_9.withAngles row17459Pattern row17459Orientation.signs row17459Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17459Pattern) (s := row17459Orientation.signs) (cuts := row17459Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17459_9_gram0)
    box17459_9_start_eq box17459_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
