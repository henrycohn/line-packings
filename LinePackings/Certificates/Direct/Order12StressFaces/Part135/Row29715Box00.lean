module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box29715_0_start : Option (Grid 12) := box29715_0_startRows.map Grid.ofRows
private theorem box29715_0_start_eq : (some (angleStart row29715Pattern row29715Cuts (203787883138514, 204526754952379))) = box29715_0_start := by decide +kernel

private def box29715_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_0_start.bind (run row29715Orientation.signs 11 0x21303210619443a785b6948673a550a4b891a4702130))).map Grid.toRows)
private def box29715_0_gram0_run0 : Option (Grid 12) := box29715_0_gram0_run0Rows.map Grid.ofRows
private theorem box29715_0_gram0_run0_eq : (box29715_0_start.bind (run row29715Orientation.signs 11 0x21303210619443a785b6948673a550a4b891a4702130)) = box29715_0_gram0_run0 := by decide +kernel

private theorem box29715_0_gram0_run : box29715_0_start.bind (run row29715Orientation.signs 11 0x21303210619443a785b6948673a550a4b891a4702130) = box29715_0_gram0_run0 :=
  box29715_0_gram0_run0_eq

private def box29715_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_0_gram0_run0 0 0 2 4 (-109068316513145) false).map Grid.toRows)
private def box29715_0_gram0_left : Option (Grid 12) := box29715_0_gram0_leftRows.map Grid.ofRows
private theorem box29715_0_gram0_left_eq : splitChild? row29715Orientation.signs box29715_0_gram0_run0 0 0 2 4 (-109068316513145) false = box29715_0_gram0_left := by decide +kernel

private def box29715_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_0_gram0_run0 0 0 2 4 (-109068316513145) true).map Grid.toRows)
private def box29715_0_gram0_right : Option (Grid 12) := box29715_0_gram0_rightRows.map Grid.ofRows
private theorem box29715_0_gram0_right_eq : splitChild? row29715Orientation.signs box29715_0_gram0_run0 0 0 2 4 (-109068316513145) true = box29715_0_gram0_right := by decide +kernel

private def box29715_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_0_gram0_left.bind (run row29715Orientation.signs 2 0xb2655284))).map Grid.toRows)
private def box29715_0_gram1_run0 : Option (Grid 12) := box29715_0_gram1_run0Rows.map Grid.ofRows
private theorem box29715_0_gram1_run0_eq : (box29715_0_gram0_left.bind (run row29715Orientation.signs 2 0xb2655284)) = box29715_0_gram1_run0 := by decide +kernel

private theorem box29715_0_gram1_run : box29715_0_gram0_left.bind (run row29715Orientation.signs 2 0xb2655284) = box29715_0_gram1_run0 :=
  box29715_0_gram1_run0_eq

private def box29715_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_0_gram1_run0 0 0 1 2 (72588065781971) false).map Grid.toRows)
private def box29715_0_gram1_left : Option (Grid 12) := box29715_0_gram1_leftRows.map Grid.ofRows
private theorem box29715_0_gram1_left_eq : splitChild? row29715Orientation.signs box29715_0_gram1_run0 0 0 1 2 (72588065781971) false = box29715_0_gram1_left := by decide +kernel

private def box29715_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_0_gram1_run0 0 0 1 2 (72588065781971) true).map Grid.toRows)
private def box29715_0_gram1_right : Option (Grid 12) := box29715_0_gram1_rightRows.map Grid.ofRows
private theorem box29715_0_gram1_right_eq : splitChild? row29715Orientation.signs box29715_0_gram1_run0 0 0 1 2 (72588065781971) true = box29715_0_gram1_right := by decide +kernel

private def box29715_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_0_gram1_left.bind (run row29715Orientation.signs 32 0x75323281832153212130321052b6839632a5a275b2657352b29192816321923021306320321052b63275b2659064a2537352b2816051213052b63275b265735252b6b2813210))).map Grid.toRows)
private def box29715_0_gram2_run0 : Option (Grid 12) := box29715_0_gram2_run0Rows.map Grid.ofRows
private theorem box29715_0_gram2_run0_eq : (box29715_0_gram1_left.bind (run row29715Orientation.signs 32 0x75323281832153212130321052b6839632a5a275b2657352b29192816321923021306320321052b63275b2659064a2537352b2816051213052b63275b265735252b6b2813210)) = box29715_0_gram2_run0 := by decide +kernel

private def box29715_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_0_gram2_run0.bind (run row29715Orientation.signs 3 0x753232818321))).map Grid.toRows)
private def box29715_0_gram2_run32 : Option (Grid 12) := box29715_0_gram2_run32Rows.map Grid.ofRows
private theorem box29715_0_gram2_run32_eq : (box29715_0_gram2_run0.bind (run row29715Orientation.signs 3 0x753232818321)) = box29715_0_gram2_run32 := by decide +kernel

private theorem box29715_0_gram2_run : box29715_0_gram1_left.bind (run row29715Orientation.signs 35 0x75323281832153212130321052b6839632a5a275b2657352b29192816321923021306320321052b63275b2659064a2537352b2816051213052b63275b265735252b6b2813210) = box29715_0_gram2_run32 :=
  run_from_eq row29715Orientation.signs 32 3 0x75323281832153212130321052b6839632a5a275b2657352b29192816321923021306320321052b63275b2659064a2537352b2816051213052b63275b265735252b6b2813210 box29715_0_gram2_run0_eq (box29715_0_gram2_run32_eq)

def box29715_0_gram2 : Tree 12 := .close 35 0x75323281832153212130321052b6839632a5a275b2657352b29192816321923021306320321052b63275b2659064a2537352b2816051213052b63275b265735252b6b2813210
private theorem box29715_0_gram2_checked : box29715_0_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box29715_0_gram2_run (by decide +kernel)

private def box29715_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_0_gram1_right.bind (run row29715Orientation.signs 7 0x4372734242514321213052103210))).map Grid.toRows)
private def box29715_0_gram3_run0 : Option (Grid 12) := box29715_0_gram3_run0Rows.map Grid.ofRows
private theorem box29715_0_gram3_run0_eq : (box29715_0_gram1_right.bind (run row29715Orientation.signs 7 0x4372734242514321213052103210)) = box29715_0_gram3_run0 := by decide +kernel

private theorem box29715_0_gram3_run : box29715_0_gram1_right.bind (run row29715Orientation.signs 7 0x4372734242514321213052103210) = box29715_0_gram3_run0 :=
  box29715_0_gram3_run0_eq

def box29715_0_gram3 : Tree 12 := .close 7 0x4372734242514321213052103210
private theorem box29715_0_gram3_checked : box29715_0_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_0_gram3_run (by decide +kernel)

def box29715_0_gram1 : Tree 12 := .split 2 0xb2655284 1 2 (72588065781971) box29715_0_gram2 box29715_0_gram3
private theorem box29715_0_gram1_checked : box29715_0_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_0_gram1_run box29715_0_gram1_left_eq box29715_0_gram1_right_eq box29715_0_gram2_checked box29715_0_gram3_checked

private def box29715_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_0_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_0_gram4_run0 : Option (Grid 12) := box29715_0_gram4_run0Rows.map Grid.ofRows
private theorem box29715_0_gram4_run0_eq : (box29715_0_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_0_gram4_run0 := by decide +kernel

private theorem box29715_0_gram4_run : box29715_0_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_0_gram4_run0 :=
  box29715_0_gram4_run0_eq

private def box29715_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_0_gram4_run0 0 0 1 2 (81514545705945) false).map Grid.toRows)
private def box29715_0_gram4_left : Option (Grid 12) := box29715_0_gram4_leftRows.map Grid.ofRows
private theorem box29715_0_gram4_left_eq : splitChild? row29715Orientation.signs box29715_0_gram4_run0 0 0 1 2 (81514545705945) false = box29715_0_gram4_left := by decide +kernel

private def box29715_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_0_gram4_run0 0 0 1 2 (81514545705945) true).map Grid.toRows)
private def box29715_0_gram4_right : Option (Grid 12) := box29715_0_gram4_rightRows.map Grid.ofRows
private theorem box29715_0_gram4_right_eq : splitChild? row29715Orientation.signs box29715_0_gram4_run0 0 0 1 2 (81514545705945) true = box29715_0_gram4_right := by decide +kernel

private def box29715_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_0_gram4_left.bind (run row29715Orientation.signs 17 0x52b6b265b29192415241942121303275425152b6b26552b6b2969264b28192813210))).map Grid.toRows)
private def box29715_0_gram5_run0 : Option (Grid 12) := box29715_0_gram5_run0Rows.map Grid.ofRows
private theorem box29715_0_gram5_run0_eq : (box29715_0_gram4_left.bind (run row29715Orientation.signs 17 0x52b6b265b29192415241942121303275425152b6b26552b6b2969264b28192813210)) = box29715_0_gram5_run0 := by decide +kernel

private theorem box29715_0_gram5_run : box29715_0_gram4_left.bind (run row29715Orientation.signs 17 0x52b6b265b29192415241942121303275425152b6b26552b6b2969264b28192813210) = box29715_0_gram5_run0 :=
  box29715_0_gram5_run0_eq

def box29715_0_gram5 : Tree 12 := .close 17 0x52b6b265b29192415241942121303275425152b6b26552b6b2969264b28192813210
private theorem box29715_0_gram5_checked : box29715_0_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box29715_0_gram5_run (by decide +kernel)

private def box29715_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_0_gram4_right.bind (run row29715Orientation.signs 13 0x21b9b265926492835283427373828372b2818321213052103210))).map Grid.toRows)
private def box29715_0_gram6_run0 : Option (Grid 12) := box29715_0_gram6_run0Rows.map Grid.ofRows
private theorem box29715_0_gram6_run0_eq : (box29715_0_gram4_right.bind (run row29715Orientation.signs 13 0x21b9b265926492835283427373828372b2818321213052103210)) = box29715_0_gram6_run0 := by decide +kernel

private theorem box29715_0_gram6_run : box29715_0_gram4_right.bind (run row29715Orientation.signs 13 0x21b9b265926492835283427373828372b2818321213052103210) = box29715_0_gram6_run0 :=
  box29715_0_gram6_run0_eq

def box29715_0_gram6 : Tree 12 := .close 13 0x21b9b265926492835283427373828372b2818321213052103210
private theorem box29715_0_gram6_checked : box29715_0_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box29715_0_gram6_run (by decide +kernel)

def box29715_0_gram4 : Tree 12 := .split 1 0x8742 1 2 (81514545705945) box29715_0_gram5 box29715_0_gram6
private theorem box29715_0_gram4_checked : box29715_0_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_0_gram4_run box29715_0_gram4_left_eq box29715_0_gram4_right_eq box29715_0_gram5_checked box29715_0_gram6_checked

def box29715_0_gram0 : Tree 12 := .split 11 0x21303210619443a785b6948673a550a4b891a4702130 2 4 (-109068316513145) box29715_0_gram1 box29715_0_gram4
private theorem box29715_0_gram0_checked : box29715_0_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_0_start = true :=
  Tree.checkToFrom_split_eq box29715_0_gram0_run box29715_0_gram0_left_eq box29715_0_gram0_right_eq box29715_0_gram1_checked box29715_0_gram4_checked

def box29715_0 : CoherenceTree 12 := .box box29715_0_gram0

theorem box29715_0_checked : box29715_0.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box29715_0_gram0)
    box29715_0_start_eq box29715_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
