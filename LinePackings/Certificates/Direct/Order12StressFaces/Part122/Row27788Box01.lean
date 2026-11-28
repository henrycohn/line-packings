module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27788_1_start : Option (Grid 12) := box27788_1_startRows.map Grid.ofRows
private theorem box27788_1_start_eq : (some (angleStart row27788Pattern row27788Cuts (204157319045446, 204526754952379))) = box27788_1_start := by decide +kernel

private def box27788_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_1_start.bind (run row27788Orientation.signs 5 0x21303210b18343902130))).map Grid.toRows)
private def box27788_1_gram0_run0 : Option (Grid 12) := box27788_1_gram0_run0Rows.map Grid.ofRows
private theorem box27788_1_gram0_run0_eq : (box27788_1_start.bind (run row27788Orientation.signs 5 0x21303210b18343902130)) = box27788_1_gram0_run0 := by decide +kernel

private theorem box27788_1_gram0_run : box27788_1_start.bind (run row27788Orientation.signs 5 0x21303210b18343902130) = box27788_1_gram0_run0 :=
  box27788_1_gram0_run0_eq

private def box27788_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_1_gram0_run0 0 0 4 8 (-107233361841589) false).map Grid.toRows)
private def box27788_1_gram0_left : Option (Grid 12) := box27788_1_gram0_leftRows.map Grid.ofRows
private theorem box27788_1_gram0_left_eq : splitChild? row27788Orientation.signs box27788_1_gram0_run0 0 0 4 8 (-107233361841589) false = box27788_1_gram0_left := by decide +kernel

private def box27788_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_1_gram0_run0 0 0 4 8 (-107233361841589) true).map Grid.toRows)
private def box27788_1_gram0_right : Option (Grid 12) := box27788_1_gram0_rightRows.map Grid.ofRows
private theorem box27788_1_gram0_right_eq : splitChild? row27788Orientation.signs box27788_1_gram0_run0 0 0 4 8 (-107233361841589) true = box27788_1_gram0_right := by decide +kernel

private def box27788_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_1_gram0_left.bind (run row27788Orientation.signs 31 0x429092b79742429092b7b28182712194213092b79742b281324092b7b19491439742b28143219240213092313240b1944321923021303240b49891434381))).map Grid.toRows)
private def box27788_1_gram1_run0 : Option (Grid 12) := box27788_1_gram1_run0Rows.map Grid.ofRows
private theorem box27788_1_gram1_run0_eq : (box27788_1_gram0_left.bind (run row27788Orientation.signs 31 0x429092b79742429092b7b28182712194213092b79742b281324092b7b19491439742b28143219240213092313240b1944321923021303240b49891434381)) = box27788_1_gram1_run0 := by decide +kernel

private theorem box27788_1_gram1_run : box27788_1_gram0_left.bind (run row27788Orientation.signs 31 0x429092b79742429092b7b28182712194213092b79742b281324092b7b19491439742b28143219240213092313240b1944321923021303240b49891434381) = box27788_1_gram1_run0 :=
  box27788_1_gram1_run0_eq

def box27788_1_gram1 : Tree 12 := .close 31 0x429092b79742429092b7b28182712194213092b79742b281324092b7b19491439742b28143219240213092313240b1944321923021303240b49891434381
private theorem box27788_1_gram1_checked : box27788_1_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box27788_1_gram1_run (by decide +kernel)

private def box27788_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_1_gram0_right.bind (run row27788Orientation.signs 1 0xb487))).map Grid.toRows)
private def box27788_1_gram2_run0 : Option (Grid 12) := box27788_1_gram2_run0Rows.map Grid.ofRows
private theorem box27788_1_gram2_run0_eq : (box27788_1_gram0_right.bind (run row27788Orientation.signs 1 0xb487)) = box27788_1_gram2_run0 := by decide +kernel

private theorem box27788_1_gram2_run : box27788_1_gram0_right.bind (run row27788Orientation.signs 1 0xb487) = box27788_1_gram2_run0 :=
  box27788_1_gram2_run0_eq

private def box27788_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_1_gram2_run0 0 0 3 4 (123017388743602) false).map Grid.toRows)
private def box27788_1_gram2_left : Option (Grid 12) := box27788_1_gram2_leftRows.map Grid.ofRows
private theorem box27788_1_gram2_left_eq : splitChild? row27788Orientation.signs box27788_1_gram2_run0 0 0 3 4 (123017388743602) false = box27788_1_gram2_left := by decide +kernel

private def box27788_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_1_gram2_run0 0 0 3 4 (123017388743602) true).map Grid.toRows)
private def box27788_1_gram2_right : Option (Grid 12) := box27788_1_gram2_rightRows.map Grid.ofRows
private theorem box27788_1_gram2_right_eq : splitChild? row27788Orientation.signs box27788_1_gram2_run0 0 0 3 4 (123017388743602) true = box27788_1_gram2_right := by decide +kernel

private def box27788_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_1_gram2_left.bind (run row27788Orientation.signs 21 0x82718241842142902130321092b7219482749742429092b79742b2818271924092302130b19491433240))).map Grid.toRows)
private def box27788_1_gram3_run0 : Option (Grid 12) := box27788_1_gram3_run0Rows.map Grid.ofRows
private theorem box27788_1_gram3_run0_eq : (box27788_1_gram2_left.bind (run row27788Orientation.signs 21 0x82718241842142902130321092b7219482749742429092b79742b2818271924092302130b19491433240)) = box27788_1_gram3_run0 := by decide +kernel

private theorem box27788_1_gram3_run : box27788_1_gram2_left.bind (run row27788Orientation.signs 21 0x82718241842142902130321092b7219482749742429092b79742b2818271924092302130b19491433240) = box27788_1_gram3_run0 :=
  box27788_1_gram3_run0_eq

def box27788_1_gram3 : Tree 12 := .close 21 0x82718241842142902130321092b7219482749742429092b79742b2818271924092302130b19491433240
private theorem box27788_1_gram3_checked : box27788_1_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27788_1_gram3_run (by decide +kernel)

private theorem box27788_1_gram4_run : box27788_1_gram2_right.bind (run row27788Orientation.signs 0 0x0) = box27788_1_gram2_right :=
  run_from_zero row27788Orientation.signs 0 box27788_1_gram2_right

private def box27788_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_1_gram2_right 0 0 4 8 (-63358466294822) false).map Grid.toRows)
private def box27788_1_gram4_left : Option (Grid 12) := box27788_1_gram4_leftRows.map Grid.ofRows
private theorem box27788_1_gram4_left_eq : splitChild? row27788Orientation.signs box27788_1_gram2_right 0 0 4 8 (-63358466294822) false = box27788_1_gram4_left := by decide +kernel

private def box27788_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_1_gram2_right 0 0 4 8 (-63358466294822) true).map Grid.toRows)
private def box27788_1_gram4_right : Option (Grid 12) := box27788_1_gram4_rightRows.map Grid.ofRows
private theorem box27788_1_gram4_right_eq : splitChild? row27788Orientation.signs box27788_1_gram2_right 0 0 4 8 (-63358466294822) true = box27788_1_gram4_right := by decide +kernel

private def box27788_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_1_gram4_left.bind (run row27788Orientation.signs 22 0x40b9b0727042b28142317031324021308274b173214373424231324021303210b19491402140403191434381))).map Grid.toRows)
private def box27788_1_gram5_run0 : Option (Grid 12) := box27788_1_gram5_run0Rows.map Grid.ofRows
private theorem box27788_1_gram5_run0_eq : (box27788_1_gram4_left.bind (run row27788Orientation.signs 22 0x40b9b0727042b28142317031324021308274b173214373424231324021303210b19491402140403191434381)) = box27788_1_gram5_run0 := by decide +kernel

private theorem box27788_1_gram5_run : box27788_1_gram4_left.bind (run row27788Orientation.signs 22 0x40b9b0727042b28142317031324021308274b173214373424231324021303210b19491402140403191434381) = box27788_1_gram5_run0 :=
  box27788_1_gram5_run0_eq

def box27788_1_gram5 : Tree 12 := .close 22 0x40b9b0727042b28142317031324021308274b173214373424231324021303210b19491402140403191434381
private theorem box27788_1_gram5_checked : box27788_1_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_1_gram5_run (by decide +kernel)

private def box27788_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_1_gram4_right.bind (run row27788Orientation.signs 5 0x43212130321021848274))).map Grid.toRows)
private def box27788_1_gram6_run0 : Option (Grid 12) := box27788_1_gram6_run0Rows.map Grid.ofRows
private theorem box27788_1_gram6_run0_eq : (box27788_1_gram4_right.bind (run row27788Orientation.signs 5 0x43212130321021848274)) = box27788_1_gram6_run0 := by decide +kernel

private theorem box27788_1_gram6_run : box27788_1_gram4_right.bind (run row27788Orientation.signs 5 0x43212130321021848274) = box27788_1_gram6_run0 :=
  box27788_1_gram6_run0_eq

def box27788_1_gram6 : Tree 12 := .close 5 0x43212130321021848274
private theorem box27788_1_gram6_checked : box27788_1_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27788_1_gram6_run (by decide +kernel)

def box27788_1_gram4 : Tree 12 := .split 0 0x0 4 8 (-63358466294822) box27788_1_gram5 box27788_1_gram6
private theorem box27788_1_gram4_checked : box27788_1_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27788_1_gram4_run box27788_1_gram4_left_eq box27788_1_gram4_right_eq box27788_1_gram5_checked box27788_1_gram6_checked

def box27788_1_gram2 : Tree 12 := .split 1 0xb487 3 4 (123017388743602) box27788_1_gram3 box27788_1_gram4
private theorem box27788_1_gram2_checked : box27788_1_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_1_gram2_run box27788_1_gram2_left_eq box27788_1_gram2_right_eq box27788_1_gram3_checked box27788_1_gram4_checked

def box27788_1_gram0 : Tree 12 := .split 5 0x21303210b18343902130 4 8 (-107233361841589) box27788_1_gram1 box27788_1_gram2
private theorem box27788_1_gram0_checked : box27788_1_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_1_start = true :=
  Tree.checkToFrom_split_eq box27788_1_gram0_run box27788_1_gram0_left_eq box27788_1_gram0_right_eq box27788_1_gram1_checked box27788_1_gram2_checked

def box27788_1 : CoherenceTree 12 := .box box27788_1_gram0

theorem box27788_1_checked : box27788_1.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27788_1_gram0)
    box27788_1_start_eq box27788_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
