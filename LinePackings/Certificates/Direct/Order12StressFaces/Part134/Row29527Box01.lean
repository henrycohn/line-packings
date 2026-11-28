module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29527 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29527_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29527Pattern row29527Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box29527_1_start : Option (Grid 12) := box29527_1_startRows.map Grid.ofRows
private theorem box29527_1_start_eq : (some (angleStart row29527Pattern row29527Cuts (205265626766245, 205635062673177))) = box29527_1_start := by decide +kernel

private def box29527_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_1_start.bind (run row29527Orientation.signs 9 0x2130b497329784a69473b791734071407310))).map Grid.toRows)
private def box29527_1_gram0_run0 : Option (Grid 12) := box29527_1_gram0_run0Rows.map Grid.ofRows
private theorem box29527_1_gram0_run0_eq : (box29527_1_start.bind (run row29527Orientation.signs 9 0x2130b497329784a69473b791734071407310)) = box29527_1_gram0_run0 := by decide +kernel

private theorem box29527_1_gram0_run : box29527_1_start.bind (run row29527Orientation.signs 9 0x2130b497329784a69473b791734071407310) = box29527_1_gram0_run0 :=
  box29527_1_gram0_run0_eq

private def box29527_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_1_gram0_run0 0 0 2 4 (-105180325794187) false).map Grid.toRows)
private def box29527_1_gram0_left : Option (Grid 12) := box29527_1_gram0_leftRows.map Grid.ofRows
private theorem box29527_1_gram0_left_eq : splitChild? row29527Orientation.signs box29527_1_gram0_run0 0 0 2 4 (-105180325794187) false = box29527_1_gram0_left := by decide +kernel

private def box29527_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_1_gram0_run0 0 0 2 4 (-105180325794187) true).map Grid.toRows)
private def box29527_1_gram0_right : Option (Grid 12) := box29527_1_gram0_rightRows.map Grid.ofRows
private theorem box29527_1_gram0_right_eq : splitChild? row29527Orientation.signs box29527_1_gram0_run0 0 0 2 4 (-105180325794187) true = box29527_1_gram0_right := by decide +kernel

private def box29527_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_1_gram0_left.bind (run row29527Orientation.signs 2 0xb2912140))).map Grid.toRows)
private def box29527_1_gram1_run0 : Option (Grid 12) := box29527_1_gram1_run0Rows.map Grid.ofRows
private theorem box29527_1_gram1_run0_eq : (box29527_1_gram0_left.bind (run row29527Orientation.signs 2 0xb2912140)) = box29527_1_gram1_run0 := by decide +kernel

private theorem box29527_1_gram1_run : box29527_1_gram0_left.bind (run row29527Orientation.signs 2 0xb2912140) = box29527_1_gram1_run0 :=
  box29527_1_gram1_run0_eq

private def box29527_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_1_gram1_run0 0 0 2 4 (-145446887754427) false).map Grid.toRows)
private def box29527_1_gram1_left : Option (Grid 12) := box29527_1_gram1_leftRows.map Grid.ofRows
private theorem box29527_1_gram1_left_eq : splitChild? row29527Orientation.signs box29527_1_gram1_run0 0 0 2 4 (-145446887754427) false = box29527_1_gram1_left := by decide +kernel

private def box29527_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_1_gram1_run0 0 0 2 4 (-145446887754427) true).map Grid.toRows)
private def box29527_1_gram1_right : Option (Grid 12) := box29527_1_gram1_rightRows.map Grid.ofRows
private theorem box29527_1_gram1_right_eq : splitChild? row29527Orientation.signs box29527_1_gram1_run0 0 0 2 4 (-145446887754427) true = box29527_1_gram1_right := by decide +kernel

private def box29527_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_1_gram1_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_1_gram2_run0 : Option (Grid 12) := box29527_1_gram2_run0Rows.map Grid.ofRows
private theorem box29527_1_gram2_run0_eq : (box29527_1_gram1_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_1_gram2_run0 := by decide +kernel

private theorem box29527_1_gram2_run : box29527_1_gram1_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_1_gram2_run0 :=
  box29527_1_gram2_run0_eq

def box29527_1_gram2 : Tree 12 := .close 1 0x4120
private theorem box29527_1_gram2_checked : box29527_1_gram2.checkToFrom row29527Orientation.signs (fun _ => false) box29527_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box29527_1_gram2_run (by decide +kernel)

private def box29527_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_1_gram1_right.bind (run row29527Orientation.signs 22 0xb074b043b392b482b472b2818170813081b7b37483748064b4828742b0418140b29884a632748064b4826472))).map Grid.toRows)
private def box29527_1_gram3_run0 : Option (Grid 12) := box29527_1_gram3_run0Rows.map Grid.ofRows
private theorem box29527_1_gram3_run0_eq : (box29527_1_gram1_right.bind (run row29527Orientation.signs 22 0xb074b043b392b482b472b2818170813081b7b37483748064b4828742b0418140b29884a632748064b4826472)) = box29527_1_gram3_run0 := by decide +kernel

private theorem box29527_1_gram3_run : box29527_1_gram1_right.bind (run row29527Orientation.signs 22 0xb074b043b392b482b472b2818170813081b7b37483748064b4828742b0418140b29884a632748064b4826472) = box29527_1_gram3_run0 :=
  box29527_1_gram3_run0_eq

def box29527_1_gram3 : Tree 12 := .close 22 0xb074b043b392b482b472b2818170813081b7b37483748064b4828742b0418140b29884a632748064b4826472
private theorem box29527_1_gram3_checked : box29527_1_gram3.checkToFrom row29527Orientation.signs (fun _ => false) box29527_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box29527_1_gram3_run (by decide +kernel)

def box29527_1_gram1 : Tree 12 := .split 2 0xb2912140 2 4 (-145446887754427) box29527_1_gram2 box29527_1_gram3
private theorem box29527_1_gram1_checked : box29527_1_gram1.checkToFrom row29527Orientation.signs (fun _ => false) box29527_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box29527_1_gram1_run box29527_1_gram1_left_eq box29527_1_gram1_right_eq box29527_1_gram2_checked box29527_1_gram3_checked

private theorem box29527_1_gram4_run : box29527_1_gram0_right.bind (run row29527Orientation.signs 0 0x0) = box29527_1_gram0_right :=
  run_from_zero row29527Orientation.signs 0 box29527_1_gram0_right

private def box29527_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_1_gram0_right 0 0 2 4 (-64913763833948) false).map Grid.toRows)
private def box29527_1_gram4_left : Option (Grid 12) := box29527_1_gram4_leftRows.map Grid.ofRows
private theorem box29527_1_gram4_left_eq : splitChild? row29527Orientation.signs box29527_1_gram0_right 0 0 2 4 (-64913763833948) false = box29527_1_gram4_left := by decide +kernel

private def box29527_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_1_gram0_right 0 0 2 4 (-64913763833948) true).map Grid.toRows)
private def box29527_1_gram4_right : Option (Grid 12) := box29527_1_gram4_rightRows.map Grid.ofRows
private theorem box29527_1_gram4_right_eq : splitChild? row29527Orientation.signs box29527_1_gram0_right 0 0 2 4 (-64913763833948) true = box29527_1_gram4_right := by decide +kernel

private def box29527_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_1_gram4_left.bind (run row29527Orientation.signs 6 0x8240842084a6806464726042))).map Grid.toRows)
private def box29527_1_gram5_run0 : Option (Grid 12) := box29527_1_gram5_run0Rows.map Grid.ofRows
private theorem box29527_1_gram5_run0_eq : (box29527_1_gram4_left.bind (run row29527Orientation.signs 6 0x8240842084a6806464726042)) = box29527_1_gram5_run0 := by decide +kernel

private theorem box29527_1_gram5_run : box29527_1_gram4_left.bind (run row29527Orientation.signs 6 0x8240842084a6806464726042) = box29527_1_gram5_run0 :=
  box29527_1_gram5_run0_eq

def box29527_1_gram5 : Tree 12 := .close 6 0x8240842084a6806464726042
private theorem box29527_1_gram5_checked : box29527_1_gram5.checkToFrom row29527Orientation.signs (fun _ => false) box29527_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box29527_1_gram5_run (by decide +kernel)

private def box29527_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_1_gram4_right.bind (run row29527Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box29527_1_gram6_run0 : Option (Grid 12) := box29527_1_gram6_run0Rows.map Grid.ofRows
private theorem box29527_1_gram6_run0_eq : (box29527_1_gram4_right.bind (run row29527Orientation.signs 3 0x432132402140)) = box29527_1_gram6_run0 := by decide +kernel

private theorem box29527_1_gram6_run : box29527_1_gram4_right.bind (run row29527Orientation.signs 3 0x432132402140) = box29527_1_gram6_run0 :=
  box29527_1_gram6_run0_eq

def box29527_1_gram6 : Tree 12 := .close 3 0x432132402140
private theorem box29527_1_gram6_checked : box29527_1_gram6.checkToFrom row29527Orientation.signs (fun _ => false) box29527_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box29527_1_gram6_run (by decide +kernel)

def box29527_1_gram4 : Tree 12 := .split 0 0x0 2 4 (-64913763833948) box29527_1_gram5 box29527_1_gram6
private theorem box29527_1_gram4_checked : box29527_1_gram4.checkToFrom row29527Orientation.signs (fun _ => false) box29527_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box29527_1_gram4_run box29527_1_gram4_left_eq box29527_1_gram4_right_eq box29527_1_gram5_checked box29527_1_gram6_checked

def box29527_1_gram0 : Tree 12 := .split 9 0x2130b497329784a69473b791734071407310 2 4 (-105180325794187) box29527_1_gram1 box29527_1_gram4
private theorem box29527_1_gram0_checked : box29527_1_gram0.checkToFrom row29527Orientation.signs (fun _ => false) box29527_1_start = true :=
  Tree.checkToFrom_split_eq box29527_1_gram0_run box29527_1_gram0_left_eq box29527_1_gram0_right_eq box29527_1_gram1_checked box29527_1_gram4_checked

def box29527_1 : CoherenceTree 12 := .box box29527_1_gram0

theorem box29527_1_checked : box29527_1.withAngles row29527Pattern row29527Orientation.signs row29527Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29527Pattern) (s := row29527Orientation.signs) (cuts := row29527Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box29527_1_gram0)
    box29527_1_start_eq box29527_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
