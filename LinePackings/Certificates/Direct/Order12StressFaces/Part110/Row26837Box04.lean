module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26837 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26837_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26837Pattern row26837Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box26837_4_start : Option (Grid 12) := box26837_4_startRows.map Grid.ofRows
private theorem box26837_4_start_eq : (some (angleStart row26837Pattern row26837Cuts (205635062673177, 206004498580110))) = box26837_4_start := by decide +kernel

private def box26837_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_4_start.bind (run row26837Orientation.signs 20 0x92538230321021303210213032105041213032105491903121309154b08390438043549180418531))).map Grid.toRows)
private def box26837_4_gram0_run0 : Option (Grid 12) := box26837_4_gram0_run0Rows.map Grid.ofRows
private theorem box26837_4_gram0_run0_eq : (box26837_4_start.bind (run row26837Orientation.signs 20 0x92538230321021303210213032105041213032105491903121309154b08390438043549180418531)) = box26837_4_gram0_run0 := by decide +kernel

private theorem box26837_4_gram0_run : box26837_4_start.bind (run row26837Orientation.signs 20 0x92538230321021303210213032105041213032105491903121309154b08390438043549180418531) = box26837_4_gram0_run0 :=
  box26837_4_gram0_run0_eq

private def box26837_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_4_gram0_run0 0 0 0 6 (112494026408898) false).map Grid.toRows)
private def box26837_4_gram0_left : Option (Grid 12) := box26837_4_gram0_leftRows.map Grid.ofRows
private theorem box26837_4_gram0_left_eq : splitChild? row26837Orientation.signs box26837_4_gram0_run0 0 0 0 6 (112494026408898) false = box26837_4_gram0_left := by decide +kernel

private def box26837_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_4_gram0_run0 0 0 0 6 (112494026408898) true).map Grid.toRows)
private def box26837_4_gram0_right : Option (Grid 12) := box26837_4_gram0_rightRows.map Grid.ofRows
private theorem box26837_4_gram0_right_eq : splitChild? row26837Orientation.signs box26837_4_gram0_run0 0 0 0 6 (112494026408898) true = box26837_4_gram0_right := by decide +kernel

private def box26837_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_4_gram0_left.bind (run row26837Orientation.signs 14 0x9053906250815061618060b885b6b593b083b384b4808610b0626140))).map Grid.toRows)
private def box26837_4_gram1_run0 : Option (Grid 12) := box26837_4_gram1_run0Rows.map Grid.ofRows
private theorem box26837_4_gram1_run0_eq : (box26837_4_gram0_left.bind (run row26837Orientation.signs 14 0x9053906250815061618060b885b6b593b083b384b4808610b0626140)) = box26837_4_gram1_run0 := by decide +kernel

private theorem box26837_4_gram1_run : box26837_4_gram0_left.bind (run row26837Orientation.signs 14 0x9053906250815061618060b885b6b593b083b384b4808610b0626140) = box26837_4_gram1_run0 :=
  box26837_4_gram1_run0_eq

def box26837_4_gram1 : Tree 12 := .close 14 0x9053906250815061618060b885b6b593b083b384b4808610b0626140
private theorem box26837_4_gram1_checked : box26837_4_gram1.checkToFrom row26837Orientation.signs (fun _ => false) box26837_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box26837_4_gram1_run (by decide +kernel)

private theorem box26837_4_gram2_run : box26837_4_gram0_right.bind (run row26837Orientation.signs 0 0x0) = box26837_4_gram0_right :=
  run_from_zero row26837Orientation.signs 0 box26837_4_gram0_right

private def box26837_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_4_gram0_right 0 0 4 6 (-112494026408898) false).map Grid.toRows)
private def box26837_4_gram2_left : Option (Grid 12) := box26837_4_gram2_leftRows.map Grid.ofRows
private theorem box26837_4_gram2_left_eq : splitChild? row26837Orientation.signs box26837_4_gram0_right 0 0 4 6 (-112494026408898) false = box26837_4_gram2_left := by decide +kernel

private def box26837_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_4_gram0_right 0 0 4 6 (-112494026408898) true).map Grid.toRows)
private def box26837_4_gram2_right : Option (Grid 12) := box26837_4_gram2_rightRows.map Grid.ofRows
private theorem box26837_4_gram2_right_eq : splitChild? row26837Orientation.signs box26837_4_gram0_right 0 0 4 6 (-112494026408898) true = box26837_4_gram2_right := by decide +kernel

private theorem box26837_4_gram3_run : box26837_4_gram2_left.bind (run row26837Orientation.signs 0 0x0) = box26837_4_gram2_left :=
  run_from_zero row26837Orientation.signs 0 box26837_4_gram2_left

private def box26837_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_4_gram2_left 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box26837_4_gram3_left : Option (Grid 12) := box26837_4_gram3_leftRows.map Grid.ofRows
private theorem box26837_4_gram3_left_eq : splitChild? row26837Orientation.signs box26837_4_gram2_left 0 0 0 6 (159249262494504) false = box26837_4_gram3_left := by decide +kernel

private def box26837_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_4_gram2_left 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box26837_4_gram3_right : Option (Grid 12) := box26837_4_gram3_rightRows.map Grid.ofRows
private theorem box26837_4_gram3_right_eq : splitChild? row26837Orientation.signs box26837_4_gram2_left 0 0 0 6 (159249262494504) true = box26837_4_gram3_right := by decide +kernel

private def box26837_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_4_gram3_left.bind (run row26837Orientation.signs 7 0x9580984095408510541050939062))).map Grid.toRows)
private def box26837_4_gram4_run0 : Option (Grid 12) := box26837_4_gram4_run0Rows.map Grid.ofRows
private theorem box26837_4_gram4_run0_eq : (box26837_4_gram3_left.bind (run row26837Orientation.signs 7 0x9580984095408510541050939062)) = box26837_4_gram4_run0 := by decide +kernel

private theorem box26837_4_gram4_run : box26837_4_gram3_left.bind (run row26837Orientation.signs 7 0x9580984095408510541050939062) = box26837_4_gram4_run0 :=
  box26837_4_gram4_run0_eq

def box26837_4_gram4 : Tree 12 := .close 7 0x9580984095408510541050939062
private theorem box26837_4_gram4_checked : box26837_4_gram4.checkToFrom row26837Orientation.signs (fun _ => false) box26837_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box26837_4_gram4_run (by decide +kernel)

private def box26837_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_4_gram3_right.bind (run row26837Orientation.signs 23 0x98b6b98585948654b5a2954198409140851050989081984191809840851090629253526032105064216061406120))).map Grid.toRows)
private def box26837_4_gram5_run0 : Option (Grid 12) := box26837_4_gram5_run0Rows.map Grid.ofRows
private theorem box26837_4_gram5_run0_eq : (box26837_4_gram3_right.bind (run row26837Orientation.signs 23 0x98b6b98585948654b5a2954198409140851050989081984191809840851090629253526032105064216061406120)) = box26837_4_gram5_run0 := by decide +kernel

private theorem box26837_4_gram5_run : box26837_4_gram3_right.bind (run row26837Orientation.signs 23 0x98b6b98585948654b5a2954198409140851050989081984191809840851090629253526032105064216061406120) = box26837_4_gram5_run0 :=
  box26837_4_gram5_run0_eq

def box26837_4_gram5 : Tree 12 := .close 23 0x98b6b98585948654b5a2954198409140851050989081984191809840851090629253526032105064216061406120
private theorem box26837_4_gram5_checked : box26837_4_gram5.checkToFrom row26837Orientation.signs (fun _ => false) box26837_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box26837_4_gram5_run (by decide +kernel)

def box26837_4_gram3 : Tree 12 := .split 0 0x0 0 6 (159249262494504) box26837_4_gram4 box26837_4_gram5
private theorem box26837_4_gram3_checked : box26837_4_gram3.checkToFrom row26837Orientation.signs (fun _ => false) box26837_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box26837_4_gram3_run box26837_4_gram3_left_eq box26837_4_gram3_right_eq box26837_4_gram4_checked box26837_4_gram5_checked

private theorem box26837_4_gram6_run : box26837_4_gram2_right.bind (run row26837Orientation.signs 0 0x0) = box26837_4_gram2_right :=
  run_from_zero row26837Orientation.signs 0 box26837_4_gram2_right

private def box26837_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_4_gram2_right 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box26837_4_gram6_left : Option (Grid 12) := box26837_4_gram6_leftRows.map Grid.ofRows
private theorem box26837_4_gram6_left_eq : splitChild? row26837Orientation.signs box26837_4_gram2_right 0 0 0 6 (159249262494504) false = box26837_4_gram6_left := by decide +kernel

private def box26837_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_4_gram2_right 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box26837_4_gram6_right : Option (Grid 12) := box26837_4_gram6_rightRows.map Grid.ofRows
private theorem box26837_4_gram6_right_eq : splitChild? row26837Orientation.signs box26837_4_gram2_right 0 0 0 6 (159249262494504) true = box26837_4_gram6_right := by decide +kernel

private def box26837_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_4_gram6_left.bind (run row26837Orientation.signs 7 0x9540541090849864509390628640))).map Grid.toRows)
private def box26837_4_gram7_run0 : Option (Grid 12) := box26837_4_gram7_run0Rows.map Grid.ofRows
private theorem box26837_4_gram7_run0_eq : (box26837_4_gram6_left.bind (run row26837Orientation.signs 7 0x9540541090849864509390628640)) = box26837_4_gram7_run0 := by decide +kernel

private theorem box26837_4_gram7_run : box26837_4_gram6_left.bind (run row26837Orientation.signs 7 0x9540541090849864509390628640) = box26837_4_gram7_run0 :=
  box26837_4_gram7_run0_eq

def box26837_4_gram7 : Tree 12 := .close 7 0x9540541090849864509390628640
private theorem box26837_4_gram7_checked : box26837_4_gram7.checkToFrom row26837Orientation.signs (fun _ => false) box26837_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box26837_4_gram7_run (by decide +kernel)

private def box26837_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_4_gram6_right.bind (run row26837Orientation.signs 32 0xb986b985869485949854b593b953b3828291328195412180984091408620851054105098829686948594985492535481908191805260984085105093906290319154925354815260851050939062925352605093906292535260))).map Grid.toRows)
private def box26837_4_gram8_run0 : Option (Grid 12) := box26837_4_gram8_run0Rows.map Grid.ofRows
private theorem box26837_4_gram8_run0_eq : (box26837_4_gram6_right.bind (run row26837Orientation.signs 32 0xb986b985869485949854b593b953b3828291328195412180984091408620851054105098829686948594985492535481908191805260984085105093906290319154925354815260851050939062925352605093906292535260)) = box26837_4_gram8_run0 := by decide +kernel

private def box26837_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_4_gram8_run0.bind (run row26837Orientation.signs 13 0xb986b985869485949854b593b953b38282913281954121809840))).map Grid.toRows)
private def box26837_4_gram8_run32 : Option (Grid 12) := box26837_4_gram8_run32Rows.map Grid.ofRows
private theorem box26837_4_gram8_run32_eq : (box26837_4_gram8_run0.bind (run row26837Orientation.signs 13 0xb986b985869485949854b593b953b38282913281954121809840)) = box26837_4_gram8_run32 := by decide +kernel

private theorem box26837_4_gram8_run : box26837_4_gram6_right.bind (run row26837Orientation.signs 45 0xb986b985869485949854b593b953b3828291328195412180984091408620851054105098829686948594985492535481908191805260984085105093906290319154925354815260851050939062925352605093906292535260) = box26837_4_gram8_run32 :=
  run_from_eq row26837Orientation.signs 32 13 0xb986b985869485949854b593b953b3828291328195412180984091408620851054105098829686948594985492535481908191805260984085105093906290319154925354815260851050939062925352605093906292535260 box26837_4_gram8_run0_eq (box26837_4_gram8_run32_eq)

def box26837_4_gram8 : Tree 12 := .close 45 0xb986b985869485949854b593b953b3828291328195412180984091408620851054105098829686948594985492535481908191805260984085105093906290319154925354815260851050939062925352605093906292535260
private theorem box26837_4_gram8_checked : box26837_4_gram8.checkToFrom row26837Orientation.signs (fun _ => false) box26837_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box26837_4_gram8_run (by decide +kernel)

def box26837_4_gram6 : Tree 12 := .split 0 0x0 0 6 (159249262494504) box26837_4_gram7 box26837_4_gram8
private theorem box26837_4_gram6_checked : box26837_4_gram6.checkToFrom row26837Orientation.signs (fun _ => false) box26837_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box26837_4_gram6_run box26837_4_gram6_left_eq box26837_4_gram6_right_eq box26837_4_gram7_checked box26837_4_gram8_checked

def box26837_4_gram2 : Tree 12 := .split 0 0x0 4 6 (-112494026408898) box26837_4_gram3 box26837_4_gram6
private theorem box26837_4_gram2_checked : box26837_4_gram2.checkToFrom row26837Orientation.signs (fun _ => false) box26837_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box26837_4_gram2_run box26837_4_gram2_left_eq box26837_4_gram2_right_eq box26837_4_gram3_checked box26837_4_gram6_checked

def box26837_4_gram0 : Tree 12 := .split 20 0x92538230321021303210213032105041213032105491903121309154b08390438043549180418531 0 6 (112494026408898) box26837_4_gram1 box26837_4_gram2
private theorem box26837_4_gram0_checked : box26837_4_gram0.checkToFrom row26837Orientation.signs (fun _ => false) box26837_4_start = true :=
  Tree.checkToFrom_split_eq box26837_4_gram0_run box26837_4_gram0_left_eq box26837_4_gram0_right_eq box26837_4_gram1_checked box26837_4_gram2_checked

def box26837_4 : CoherenceTree 12 := .box box26837_4_gram0

theorem box26837_4_checked : box26837_4.withAngles row26837Pattern row26837Orientation.signs row26837Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26837Pattern) (s := row26837Orientation.signs) (cuts := row26837Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box26837_4_gram0)
    box26837_4_start_eq box26837_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
