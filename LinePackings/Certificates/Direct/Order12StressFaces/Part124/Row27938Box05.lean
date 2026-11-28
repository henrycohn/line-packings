module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27938_5_start : Option (Grid 12) := box27938_5_startRows.map Grid.ofRows
private theorem box27938_5_start_eq : (some (angleStart row27938Pattern row27938Cuts (206373934487043, 206743370393976))) = box27938_5_start := by decide +kernel

private def box27938_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_5_start.bind (run row27938Orientation.signs 17 0x94609640923021303210437271327032946021303210213032102160764260422130))).map Grid.toRows)
private def box27938_5_gram0_run0 : Option (Grid 12) := box27938_5_gram0_run0Rows.map Grid.ofRows
private theorem box27938_5_gram0_run0_eq : (box27938_5_start.bind (run row27938Orientation.signs 17 0x94609640923021303210437271327032946021303210213032102160764260422130)) = box27938_5_gram0_run0 := by decide +kernel

private theorem box27938_5_gram0_run : box27938_5_start.bind (run row27938Orientation.signs 17 0x94609640923021303210437271327032946021303210213032102160764260422130) = box27938_5_gram0_run0 :=
  box27938_5_gram0_run0_eq

private def box27938_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_5_gram0_run0 0 0 0 7 (123002644275529) false).map Grid.toRows)
private def box27938_5_gram0_left : Option (Grid 12) := box27938_5_gram0_leftRows.map Grid.ofRows
private theorem box27938_5_gram0_left_eq : splitChild? row27938Orientation.signs box27938_5_gram0_run0 0 0 0 7 (123002644275529) false = box27938_5_gram0_left := by decide +kernel

private def box27938_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_5_gram0_run0 0 0 0 7 (123002644275529) true).map Grid.toRows)
private def box27938_5_gram0_right : Option (Grid 12) := box27938_5_gram0_rightRows.map Grid.ofRows
private theorem box27938_5_gram0_right_eq : splitChild? row27938Orientation.signs box27938_5_gram0_run0 0 0 0 7 (123002644275529) true = box27938_5_gram0_right := by decide +kernel

private def box27938_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_5_gram0_left.bind (run row27938Orientation.signs 4 0x8653631076906120))).map Grid.toRows)
private def box27938_5_gram1_run0 : Option (Grid 12) := box27938_5_gram1_run0Rows.map Grid.ofRows
private theorem box27938_5_gram1_run0_eq : (box27938_5_gram0_left.bind (run row27938Orientation.signs 4 0x8653631076906120)) = box27938_5_gram1_run0 := by decide +kernel

private theorem box27938_5_gram1_run : box27938_5_gram0_left.bind (run row27938Orientation.signs 4 0x8653631076906120) = box27938_5_gram1_run0 :=
  box27938_5_gram1_run0_eq

private def box27938_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_5_gram1_run0 0 0 1 7 (-78644875601861) false).map Grid.toRows)
private def box27938_5_gram1_left : Option (Grid 12) := box27938_5_gram1_leftRows.map Grid.ofRows
private theorem box27938_5_gram1_left_eq : splitChild? row27938Orientation.signs box27938_5_gram1_run0 0 0 1 7 (-78644875601861) false = box27938_5_gram1_left := by decide +kernel

private def box27938_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_5_gram1_run0 0 0 1 7 (-78644875601861) true).map Grid.toRows)
private def box27938_5_gram1_right : Option (Grid 12) := box27938_5_gram1_rightRows.map Grid.ofRows
private theorem box27938_5_gram1_right_eq : splitChild? row27938Orientation.signs box27938_5_gram1_run0 0 0 1 7 (-78644875601861) true = box27938_5_gram1_right := by decide +kernel

private def box27938_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_5_gram1_left.bind (run row27938Orientation.signs 10 0xa176a17461737163765363726371736176317531))).map Grid.toRows)
private def box27938_5_gram2_run0 : Option (Grid 12) := box27938_5_gram2_run0Rows.map Grid.ofRows
private theorem box27938_5_gram2_run0_eq : (box27938_5_gram1_left.bind (run row27938Orientation.signs 10 0xa176a17461737163765363726371736176317531)) = box27938_5_gram2_run0 := by decide +kernel

private theorem box27938_5_gram2_run : box27938_5_gram1_left.bind (run row27938Orientation.signs 10 0xa176a17461737163765363726371736176317531) = box27938_5_gram2_run0 :=
  box27938_5_gram2_run0_eq

def box27938_5_gram2 : Tree 12 := .close 10 0xa176a17461737163765363726371736176317531
private theorem box27938_5_gram2_checked : box27938_5_gram2.checkToFrom row27938Orientation.signs (fun _ => false) box27938_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27938_5_gram2_run (by decide +kernel)

private def box27938_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_5_gram1_right.bind (run row27938Orientation.signs 7 0xa031a381a281a174826486718471))).map Grid.toRows)
private def box27938_5_gram3_run0 : Option (Grid 12) := box27938_5_gram3_run0Rows.map Grid.ofRows
private theorem box27938_5_gram3_run0_eq : (box27938_5_gram1_right.bind (run row27938Orientation.signs 7 0xa031a381a281a174826486718471)) = box27938_5_gram3_run0 := by decide +kernel

private theorem box27938_5_gram3_run : box27938_5_gram1_right.bind (run row27938Orientation.signs 7 0xa031a381a281a174826486718471) = box27938_5_gram3_run0 :=
  box27938_5_gram3_run0_eq

private def box27938_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_5_gram3_run0 0 0 0 7 (81132281216305) false).map Grid.toRows)
private def box27938_5_gram3_left : Option (Grid 12) := box27938_5_gram3_leftRows.map Grid.ofRows
private theorem box27938_5_gram3_left_eq : splitChild? row27938Orientation.signs box27938_5_gram3_run0 0 0 0 7 (81132281216305) false = box27938_5_gram3_left := by decide +kernel

private def box27938_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_5_gram3_run0 0 0 0 7 (81132281216305) true).map Grid.toRows)
private def box27938_5_gram3_right : Option (Grid 12) := box27938_5_gram3_rightRows.map Grid.ofRows
private theorem box27938_5_gram3_right_eq : splitChild? row27938Orientation.signs box27938_5_gram3_run0 0 0 0 7 (81132281216305) true = box27938_5_gram3_right := by decide +kernel

private def box27938_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_5_gram3_left.bind (run row27938Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27938_5_gram4_run0 : Option (Grid 12) := box27938_5_gram4_run0Rows.map Grid.ofRows
private theorem box27938_5_gram4_run0_eq : (box27938_5_gram3_left.bind (run row27938Orientation.signs 2 0x73207310)) = box27938_5_gram4_run0 := by decide +kernel

private theorem box27938_5_gram4_run : box27938_5_gram3_left.bind (run row27938Orientation.signs 2 0x73207310) = box27938_5_gram4_run0 :=
  box27938_5_gram4_run0_eq

def box27938_5_gram4 : Tree 12 := .close 2 0x73207310
private theorem box27938_5_gram4_checked : box27938_5_gram4.checkToFrom row27938Orientation.signs (fun _ => false) box27938_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27938_5_gram4_run (by decide +kernel)

private def box27938_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_5_gram3_right.bind (run row27938Orientation.signs 5 0x9430431040a990a4a072))).map Grid.toRows)
private def box27938_5_gram5_run0 : Option (Grid 12) := box27938_5_gram5_run0Rows.map Grid.ofRows
private theorem box27938_5_gram5_run0_eq : (box27938_5_gram3_right.bind (run row27938Orientation.signs 5 0x9430431040a990a4a072)) = box27938_5_gram5_run0 := by decide +kernel

private theorem box27938_5_gram5_run : box27938_5_gram3_right.bind (run row27938Orientation.signs 5 0x9430431040a990a4a072) = box27938_5_gram5_run0 :=
  box27938_5_gram5_run0_eq

def box27938_5_gram5 : Tree 12 := .close 5 0x9430431040a990a4a072
private theorem box27938_5_gram5_checked : box27938_5_gram5.checkToFrom row27938Orientation.signs (fun _ => false) box27938_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27938_5_gram5_run (by decide +kernel)

def box27938_5_gram3 : Tree 12 := .split 7 0xa031a381a281a174826486718471 0 7 (81132281216305) box27938_5_gram4 box27938_5_gram5
private theorem box27938_5_gram3_checked : box27938_5_gram3.checkToFrom row27938Orientation.signs (fun _ => false) box27938_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27938_5_gram3_run box27938_5_gram3_left_eq box27938_5_gram3_right_eq box27938_5_gram4_checked box27938_5_gram5_checked

def box27938_5_gram1 : Tree 12 := .split 4 0x8653631076906120 1 7 (-78644875601861) box27938_5_gram2 box27938_5_gram3
private theorem box27938_5_gram1_checked : box27938_5_gram1.checkToFrom row27938Orientation.signs (fun _ => false) box27938_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27938_5_gram1_run box27938_5_gram1_left_eq box27938_5_gram1_right_eq box27938_5_gram2_checked box27938_5_gram3_checked

private def box27938_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_5_gram0_right.bind (run row27938Orientation.signs 3 0x865363106120))).map Grid.toRows)
private def box27938_5_gram6_run0 : Option (Grid 12) := box27938_5_gram6_run0Rows.map Grid.ofRows
private theorem box27938_5_gram6_run0_eq : (box27938_5_gram0_right.bind (run row27938Orientation.signs 3 0x865363106120)) = box27938_5_gram6_run0 := by decide +kernel

private theorem box27938_5_gram6_run : box27938_5_gram0_right.bind (run row27938Orientation.signs 3 0x865363106120) = box27938_5_gram6_run0 :=
  box27938_5_gram6_run0_eq

private def box27938_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_5_gram6_run0 0 0 1 7 (-70174883776475) false).map Grid.toRows)
private def box27938_5_gram6_left : Option (Grid 12) := box27938_5_gram6_leftRows.map Grid.ofRows
private theorem box27938_5_gram6_left_eq : splitChild? row27938Orientation.signs box27938_5_gram6_run0 0 0 1 7 (-70174883776475) false = box27938_5_gram6_left := by decide +kernel

private def box27938_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_5_gram6_run0 0 0 1 7 (-70174883776475) true).map Grid.toRows)
private def box27938_5_gram6_right : Option (Grid 12) := box27938_5_gram6_rightRows.map Grid.ofRows
private theorem box27938_5_gram6_right_eq : splitChild? row27938Orientation.signs box27938_5_gram6_run0 0 0 1 7 (-70174883776475) true = box27938_5_gram6_right := by decide +kernel

private def box27938_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_5_gram6_left.bind (run row27938Orientation.signs 8 0x60a9a072a281a0717031732171a4a174))).map Grid.toRows)
private def box27938_5_gram7_run0 : Option (Grid 12) := box27938_5_gram7_run0Rows.map Grid.ofRows
private theorem box27938_5_gram7_run0_eq : (box27938_5_gram6_left.bind (run row27938Orientation.signs 8 0x60a9a072a281a0717031732171a4a174)) = box27938_5_gram7_run0 := by decide +kernel

private theorem box27938_5_gram7_run : box27938_5_gram6_left.bind (run row27938Orientation.signs 8 0x60a9a072a281a0717031732171a4a174) = box27938_5_gram7_run0 :=
  box27938_5_gram7_run0_eq

def box27938_5_gram7 : Tree 12 := .close 8 0x60a9a072a281a0717031732171a4a174
private theorem box27938_5_gram7_checked : box27938_5_gram7.checkToFrom row27938Orientation.signs (fun _ => false) box27938_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27938_5_gram7_run (by decide +kernel)

private def box27938_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_5_gram6_right.bind (run row27938Orientation.signs 6 0x92a69640a2818061a1748671))).map Grid.toRows)
private def box27938_5_gram8_run0 : Option (Grid 12) := box27938_5_gram8_run0Rows.map Grid.ofRows
private theorem box27938_5_gram8_run0_eq : (box27938_5_gram6_right.bind (run row27938Orientation.signs 6 0x92a69640a2818061a1748671)) = box27938_5_gram8_run0 := by decide +kernel

private theorem box27938_5_gram8_run : box27938_5_gram6_right.bind (run row27938Orientation.signs 6 0x92a69640a2818061a1748671) = box27938_5_gram8_run0 :=
  box27938_5_gram8_run0_eq

private def box27938_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_5_gram8_run0 0 0 0 7 (164873007334752) false).map Grid.toRows)
private def box27938_5_gram8_left : Option (Grid 12) := box27938_5_gram8_leftRows.map Grid.ofRows
private theorem box27938_5_gram8_left_eq : splitChild? row27938Orientation.signs box27938_5_gram8_run0 0 0 0 7 (164873007334752) false = box27938_5_gram8_left := by decide +kernel

private def box27938_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_5_gram8_run0 0 0 0 7 (164873007334752) true).map Grid.toRows)
private def box27938_5_gram8_right : Option (Grid 12) := box27938_5_gram8_rightRows.map Grid.ofRows
private theorem box27938_5_gram8_right_eq : splitChild? row27938Orientation.signs box27938_5_gram8_run0 0 0 0 7 (164873007334752) true = box27938_5_gram8_right := by decide +kernel

private def box27938_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_5_gram8_left.bind (run row27938Orientation.signs 2 0x90729270))).map Grid.toRows)
private def box27938_5_gram9_run0 : Option (Grid 12) := box27938_5_gram9_run0Rows.map Grid.ofRows
private theorem box27938_5_gram9_run0_eq : (box27938_5_gram8_left.bind (run row27938Orientation.signs 2 0x90729270)) = box27938_5_gram9_run0 := by decide +kernel

private theorem box27938_5_gram9_run : box27938_5_gram8_left.bind (run row27938Orientation.signs 2 0x90729270) = box27938_5_gram9_run0 :=
  box27938_5_gram9_run0_eq

def box27938_5_gram9 : Tree 12 := .close 2 0x90729270
private theorem box27938_5_gram9_checked : box27938_5_gram9.checkToFrom row27938Orientation.signs (fun _ => false) box27938_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27938_5_gram9_run (by decide +kernel)

private def box27938_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_5_gram8_right.bind (run row27938Orientation.signs 12 0x907292709230321021a792a6a174a2818271827071607620))).map Grid.toRows)
private def box27938_5_gram10_run0 : Option (Grid 12) := box27938_5_gram10_run0Rows.map Grid.ofRows
private theorem box27938_5_gram10_run0_eq : (box27938_5_gram8_right.bind (run row27938Orientation.signs 12 0x907292709230321021a792a6a174a2818271827071607620)) = box27938_5_gram10_run0 := by decide +kernel

private theorem box27938_5_gram10_run : box27938_5_gram8_right.bind (run row27938Orientation.signs 12 0x907292709230321021a792a6a174a2818271827071607620) = box27938_5_gram10_run0 :=
  box27938_5_gram10_run0_eq

def box27938_5_gram10 : Tree 12 := .close 12 0x907292709230321021a792a6a174a2818271827071607620
private theorem box27938_5_gram10_checked : box27938_5_gram10.checkToFrom row27938Orientation.signs (fun _ => false) box27938_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27938_5_gram10_run (by decide +kernel)

def box27938_5_gram8 : Tree 12 := .split 6 0x92a69640a2818061a1748671 0 7 (164873007334752) box27938_5_gram9 box27938_5_gram10
private theorem box27938_5_gram8_checked : box27938_5_gram8.checkToFrom row27938Orientation.signs (fun _ => false) box27938_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27938_5_gram8_run box27938_5_gram8_left_eq box27938_5_gram8_right_eq box27938_5_gram9_checked box27938_5_gram10_checked

def box27938_5_gram6 : Tree 12 := .split 3 0x865363106120 1 7 (-70174883776475) box27938_5_gram7 box27938_5_gram8
private theorem box27938_5_gram6_checked : box27938_5_gram6.checkToFrom row27938Orientation.signs (fun _ => false) box27938_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27938_5_gram6_run box27938_5_gram6_left_eq box27938_5_gram6_right_eq box27938_5_gram7_checked box27938_5_gram8_checked

def box27938_5_gram0 : Tree 12 := .split 17 0x94609640923021303210437271327032946021303210213032102160764260422130 0 7 (123002644275529) box27938_5_gram1 box27938_5_gram6
private theorem box27938_5_gram0_checked : box27938_5_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_5_start = true :=
  Tree.checkToFrom_split_eq box27938_5_gram0_run box27938_5_gram0_left_eq box27938_5_gram0_right_eq box27938_5_gram1_checked box27938_5_gram6_checked

def box27938_5 : CoherenceTree 12 := .box box27938_5_gram0

theorem box27938_5_checked : box27938_5.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27938_5_gram0)
    box27938_5_start_eq box27938_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
