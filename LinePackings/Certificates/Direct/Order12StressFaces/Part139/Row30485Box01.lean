module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30485_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30485_1_start : Option (Grid 12) := box30485_1_startRows.map Grid.ofRows
private theorem box30485_1_start_eq : (some (angleStart row30485Pattern row30485Cuts (204157319045446, 204526754952379))) = box30485_1_start := by decide +kernel

private def box30485_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_1_start.bind (run row30485Orientation.signs 7 0x769496a7769496a7769496ba7642))).map Grid.toRows)
private def box30485_1_gram0_run0 : Option (Grid 12) := box30485_1_gram0_run0Rows.map Grid.ofRows
private theorem box30485_1_gram0_run0_eq : (box30485_1_start.bind (run row30485Orientation.signs 7 0x769496a7769496a7769496ba7642)) = box30485_1_gram0_run0 := by decide +kernel

private theorem box30485_1_gram0_run : box30485_1_start.bind (run row30485Orientation.signs 7 0x769496a7769496a7769496ba7642) = box30485_1_gram0_run0 :=
  box30485_1_gram0_run0_eq

private def box30485_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_1_gram0_run0 0 0 5 6 (112005162850217) false).map Grid.toRows)
private def box30485_1_gram0_left : Option (Grid 12) := box30485_1_gram0_leftRows.map Grid.ofRows
private theorem box30485_1_gram0_left_eq : splitChild? row30485Orientation.signs box30485_1_gram0_run0 0 0 5 6 (112005162850217) false = box30485_1_gram0_left := by decide +kernel

private def box30485_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_1_gram0_run0 0 0 5 6 (112005162850217) true).map Grid.toRows)
private def box30485_1_gram0_right : Option (Grid 12) := box30485_1_gram0_rightRows.map Grid.ofRows
private theorem box30485_1_gram0_right_eq : splitChild? row30485Orientation.signs box30485_1_gram0_run0 0 0 5 6 (112005162850217) true = box30485_1_gram0_right := by decide +kernel

private def box30485_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_1_gram0_left.bind (run row30485Orientation.signs 6 0x4072b762b265706550625061))).map Grid.toRows)
private def box30485_1_gram1_run0 : Option (Grid 12) := box30485_1_gram1_run0Rows.map Grid.ofRows
private theorem box30485_1_gram1_run0_eq : (box30485_1_gram0_left.bind (run row30485Orientation.signs 6 0x4072b762b265706550625061)) = box30485_1_gram1_run0 := by decide +kernel

private theorem box30485_1_gram1_run : box30485_1_gram0_left.bind (run row30485Orientation.signs 6 0x4072b762b265706550625061) = box30485_1_gram1_run0 :=
  box30485_1_gram1_run0_eq

private def box30485_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_1_gram1_run0 0 0 4 5 (86167150855685) false).map Grid.toRows)
private def box30485_1_gram1_left : Option (Grid 12) := box30485_1_gram1_leftRows.map Grid.ofRows
private theorem box30485_1_gram1_left_eq : splitChild? row30485Orientation.signs box30485_1_gram1_run0 0 0 4 5 (86167150855685) false = box30485_1_gram1_left := by decide +kernel

private def box30485_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_1_gram1_run0 0 0 4 5 (86167150855685) true).map Grid.toRows)
private def box30485_1_gram1_right : Option (Grid 12) := box30485_1_gram1_rightRows.map Grid.ofRows
private theorem box30485_1_gram1_right_eq : splitChild? row30485Orientation.signs box30485_1_gram1_run0 0 0 4 5 (86167150855685) true = box30485_1_gram1_right := by decide +kernel

private def box30485_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_1_gram1_left.bind (run row30485Orientation.signs 1 0x9574))).map Grid.toRows)
private def box30485_1_gram2_run0 : Option (Grid 12) := box30485_1_gram2_run0Rows.map Grid.ofRows
private theorem box30485_1_gram2_run0_eq : (box30485_1_gram1_left.bind (run row30485Orientation.signs 1 0x9574)) = box30485_1_gram2_run0 := by decide +kernel

private theorem box30485_1_gram2_run : box30485_1_gram1_left.bind (run row30485Orientation.signs 1 0x9574) = box30485_1_gram2_run0 :=
  box30485_1_gram2_run0_eq

private def box30485_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_1_gram2_run0 0 0 5 6 (65744366799136) false).map Grid.toRows)
private def box30485_1_gram2_left : Option (Grid 12) := box30485_1_gram2_leftRows.map Grid.ofRows
private theorem box30485_1_gram2_left_eq : splitChild? row30485Orientation.signs box30485_1_gram2_run0 0 0 5 6 (65744366799136) false = box30485_1_gram2_left := by decide +kernel

private def box30485_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_1_gram2_run0 0 0 5 6 (65744366799136) true).map Grid.toRows)
private def box30485_1_gram2_right : Option (Grid 12) := box30485_1_gram2_rightRows.map Grid.ofRows
private theorem box30485_1_gram2_right_eq : splitChild? row30485Orientation.signs box30485_1_gram2_run0 0 0 5 6 (65744366799136) true = box30485_1_gram2_right := by decide +kernel

private def box30485_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_1_gram2_left.bind (run row30485Orientation.signs 2 0x60525061))).map Grid.toRows)
private def box30485_1_gram3_run0 : Option (Grid 12) := box30485_1_gram3_run0Rows.map Grid.ofRows
private theorem box30485_1_gram3_run0_eq : (box30485_1_gram2_left.bind (run row30485Orientation.signs 2 0x60525061)) = box30485_1_gram3_run0 := by decide +kernel

private theorem box30485_1_gram3_run : box30485_1_gram2_left.bind (run row30485Orientation.signs 2 0x60525061) = box30485_1_gram3_run0 :=
  box30485_1_gram3_run0_eq

def box30485_1_gram3 : Tree 12 := .close 2 0x60525061
private theorem box30485_1_gram3_checked : box30485_1_gram3.checkToFrom row30485Orientation.signs (fun _ => false) box30485_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box30485_1_gram3_run (by decide +kernel)

private def box30485_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_1_gram2_right.bind (run row30485Orientation.signs 23 0x4072405154b7b49742b6b475b274b742b7a9b497b794a964b762b4a996b57694a96495b796b5b76295b795b6b265))).map Grid.toRows)
private def box30485_1_gram4_run0 : Option (Grid 12) := box30485_1_gram4_run0Rows.map Grid.ofRows
private theorem box30485_1_gram4_run0_eq : (box30485_1_gram2_right.bind (run row30485Orientation.signs 23 0x4072405154b7b49742b6b475b274b742b7a9b497b794a964b762b4a996b57694a96495b796b5b76295b795b6b265)) = box30485_1_gram4_run0 := by decide +kernel

private theorem box30485_1_gram4_run : box30485_1_gram2_right.bind (run row30485Orientation.signs 23 0x4072405154b7b49742b6b475b274b742b7a9b497b794a964b762b4a996b57694a96495b796b5b76295b795b6b265) = box30485_1_gram4_run0 :=
  box30485_1_gram4_run0_eq

def box30485_1_gram4 : Tree 12 := .close 23 0x4072405154b7b49742b6b475b274b742b7a9b497b794a964b762b4a996b57694a96495b796b5b76295b795b6b265
private theorem box30485_1_gram4_checked : box30485_1_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box30485_1_gram4_run (by decide +kernel)

def box30485_1_gram2 : Tree 12 := .split 1 0x9574 5 6 (65744366799136) box30485_1_gram3 box30485_1_gram4
private theorem box30485_1_gram2_checked : box30485_1_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_1_gram2_run box30485_1_gram2_left_eq box30485_1_gram2_right_eq box30485_1_gram3_checked box30485_1_gram4_checked

private def box30485_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_1_gram1_right.bind (run row30485Orientation.signs 1 0x5041))).map Grid.toRows)
private def box30485_1_gram5_run0 : Option (Grid 12) := box30485_1_gram5_run0Rows.map Grid.ofRows
private theorem box30485_1_gram5_run0_eq : (box30485_1_gram1_right.bind (run row30485Orientation.signs 1 0x5041)) = box30485_1_gram5_run0 := by decide +kernel

private theorem box30485_1_gram5_run : box30485_1_gram1_right.bind (run row30485Orientation.signs 1 0x5041) = box30485_1_gram5_run0 :=
  box30485_1_gram5_run0_eq

def box30485_1_gram5 : Tree 12 := .close 1 0x5041
private theorem box30485_1_gram5_checked : box30485_1_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_1_gram5_run (by decide +kernel)

def box30485_1_gram1 : Tree 12 := .split 6 0x4072b762b265706550625061 4 5 (86167150855685) box30485_1_gram2 box30485_1_gram5
private theorem box30485_1_gram1_checked : box30485_1_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_1_gram1_run box30485_1_gram1_left_eq box30485_1_gram1_right_eq box30485_1_gram2_checked box30485_1_gram5_checked

private def box30485_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_1_gram0_right.bind (run row30485Orientation.signs 4 0x756295b665a45461))).map Grid.toRows)
private def box30485_1_gram6_run0 : Option (Grid 12) := box30485_1_gram6_run0Rows.map Grid.ofRows
private theorem box30485_1_gram6_run0_eq : (box30485_1_gram0_right.bind (run row30485Orientation.signs 4 0x756295b665a45461)) = box30485_1_gram6_run0 := by decide +kernel

private theorem box30485_1_gram6_run : box30485_1_gram0_right.bind (run row30485Orientation.signs 4 0x756295b665a45461) = box30485_1_gram6_run0 :=
  box30485_1_gram6_run0_eq

private def box30485_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_1_gram6_run0 0 0 4 5 (76606091294552) false).map Grid.toRows)
private def box30485_1_gram6_left : Option (Grid 12) := box30485_1_gram6_leftRows.map Grid.ofRows
private theorem box30485_1_gram6_left_eq : splitChild? row30485Orientation.signs box30485_1_gram6_run0 0 0 4 5 (76606091294552) false = box30485_1_gram6_left := by decide +kernel

private def box30485_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_1_gram6_run0 0 0 4 5 (76606091294552) true).map Grid.toRows)
private def box30485_1_gram6_right : Option (Grid 12) := box30485_1_gram6_rightRows.map Grid.ofRows
private theorem box30485_1_gram6_right_eq : splitChild? row30485Orientation.signs box30485_1_gram6_run0 0 0 4 5 (76606091294552) true = box30485_1_gram6_right := by decide +kernel

private def box30485_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_1_gram6_left.bind (run row30485Orientation.signs 16 0x62b5b295b2659265957492749254756265b976a9549795b692b696b565a49574))).map Grid.toRows)
private def box30485_1_gram7_run0 : Option (Grid 12) := box30485_1_gram7_run0Rows.map Grid.ofRows
private theorem box30485_1_gram7_run0_eq : (box30485_1_gram6_left.bind (run row30485Orientation.signs 16 0x62b5b295b2659265957492749254756265b976a9549795b692b696b565a49574)) = box30485_1_gram7_run0 := by decide +kernel

private theorem box30485_1_gram7_run : box30485_1_gram6_left.bind (run row30485Orientation.signs 16 0x62b5b295b2659265957492749254756265b976a9549795b692b696b565a49574) = box30485_1_gram7_run0 :=
  box30485_1_gram7_run0_eq

def box30485_1_gram7 : Tree 12 := .close 16 0x62b5b295b2659265957492749254756265b976a9549795b692b696b565a49574
private theorem box30485_1_gram7_checked : box30485_1_gram7.checkToFrom row30485Orientation.signs (fun _ => false) box30485_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box30485_1_gram7_run (by decide +kernel)

private def box30485_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_1_gram6_right.bind (run row30485Orientation.signs 7 0xb2a9a29792b6b26565a492749254))).map Grid.toRows)
private def box30485_1_gram8_run0 : Option (Grid 12) := box30485_1_gram8_run0Rows.map Grid.ofRows
private theorem box30485_1_gram8_run0_eq : (box30485_1_gram6_right.bind (run row30485Orientation.signs 7 0xb2a9a29792b6b26565a492749254)) = box30485_1_gram8_run0 := by decide +kernel

private theorem box30485_1_gram8_run : box30485_1_gram6_right.bind (run row30485Orientation.signs 7 0xb2a9a29792b6b26565a492749254) = box30485_1_gram8_run0 :=
  box30485_1_gram8_run0_eq

def box30485_1_gram8 : Tree 12 := .close 7 0xb2a9a29792b6b26565a492749254
private theorem box30485_1_gram8_checked : box30485_1_gram8.checkToFrom row30485Orientation.signs (fun _ => false) box30485_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box30485_1_gram8_run (by decide +kernel)

def box30485_1_gram6 : Tree 12 := .split 4 0x756295b665a45461 4 5 (76606091294552) box30485_1_gram7 box30485_1_gram8
private theorem box30485_1_gram6_checked : box30485_1_gram6.checkToFrom row30485Orientation.signs (fun _ => false) box30485_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_1_gram6_run box30485_1_gram6_left_eq box30485_1_gram6_right_eq box30485_1_gram7_checked box30485_1_gram8_checked

def box30485_1_gram0 : Tree 12 := .split 7 0x769496a7769496a7769496ba7642 5 6 (112005162850217) box30485_1_gram1 box30485_1_gram6
private theorem box30485_1_gram0_checked : box30485_1_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_1_start = true :=
  Tree.checkToFrom_split_eq box30485_1_gram0_run box30485_1_gram0_left_eq box30485_1_gram0_right_eq box30485_1_gram1_checked box30485_1_gram6_checked

def box30485_1 : CoherenceTree 12 := .box box30485_1_gram0

theorem box30485_1_checked : box30485_1.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30485_1_gram0)
    box30485_1_start_eq box30485_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
