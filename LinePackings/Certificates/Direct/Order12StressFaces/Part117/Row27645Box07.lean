module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27645 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27645_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27645Pattern row27645Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27645_7_start : Option (Grid 12) := box27645_7_startRows.map Grid.ofRows
private theorem box27645_7_start_eq : (some (angleStart row27645Pattern row27645Cuts (208959985835573, 209329421742506))) = box27645_7_start := by decide +kernel

private def box27645_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_7_start.bind (run row27645Orientation.signs 2 0x43902160))).map Grid.toRows)
private def box27645_7_gram0_run0 : Option (Grid 12) := box27645_7_gram0_run0Rows.map Grid.ofRows
private theorem box27645_7_gram0_run0_eq : (box27645_7_start.bind (run row27645Orientation.signs 2 0x43902160)) = box27645_7_gram0_run0 := by decide +kernel

private theorem box27645_7_gram0_run : box27645_7_start.bind (run row27645Orientation.signs 2 0x43902160) = box27645_7_gram0_run0 :=
  box27645_7_gram0_run0_eq

private def box27645_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_7_gram0_run0 0 0 3 4 (133202044065256) false).map Grid.toRows)
private def box27645_7_gram0_left : Option (Grid 12) := box27645_7_gram0_leftRows.map Grid.ofRows
private theorem box27645_7_gram0_left_eq : splitChild? row27645Orientation.signs box27645_7_gram0_run0 0 0 3 4 (133202044065256) false = box27645_7_gram0_left := by decide +kernel

private def box27645_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_7_gram0_run0 0 0 3 4 (133202044065256) true).map Grid.toRows)
private def box27645_7_gram0_right : Option (Grid 12) := box27645_7_gram0_rightRows.map Grid.ofRows
private theorem box27645_7_gram0_right_eq : splitChild? row27645Orientation.signs box27645_7_gram0_run0 0 0 3 4 (133202044065256) true = box27645_7_gram0_right := by decide +kernel

private def box27645_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_7_gram0_left.bind (run row27645Orientation.signs 9 0x218082303210218082303210218082908043))).map Grid.toRows)
private def box27645_7_gram1_run0 : Option (Grid 12) := box27645_7_gram1_run0Rows.map Grid.ofRows
private theorem box27645_7_gram1_run0_eq : (box27645_7_gram0_left.bind (run row27645Orientation.signs 9 0x218082303210218082303210218082908043)) = box27645_7_gram1_run0 := by decide +kernel

private theorem box27645_7_gram1_run : box27645_7_gram0_left.bind (run row27645Orientation.signs 9 0x218082303210218082303210218082908043) = box27645_7_gram1_run0 :=
  box27645_7_gram1_run0_eq

private def box27645_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_7_gram1_run0 0 0 3 4 (95138355226631) false).map Grid.toRows)
private def box27645_7_gram1_left : Option (Grid 12) := box27645_7_gram1_leftRows.map Grid.ofRows
private theorem box27645_7_gram1_left_eq : splitChild? row27645Orientation.signs box27645_7_gram1_run0 0 0 3 4 (95138355226631) false = box27645_7_gram1_left := by decide +kernel

private def box27645_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_7_gram1_run0 0 0 3 4 (95138355226631) true).map Grid.toRows)
private def box27645_7_gram1_right : Option (Grid 12) := box27645_7_gram1_rightRows.map Grid.ofRows
private theorem box27645_7_gram1_right_eq : splitChild? row27645Orientation.signs box27645_7_gram1_run0 0 0 3 4 (95138355226631) true = box27645_7_gram1_right := by decide +kernel

private def box27645_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_7_gram1_left.bind (run row27645Orientation.signs 3 0x843181208043))).map Grid.toRows)
private def box27645_7_gram2_run0 : Option (Grid 12) := box27645_7_gram2_run0Rows.map Grid.ofRows
private theorem box27645_7_gram2_run0_eq : (box27645_7_gram1_left.bind (run row27645Orientation.signs 3 0x843181208043)) = box27645_7_gram2_run0 := by decide +kernel

private theorem box27645_7_gram2_run : box27645_7_gram1_left.bind (run row27645Orientation.signs 3 0x843181208043) = box27645_7_gram2_run0 :=
  box27645_7_gram2_run0_eq

def box27645_7_gram2 : Tree 12 := .close 3 0x843181208043
private theorem box27645_7_gram2_checked : box27645_7_gram2.checkToFrom row27645Orientation.signs (fun _ => false) box27645_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27645_7_gram2_run (by decide +kernel)

private def box27645_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_7_gram1_right.bind (run row27645Orientation.signs 26 0x41939163913261323261632121303210326121303210916432612180823061203210639460948193914380434031218082303210))).map Grid.toRows)
private def box27645_7_gram3_run0 : Option (Grid 12) := box27645_7_gram3_run0Rows.map Grid.ofRows
private theorem box27645_7_gram3_run0_eq : (box27645_7_gram1_right.bind (run row27645Orientation.signs 26 0x41939163913261323261632121303210326121303210916432612180823061203210639460948193914380434031218082303210)) = box27645_7_gram3_run0 := by decide +kernel

private theorem box27645_7_gram3_run : box27645_7_gram1_right.bind (run row27645Orientation.signs 26 0x41939163913261323261632121303210326121303210916432612180823061203210639460948193914380434031218082303210) = box27645_7_gram3_run0 :=
  box27645_7_gram3_run0_eq

def box27645_7_gram3 : Tree 12 := .close 26 0x41939163913261323261632121303210326121303210916432612180823061203210639460948193914380434031218082303210
private theorem box27645_7_gram3_checked : box27645_7_gram3.checkToFrom row27645Orientation.signs (fun _ => false) box27645_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27645_7_gram3_run (by decide +kernel)

def box27645_7_gram1 : Tree 12 := .split 9 0x218082303210218082303210218082908043 3 4 (95138355226631) box27645_7_gram2 box27645_7_gram3
private theorem box27645_7_gram1_checked : box27645_7_gram1.checkToFrom row27645Orientation.signs (fun _ => false) box27645_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27645_7_gram1_run box27645_7_gram1_left_eq box27645_7_gram1_right_eq box27645_7_gram2_checked box27645_7_gram3_checked

private theorem box27645_7_gram4_run : box27645_7_gram0_right.bind (run row27645Orientation.signs 0 0x0) = box27645_7_gram0_right :=
  run_from_zero row27645Orientation.signs 0 box27645_7_gram0_right

private def box27645_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_7_gram0_right 0 0 3 4 (171265732903881) false).map Grid.toRows)
private def box27645_7_gram4_left : Option (Grid 12) := box27645_7_gram4_leftRows.map Grid.ofRows
private theorem box27645_7_gram4_left_eq : splitChild? row27645Orientation.signs box27645_7_gram0_right 0 0 3 4 (171265732903881) false = box27645_7_gram4_left := by decide +kernel

private def box27645_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_7_gram0_right 0 0 3 4 (171265732903881) true).map Grid.toRows)
private def box27645_7_gram4_right : Option (Grid 12) := box27645_7_gram4_rightRows.map Grid.ofRows
private theorem box27645_7_gram4_right_eq : splitChild? row27645Orientation.signs box27645_7_gram0_right 0 0 3 4 (171265732903881) true = box27645_7_gram4_right := by decide +kernel

private def box27645_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_7_gram4_left.bind (run row27645Orientation.signs 25 0x9463632121303210216361323261632121303210326121303210326121303210326121902160914061206394609491434031))).map Grid.toRows)
private def box27645_7_gram5_run0 : Option (Grid 12) := box27645_7_gram5_run0Rows.map Grid.ofRows
private theorem box27645_7_gram5_run0_eq : (box27645_7_gram4_left.bind (run row27645Orientation.signs 25 0x9463632121303210216361323261632121303210326121303210326121303210326121902160914061206394609491434031)) = box27645_7_gram5_run0 := by decide +kernel

private theorem box27645_7_gram5_run : box27645_7_gram4_left.bind (run row27645Orientation.signs 25 0x9463632121303210216361323261632121303210326121303210326121303210326121902160914061206394609491434031) = box27645_7_gram5_run0 :=
  box27645_7_gram5_run0_eq

def box27645_7_gram5 : Tree 12 := .close 25 0x9463632121303210216361323261632121303210326121303210326121303210326121902160914061206394609491434031
private theorem box27645_7_gram5_checked : box27645_7_gram5.checkToFrom row27645Orientation.signs (fun _ => false) box27645_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27645_7_gram5_run (by decide +kernel)

private def box27645_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_7_gram4_right.bind (run row27645Orientation.signs 32 0x43b884b6b48686b386936321213032103261213032106398618486b386938163326121303210b39863988496b986618486b3869381633261213032106398618486b3816332612190b398b986918661848693869186b463949184849386439143))).map Grid.toRows)
private def box27645_7_gram6_run0 : Option (Grid 12) := box27645_7_gram6_run0Rows.map Grid.ofRows
private theorem box27645_7_gram6_run0_eq : (box27645_7_gram4_right.bind (run row27645Orientation.signs 32 0x43b884b6b48686b386936321213032103261213032106398618486b386938163326121303210b39863988496b986618486b3869381633261213032106398618486b3816332612190b398b986918661848693869186b463949184849386439143)) = box27645_7_gram6_run0 := by decide +kernel

private def box27645_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_7_gram6_run0.bind (run row27645Orientation.signs 16 0x43b884b6b48686b386936321213032103261213032106398618486b386938163))).map Grid.toRows)
private def box27645_7_gram6_run32 : Option (Grid 12) := box27645_7_gram6_run32Rows.map Grid.ofRows
private theorem box27645_7_gram6_run32_eq : (box27645_7_gram6_run0.bind (run row27645Orientation.signs 16 0x43b884b6b48686b386936321213032103261213032106398618486b386938163)) = box27645_7_gram6_run32 := by decide +kernel

private theorem box27645_7_gram6_run : box27645_7_gram4_right.bind (run row27645Orientation.signs 48 0x43b884b6b48686b386936321213032103261213032106398618486b386938163326121303210b39863988496b986618486b3869381633261213032106398618486b3816332612190b398b986918661848693869186b463949184849386439143) = box27645_7_gram6_run32 :=
  run_from_eq row27645Orientation.signs 32 16 0x43b884b6b48686b386936321213032103261213032106398618486b386938163326121303210b39863988496b986618486b3869381633261213032106398618486b3816332612190b398b986918661848693869186b463949184849386439143 box27645_7_gram6_run0_eq (box27645_7_gram6_run32_eq)

def box27645_7_gram6 : Tree 12 := .close 48 0x43b884b6b48686b386936321213032103261213032106398618486b386938163326121303210b39863988496b986618486b3869381633261213032106398618486b3816332612190b398b986918661848693869186b463949184849386439143
private theorem box27645_7_gram6_checked : box27645_7_gram6.checkToFrom row27645Orientation.signs (fun _ => false) box27645_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27645_7_gram6_run (by decide +kernel)

def box27645_7_gram4 : Tree 12 := .split 0 0x0 3 4 (171265732903881) box27645_7_gram5 box27645_7_gram6
private theorem box27645_7_gram4_checked : box27645_7_gram4.checkToFrom row27645Orientation.signs (fun _ => false) box27645_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27645_7_gram4_run box27645_7_gram4_left_eq box27645_7_gram4_right_eq box27645_7_gram5_checked box27645_7_gram6_checked

def box27645_7_gram0 : Tree 12 := .split 2 0x43902160 3 4 (133202044065256) box27645_7_gram1 box27645_7_gram4
private theorem box27645_7_gram0_checked : box27645_7_gram0.checkToFrom row27645Orientation.signs (fun _ => false) box27645_7_start = true :=
  Tree.checkToFrom_split_eq box27645_7_gram0_run box27645_7_gram0_left_eq box27645_7_gram0_right_eq box27645_7_gram1_checked box27645_7_gram4_checked

def box27645_7 : CoherenceTree 12 := .box box27645_7_gram0

theorem box27645_7_checked : box27645_7.withAngles row27645Pattern row27645Orientation.signs row27645Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27645Pattern) (s := row27645Orientation.signs) (cuts := row27645Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27645_7_gram0)
    box27645_7_start_eq box27645_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
