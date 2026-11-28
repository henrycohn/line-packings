module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box17629_10_start : Option (Grid 12) := box17629_10_startRows.map Grid.ofRows
private theorem box17629_10_start_eq : (some (angleStart row17629Pattern row17629Cuts (208221114021707, 208590549928640))) = box17629_10_start := by decide +kernel

private def box17629_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_start.bind (run row17629Orientation.signs 20 0x324040314321213032404031432132404321324043203210216440627452514242b5427561b476b2))).map Grid.toRows)
private def box17629_10_gram0_run0 : Option (Grid 12) := box17629_10_gram0_run0Rows.map Grid.ofRows
private theorem box17629_10_gram0_run0_eq : (box17629_10_start.bind (run row17629Orientation.signs 20 0x324040314321213032404031432132404321324043203210216440627452514242b5427561b476b2)) = box17629_10_gram0_run0 := by decide +kernel

private theorem box17629_10_gram0_run : box17629_10_start.bind (run row17629Orientation.signs 20 0x324040314321213032404031432132404321324043203210216440627452514242b5427561b476b2) = box17629_10_gram0_run0 :=
  box17629_10_gram0_run0_eq

private def box17629_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram0_run0 0 0 4 7 (-123356892343363) false).map Grid.toRows)
private def box17629_10_gram0_left : Option (Grid 12) := box17629_10_gram0_leftRows.map Grid.ofRows
private theorem box17629_10_gram0_left_eq : splitChild? row17629Orientation.signs box17629_10_gram0_run0 0 0 4 7 (-123356892343363) false = box17629_10_gram0_left := by decide +kernel

private def box17629_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram0_run0 0 0 4 7 (-123356892343363) true).map Grid.toRows)
private def box17629_10_gram0_right : Option (Grid 12) := box17629_10_gram0_rightRows.map Grid.ofRows
private theorem box17629_10_gram0_right_eq : splitChild? row17629Orientation.signs box17629_10_gram0_run0 0 0 4 7 (-123356892343363) true = box17629_10_gram0_right := by decide +kernel

private def box17629_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram0_left.bind (run row17629Orientation.signs 17 0xb154b342324051646342614240314321213032404031432121303240403143212130))).map Grid.toRows)
private def box17629_10_gram1_run0 : Option (Grid 12) := box17629_10_gram1_run0Rows.map Grid.ofRows
private theorem box17629_10_gram1_run0_eq : (box17629_10_gram0_left.bind (run row17629Orientation.signs 17 0xb154b342324051646342614240314321213032404031432121303240403143212130)) = box17629_10_gram1_run0 := by decide +kernel

private theorem box17629_10_gram1_run : box17629_10_gram0_left.bind (run row17629Orientation.signs 17 0xb154b342324051646342614240314321213032404031432121303240403143212130) = box17629_10_gram1_run0 :=
  box17629_10_gram1_run0_eq

private def box17629_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram1_run0 0 0 4 7 (-155876190980816) false).map Grid.toRows)
private def box17629_10_gram1_left : Option (Grid 12) := box17629_10_gram1_leftRows.map Grid.ofRows
private theorem box17629_10_gram1_left_eq : splitChild? row17629Orientation.signs box17629_10_gram1_run0 0 0 4 7 (-155876190980816) false = box17629_10_gram1_left := by decide +kernel

private def box17629_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram1_run0 0 0 4 7 (-155876190980816) true).map Grid.toRows)
private def box17629_10_gram1_right : Option (Grid 12) := box17629_10_gram1_rightRows.map Grid.ofRows
private theorem box17629_10_gram1_right_eq : splitChild? row17629Orientation.signs box17629_10_gram1_run0 0 0 4 7 (-155876190980816) true = box17629_10_gram1_right := by decide +kernel

private def box17629_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram1_left.bind (run row17629Orientation.signs 12 0xa1b471a4ba7497a5b765a1b4b7a4ba747452b74276427542))).map Grid.toRows)
private def box17629_10_gram2_run0 : Option (Grid 12) := box17629_10_gram2_run0Rows.map Grid.ofRows
private theorem box17629_10_gram2_run0_eq : (box17629_10_gram1_left.bind (run row17629Orientation.signs 12 0xa1b471a4ba7497a5b765a1b4b7a4ba747452b74276427542)) = box17629_10_gram2_run0 := by decide +kernel

private theorem box17629_10_gram2_run : box17629_10_gram1_left.bind (run row17629Orientation.signs 12 0xa1b471a4ba7497a5b765a1b4b7a4ba747452b74276427542) = box17629_10_gram2_run0 :=
  box17629_10_gram2_run0_eq

private def box17629_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram2_run0 0 0 4 7 (-171513340042483) false).map Grid.toRows)
private def box17629_10_gram2_left : Option (Grid 12) := box17629_10_gram2_leftRows.map Grid.ofRows
private theorem box17629_10_gram2_left_eq : splitChild? row17629Orientation.signs box17629_10_gram2_run0 0 0 4 7 (-171513340042483) false = box17629_10_gram2_left := by decide +kernel

private def box17629_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram2_run0 0 0 4 7 (-171513340042483) true).map Grid.toRows)
private def box17629_10_gram2_right : Option (Grid 12) := box17629_10_gram2_rightRows.map Grid.ofRows
private theorem box17629_10_gram2_right_eq : splitChild? row17629Orientation.signs box17629_10_gram2_run0 0 0 4 7 (-171513340042483) true = box17629_10_gram2_right := by decide +kernel

private def box17629_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram2_left.bind (run row17629Orientation.signs 1 0x7042))).map Grid.toRows)
private def box17629_10_gram3_run0 : Option (Grid 12) := box17629_10_gram3_run0Rows.map Grid.ofRows
private theorem box17629_10_gram3_run0_eq : (box17629_10_gram2_left.bind (run row17629Orientation.signs 1 0x7042)) = box17629_10_gram3_run0 := by decide +kernel

private theorem box17629_10_gram3_run : box17629_10_gram2_left.bind (run row17629Orientation.signs 1 0x7042) = box17629_10_gram3_run0 :=
  box17629_10_gram3_run0_eq

def box17629_10_gram3 : Tree 12 := .close 1 0x7042
private theorem box17629_10_gram3_checked : box17629_10_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box17629_10_gram3_run (by decide +kernel)

private def box17629_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram2_right.bind (run row17629Orientation.signs 32 0x97a4924394a797a440614321976094603240213094a7709697a470426042406197609460324094a7709697a461427042604240619760946021307096947597a46142704260424061946032402130947560424061604240613240604240616142217476b26042b7a471a4a17471647642))).map Grid.toRows)
private def box17629_10_gram4_run0 : Option (Grid 12) := box17629_10_gram4_run0Rows.map Grid.ofRows
private theorem box17629_10_gram4_run0_eq : (box17629_10_gram2_right.bind (run row17629Orientation.signs 32 0x97a4924394a797a440614321976094603240213094a7709697a470426042406197609460324094a7709697a461427042604240619760946021307096947597a46142704260424061946032402130947560424061604240613240604240616142217476b26042b7a471a4a17471647642)) = box17629_10_gram4_run0 := by decide +kernel

private def box17629_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram4_run0.bind (run row17629Orientation.signs 24 0x97a4924394a797a440614321976094603240213094a7709697a470426042406197609460324094a7709697a461427042))).map Grid.toRows)
private def box17629_10_gram4_run32 : Option (Grid 12) := box17629_10_gram4_run32Rows.map Grid.ofRows
private theorem box17629_10_gram4_run32_eq : (box17629_10_gram4_run0.bind (run row17629Orientation.signs 24 0x97a4924394a797a440614321976094603240213094a7709697a470426042406197609460324094a7709697a461427042)) = box17629_10_gram4_run32 := by decide +kernel

private theorem box17629_10_gram4_run : box17629_10_gram2_right.bind (run row17629Orientation.signs 56 0x97a4924394a797a440614321976094603240213094a7709697a470426042406197609460324094a7709697a461427042604240619760946021307096947597a46142704260424061946032402130947560424061604240613240604240616142217476b26042b7a471a4a17471647642) = box17629_10_gram4_run32 :=
  run_from_eq row17629Orientation.signs 32 24 0x97a4924394a797a440614321976094603240213094a7709697a470426042406197609460324094a7709697a461427042604240619760946021307096947597a46142704260424061946032402130947560424061604240613240604240616142217476b26042b7a471a4a17471647642 box17629_10_gram4_run0_eq (box17629_10_gram4_run32_eq)

private def box17629_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram4_run32 0 0 4 7 (-163694765511650) false).map Grid.toRows)
private def box17629_10_gram4_left : Option (Grid 12) := box17629_10_gram4_leftRows.map Grid.ofRows
private theorem box17629_10_gram4_left_eq : splitChild? row17629Orientation.signs box17629_10_gram4_run32 0 0 4 7 (-163694765511650) false = box17629_10_gram4_left := by decide +kernel

private def box17629_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram4_run32 0 0 4 7 (-163694765511650) true).map Grid.toRows)
private def box17629_10_gram4_right : Option (Grid 12) := box17629_10_gram4_rightRows.map Grid.ofRows
private theorem box17629_10_gram4_right_eq : splitChild? row17629Orientation.signs box17629_10_gram4_run32 0 0 4 7 (-163694765511650) true = box17629_10_gram4_right := by decide +kernel

private def box17629_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram4_left.bind (run row17629Orientation.signs 10 0x92a4a27492649243947297424321946032402130))).map Grid.toRows)
private def box17629_10_gram5_run0 : Option (Grid 12) := box17629_10_gram5_run0Rows.map Grid.ofRows
private theorem box17629_10_gram5_run0_eq : (box17629_10_gram4_left.bind (run row17629Orientation.signs 10 0x92a4a27492649243947297424321946032402130)) = box17629_10_gram5_run0 := by decide +kernel

private theorem box17629_10_gram5_run : box17629_10_gram4_left.bind (run row17629Orientation.signs 10 0x92a4a27492649243947297424321946032402130) = box17629_10_gram5_run0 :=
  box17629_10_gram5_run0_eq

def box17629_10_gram5 : Tree 12 := .close 10 0x92a4a27492649243947297424321946032402130
private theorem box17629_10_gram5_checked : box17629_10_gram5.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box17629_10_gram5_run (by decide +kernel)

private def box17629_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram4_right.bind (run row17629Orientation.signs 10 0x604240616031613063a9a6b5ba74a342a274b742))).map Grid.toRows)
private def box17629_10_gram6_run0 : Option (Grid 12) := box17629_10_gram6_run0Rows.map Grid.ofRows
private theorem box17629_10_gram6_run0_eq : (box17629_10_gram4_right.bind (run row17629Orientation.signs 10 0x604240616031613063a9a6b5ba74a342a274b742)) = box17629_10_gram6_run0 := by decide +kernel

private theorem box17629_10_gram6_run : box17629_10_gram4_right.bind (run row17629Orientation.signs 10 0x604240616031613063a9a6b5ba74a342a274b742) = box17629_10_gram6_run0 :=
  box17629_10_gram6_run0_eq

def box17629_10_gram6 : Tree 12 := .close 10 0x604240616031613063a9a6b5ba74a342a274b742
private theorem box17629_10_gram6_checked : box17629_10_gram6.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box17629_10_gram6_run (by decide +kernel)

def box17629_10_gram4 : Tree 12 := .split 56 0x97a4924394a797a440614321976094603240213094a7709697a470426042406197609460324094a7709697a461427042604240619760946021307096947597a46142704260424061946032402130947560424061604240613240604240616142217476b26042b7a471a4a17471647642 4 7 (-163694765511650) box17629_10_gram5 box17629_10_gram6
private theorem box17629_10_gram4_checked : box17629_10_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box17629_10_gram4_run box17629_10_gram4_left_eq box17629_10_gram4_right_eq box17629_10_gram5_checked box17629_10_gram6_checked

def box17629_10_gram2 : Tree 12 := .split 12 0xa1b471a4ba7497a5b765a1b4b7a4ba747452b74276427542 4 7 (-171513340042483) box17629_10_gram3 box17629_10_gram4
private theorem box17629_10_gram2_checked : box17629_10_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box17629_10_gram2_run box17629_10_gram2_left_eq box17629_10_gram2_right_eq box17629_10_gram3_checked box17629_10_gram4_checked

private def box17629_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram1_right.bind (run row17629Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box17629_10_gram7_run0 : Option (Grid 12) := box17629_10_gram7_run0Rows.map Grid.ofRows
private theorem box17629_10_gram7_run0_eq : (box17629_10_gram1_right.bind (run row17629Orientation.signs 1 0x71a4)) = box17629_10_gram7_run0 := by decide +kernel

private theorem box17629_10_gram7_run : box17629_10_gram1_right.bind (run row17629Orientation.signs 1 0x71a4) = box17629_10_gram7_run0 :=
  box17629_10_gram7_run0_eq

private def box17629_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram7_run0 0 0 4 7 (-139616541662090) false).map Grid.toRows)
private def box17629_10_gram7_left : Option (Grid 12) := box17629_10_gram7_leftRows.map Grid.ofRows
private theorem box17629_10_gram7_left_eq : splitChild? row17629Orientation.signs box17629_10_gram7_run0 0 0 4 7 (-139616541662090) false = box17629_10_gram7_left := by decide +kernel

private def box17629_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram7_run0 0 0 4 7 (-139616541662090) true).map Grid.toRows)
private def box17629_10_gram7_right : Option (Grid 12) := box17629_10_gram7_rightRows.map Grid.ofRows
private theorem box17629_10_gram7_right_eq : splitChild? row17629Orientation.signs box17629_10_gram7_run0 0 0 4 7 (-139616541662090) true = box17629_10_gram7_right := by decide +kernel

private def box17629_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram7_left.bind (run row17629Orientation.signs 3 0xa1b4ba74b742))).map Grid.toRows)
private def box17629_10_gram8_run0 : Option (Grid 12) := box17629_10_gram8_run0Rows.map Grid.ofRows
private theorem box17629_10_gram8_run0_eq : (box17629_10_gram7_left.bind (run row17629Orientation.signs 3 0xa1b4ba74b742)) = box17629_10_gram8_run0 := by decide +kernel

private theorem box17629_10_gram8_run : box17629_10_gram7_left.bind (run row17629Orientation.signs 3 0xa1b4ba74b742) = box17629_10_gram8_run0 :=
  box17629_10_gram8_run0_eq

private def box17629_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram8_run0 0 0 4 7 (-147746366321453) false).map Grid.toRows)
private def box17629_10_gram8_left : Option (Grid 12) := box17629_10_gram8_leftRows.map Grid.ofRows
private theorem box17629_10_gram8_left_eq : splitChild? row17629Orientation.signs box17629_10_gram8_run0 0 0 4 7 (-147746366321453) false = box17629_10_gram8_left := by decide +kernel

private def box17629_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_10_gram8_run0 0 0 4 7 (-147746366321453) true).map Grid.toRows)
private def box17629_10_gram8_right : Option (Grid 12) := box17629_10_gram8_rightRows.map Grid.ofRows
private theorem box17629_10_gram8_right_eq : splitChild? row17629Orientation.signs box17629_10_gram8_run0 0 0 4 7 (-147746366321453) true = box17629_10_gram8_right := by decide +kernel

private def box17629_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram8_left.bind (run row17629Orientation.signs 17 0x613063a9a3b8a8b7ba74a674b7427642b7a276a2a274a6b5a2b5ba74b781b7a471a4))).map Grid.toRows)
private def box17629_10_gram9_run0 : Option (Grid 12) := box17629_10_gram9_run0Rows.map Grid.ofRows
private theorem box17629_10_gram9_run0_eq : (box17629_10_gram8_left.bind (run row17629Orientation.signs 17 0x613063a9a3b8a8b7ba74a674b7427642b7a276a2a274a6b5a2b5ba74b781b7a471a4)) = box17629_10_gram9_run0 := by decide +kernel

private theorem box17629_10_gram9_run : box17629_10_gram8_left.bind (run row17629Orientation.signs 17 0x613063a9a3b8a8b7ba74a674b7427642b7a276a2a274a6b5a2b5ba74b781b7a471a4) = box17629_10_gram9_run0 :=
  box17629_10_gram9_run0_eq

def box17629_10_gram9 : Tree 12 := .close 17 0x613063a9a3b8a8b7ba74a674b7427642b7a276a2a274a6b5a2b5ba74b781b7a471a4
private theorem box17629_10_gram9_checked : box17629_10_gram9.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box17629_10_gram9_run (by decide +kernel)

private def box17629_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram8_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642))).map Grid.toRows)
private def box17629_10_gram10_run0 : Option (Grid 12) := box17629_10_gram10_run0Rows.map Grid.ofRows
private theorem box17629_10_gram10_run0_eq : (box17629_10_gram8_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642)) = box17629_10_gram10_run0 := by decide +kernel

private theorem box17629_10_gram10_run : box17629_10_gram8_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642) = box17629_10_gram10_run0 :=
  box17629_10_gram10_run0_eq

def box17629_10_gram10 : Tree 12 := .close 7 0x63a9a3b8a8b7ba74a674b7427642
private theorem box17629_10_gram10_checked : box17629_10_gram10.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box17629_10_gram10_run (by decide +kernel)

def box17629_10_gram8 : Tree 12 := .split 3 0xa1b4ba74b742 4 7 (-147746366321453) box17629_10_gram9 box17629_10_gram10
private theorem box17629_10_gram8_checked : box17629_10_gram8.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box17629_10_gram8_run box17629_10_gram8_left_eq box17629_10_gram8_right_eq box17629_10_gram9_checked box17629_10_gram10_checked

private def box17629_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram7_right.bind (run row17629Orientation.signs 9 0x43727342437173b871b87164b74276427342))).map Grid.toRows)
private def box17629_10_gram11_run0 : Option (Grid 12) := box17629_10_gram11_run0Rows.map Grid.ofRows
private theorem box17629_10_gram11_run0_eq : (box17629_10_gram7_right.bind (run row17629Orientation.signs 9 0x43727342437173b871b87164b74276427342)) = box17629_10_gram11_run0 := by decide +kernel

private theorem box17629_10_gram11_run : box17629_10_gram7_right.bind (run row17629Orientation.signs 9 0x43727342437173b871b87164b74276427342) = box17629_10_gram11_run0 :=
  box17629_10_gram11_run0_eq

def box17629_10_gram11 : Tree 12 := .close 9 0x43727342437173b871b87164b74276427342
private theorem box17629_10_gram11_checked : box17629_10_gram11.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box17629_10_gram11_run (by decide +kernel)

def box17629_10_gram7 : Tree 12 := .split 1 0x71a4 4 7 (-139616541662090) box17629_10_gram8 box17629_10_gram11
private theorem box17629_10_gram7_checked : box17629_10_gram7.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box17629_10_gram7_run box17629_10_gram7_left_eq box17629_10_gram7_right_eq box17629_10_gram8_checked box17629_10_gram11_checked

def box17629_10_gram1 : Tree 12 := .split 17 0xb154b342324051646342614240314321213032404031432121303240403143212130 4 7 (-155876190980816) box17629_10_gram2 box17629_10_gram7
private theorem box17629_10_gram1_checked : box17629_10_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_10_gram1_run box17629_10_gram1_left_eq box17629_10_gram1_right_eq box17629_10_gram2_checked box17629_10_gram7_checked

private def box17629_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_10_gram0_right.bind (run row17629Orientation.signs 21 0xb7427432b781432132402140713073b8b765716440727162706276427542b34273426142403143212130))).map Grid.toRows)
private def box17629_10_gram12_run0 : Option (Grid 12) := box17629_10_gram12_run0Rows.map Grid.ofRows
private theorem box17629_10_gram12_run0_eq : (box17629_10_gram0_right.bind (run row17629Orientation.signs 21 0xb7427432b781432132402140713073b8b765716440727162706276427542b34273426142403143212130)) = box17629_10_gram12_run0 := by decide +kernel

private theorem box17629_10_gram12_run : box17629_10_gram0_right.bind (run row17629Orientation.signs 21 0xb7427432b781432132402140713073b8b765716440727162706276427542b34273426142403143212130) = box17629_10_gram12_run0 :=
  box17629_10_gram12_run0_eq

def box17629_10_gram12 : Tree 12 := .close 21 0xb7427432b781432132402140713073b8b765716440727162706276427542b34273426142403143212130
private theorem box17629_10_gram12_checked : box17629_10_gram12.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_10_gram12_run (by decide +kernel)

def box17629_10_gram0 : Tree 12 := .split 20 0x324040314321213032404031432132404321324043203210216440627452514242b5427561b476b2 4 7 (-123356892343363) box17629_10_gram1 box17629_10_gram12
private theorem box17629_10_gram0_checked : box17629_10_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_10_start = true :=
  Tree.checkToFrom_split_eq box17629_10_gram0_run box17629_10_gram0_left_eq box17629_10_gram0_right_eq box17629_10_gram1_checked box17629_10_gram12_checked

def box17629_10 : CoherenceTree 12 := .box box17629_10_gram0

theorem box17629_10_checked : box17629_10.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box17629_10_gram0)
    box17629_10_start_eq box17629_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
