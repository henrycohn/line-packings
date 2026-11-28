module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14942 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14942_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14942Pattern row14942Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box14942_6_start : Option (Grid 12) := box14942_6_startRows.map Grid.ofRows
private theorem box14942_6_start_eq : (some (angleStart row14942Pattern row14942Cuts (206004498580110, 206373934487043))) = box14942_6_start := by decide +kernel

private def box14942_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_6_start.bind (run row14942Orientation.signs 6 0x3210b987b871b07121303210))).map Grid.toRows)
private def box14942_6_gram0_run0 : Option (Grid 12) := box14942_6_gram0_run0Rows.map Grid.ofRows
private theorem box14942_6_gram0_run0_eq : (box14942_6_start.bind (run row14942Orientation.signs 6 0x3210b987b871b07121303210)) = box14942_6_gram0_run0 := by decide +kernel

private theorem box14942_6_gram0_run : box14942_6_start.bind (run row14942Orientation.signs 6 0x3210b987b871b07121303210) = box14942_6_gram0_run0 :=
  box14942_6_gram0_run0_eq

private def box14942_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_6_gram0_run0 0 0 3 4 (85260076932594) false).map Grid.toRows)
private def box14942_6_gram0_left : Option (Grid 12) := box14942_6_gram0_leftRows.map Grid.ofRows
private theorem box14942_6_gram0_left_eq : splitChild? row14942Orientation.signs box14942_6_gram0_run0 0 0 3 4 (85260076932594) false = box14942_6_gram0_left := by decide +kernel

private def box14942_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_6_gram0_run0 0 0 3 4 (85260076932594) true).map Grid.toRows)
private def box14942_6_gram0_right : Option (Grid 12) := box14942_6_gram0_rightRows.map Grid.ofRows
private theorem box14942_6_gram0_right_eq : splitChild? row14942Orientation.signs box14942_6_gram0_run0 0 0 3 4 (85260076932594) true = box14942_6_gram0_right := by decide +kernel

private theorem box14942_6_gram1_run : box14942_6_gram0_left.bind (run row14942Orientation.signs 0 0x0) = box14942_6_gram0_left :=
  run_from_zero row14942Orientation.signs 0 box14942_6_gram0_left

private def box14942_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_6_gram0_left 0 0 3 4 (52662092509286) false).map Grid.toRows)
private def box14942_6_gram1_left : Option (Grid 12) := box14942_6_gram1_leftRows.map Grid.ofRows
private theorem box14942_6_gram1_left_eq : splitChild? row14942Orientation.signs box14942_6_gram0_left 0 0 3 4 (52662092509286) false = box14942_6_gram1_left := by decide +kernel

private def box14942_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_6_gram0_left 0 0 3 4 (52662092509286) true).map Grid.toRows)
private def box14942_6_gram1_right : Option (Grid 12) := box14942_6_gram1_rightRows.map Grid.ofRows
private theorem box14942_6_gram1_right_eq : splitChild? row14942Orientation.signs box14942_6_gram0_left 0 0 3 4 (52662092509286) true = box14942_6_gram1_right := by decide +kernel

private theorem box14942_6_gram2_run : box14942_6_gram1_left.bind (run row14942Orientation.signs 0 0x0) = box14942_6_gram1_left :=
  run_from_zero row14942Orientation.signs 0 box14942_6_gram1_left

private def box14942_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_6_gram1_left 0 0 1 7 (46126987560638) false).map Grid.toRows)
private def box14942_6_gram2_left : Option (Grid 12) := box14942_6_gram2_leftRows.map Grid.ofRows
private theorem box14942_6_gram2_left_eq : splitChild? row14942Orientation.signs box14942_6_gram1_left 0 0 1 7 (46126987560638) false = box14942_6_gram2_left := by decide +kernel

private def box14942_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_6_gram1_left 0 0 1 7 (46126987560638) true).map Grid.toRows)
private def box14942_6_gram2_right : Option (Grid 12) := box14942_6_gram2_rightRows.map Grid.ofRows
private theorem box14942_6_gram2_right_eq : splitChild? row14942Orientation.signs box14942_6_gram1_left 0 0 1 7 (46126987560638) true = box14942_6_gram2_right := by decide +kernel

private def box14942_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_6_gram2_left.bind (run row14942Orientation.signs 9 0xb38794b1b081b971b8718193917380737031))).map Grid.toRows)
private def box14942_6_gram3_run0 : Option (Grid 12) := box14942_6_gram3_run0Rows.map Grid.ofRows
private theorem box14942_6_gram3_run0_eq : (box14942_6_gram2_left.bind (run row14942Orientation.signs 9 0xb38794b1b081b971b8718193917380737031)) = box14942_6_gram3_run0 := by decide +kernel

private theorem box14942_6_gram3_run : box14942_6_gram2_left.bind (run row14942Orientation.signs 9 0xb38794b1b081b971b8718193917380737031) = box14942_6_gram3_run0 :=
  box14942_6_gram3_run0_eq

private def box14942_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_6_gram3_run0 0 0 3 4 (36363100297632) false).map Grid.toRows)
private def box14942_6_gram3_left : Option (Grid 12) := box14942_6_gram3_leftRows.map Grid.ofRows
private theorem box14942_6_gram3_left_eq : splitChild? row14942Orientation.signs box14942_6_gram3_run0 0 0 3 4 (36363100297632) false = box14942_6_gram3_left := by decide +kernel

private def box14942_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_6_gram3_run0 0 0 3 4 (36363100297632) true).map Grid.toRows)
private def box14942_6_gram3_right : Option (Grid 12) := box14942_6_gram3_rightRows.map Grid.ofRows
private theorem box14942_6_gram3_right_eq : splitChild? row14942Orientation.signs box14942_6_gram3_run0 0 0 3 4 (36363100297632) true = box14942_6_gram3_right := by decide +kernel

private def box14942_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_6_gram3_left.bind (run row14942Orientation.signs 29 0x91a7a197a7b47493a781a89094baa0b8a7b4b9a494a3ba81a081a890a0b8a398ba85a893a193a041a3b4ba53b543a143a043b341a34174314031))).map Grid.toRows)
private def box14942_6_gram4_run0 : Option (Grid 12) := box14942_6_gram4_run0Rows.map Grid.ofRows
private theorem box14942_6_gram4_run0_eq : (box14942_6_gram3_left.bind (run row14942Orientation.signs 29 0x91a7a197a7b47493a781a89094baa0b8a7b4b9a494a3ba81a081a890a0b8a398ba85a893a193a041a3b4ba53b543a143a043b341a34174314031)) = box14942_6_gram4_run0 := by decide +kernel

private theorem box14942_6_gram4_run : box14942_6_gram3_left.bind (run row14942Orientation.signs 29 0x91a7a197a7b47493a781a89094baa0b8a7b4b9a494a3ba81a081a890a0b8a398ba85a893a193a041a3b4ba53b543a143a043b341a34174314031) = box14942_6_gram4_run0 :=
  box14942_6_gram4_run0_eq

def box14942_6_gram4 : Tree 12 := .close 29 0x91a7a197a7b47493a781a89094baa0b8a7b4b9a494a3ba81a081a890a0b8a398ba85a893a193a041a3b4ba53b543a143a043b341a34174314031
private theorem box14942_6_gram4_checked : box14942_6_gram4.checkToFrom row14942Orientation.signs (fun _ => false) box14942_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box14942_6_gram4_run (by decide +kernel)

private def box14942_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_6_gram3_right.bind (run row14942Orientation.signs 17 0xb9a4ba91b97194b7b197b9a4ba549483b543a143a341743043204210425394314031))).map Grid.toRows)
private def box14942_6_gram5_run0 : Option (Grid 12) := box14942_6_gram5_run0Rows.map Grid.ofRows
private theorem box14942_6_gram5_run0_eq : (box14942_6_gram3_right.bind (run row14942Orientation.signs 17 0xb9a4ba91b97194b7b197b9a4ba549483b543a143a341743043204210425394314031)) = box14942_6_gram5_run0 := by decide +kernel

private theorem box14942_6_gram5_run : box14942_6_gram3_right.bind (run row14942Orientation.signs 17 0xb9a4ba91b97194b7b197b9a4ba549483b543a143a341743043204210425394314031) = box14942_6_gram5_run0 :=
  box14942_6_gram5_run0_eq

def box14942_6_gram5 : Tree 12 := .close 17 0xb9a4ba91b97194b7b197b9a4ba549483b543a143a341743043204210425394314031
private theorem box14942_6_gram5_checked : box14942_6_gram5.checkToFrom row14942Orientation.signs (fun _ => false) box14942_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box14942_6_gram5_run (by decide +kernel)

def box14942_6_gram3 : Tree 12 := .split 9 0xb38794b1b081b971b8718193917380737031 3 4 (36363100297632) box14942_6_gram4 box14942_6_gram5
private theorem box14942_6_gram3_checked : box14942_6_gram3.checkToFrom row14942Orientation.signs (fun _ => false) box14942_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box14942_6_gram3_run box14942_6_gram3_left_eq box14942_6_gram3_right_eq box14942_6_gram4_checked box14942_6_gram5_checked

private def box14942_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_6_gram2_right.bind (run row14942Orientation.signs 7 0xba54b543b381b971b87181939173))).map Grid.toRows)
private def box14942_6_gram6_run0 : Option (Grid 12) := box14942_6_gram6_run0Rows.map Grid.ofRows
private theorem box14942_6_gram6_run0_eq : (box14942_6_gram2_right.bind (run row14942Orientation.signs 7 0xba54b543b381b971b87181939173)) = box14942_6_gram6_run0 := by decide +kernel

private theorem box14942_6_gram6_run : box14942_6_gram2_right.bind (run row14942Orientation.signs 7 0xba54b543b381b971b87181939173) = box14942_6_gram6_run0 :=
  box14942_6_gram6_run0_eq

private def box14942_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_6_gram6_run0 0 0 3 4 (36363100297632) false).map Grid.toRows)
private def box14942_6_gram6_left : Option (Grid 12) := box14942_6_gram6_leftRows.map Grid.ofRows
private theorem box14942_6_gram6_left_eq : splitChild? row14942Orientation.signs box14942_6_gram6_run0 0 0 3 4 (36363100297632) false = box14942_6_gram6_left := by decide +kernel

private def box14942_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_6_gram6_run0 0 0 3 4 (36363100297632) true).map Grid.toRows)
private def box14942_6_gram6_right : Option (Grid 12) := box14942_6_gram6_rightRows.map Grid.ofRows
private theorem box14942_6_gram6_right_eq : splitChild? row14942Orientation.signs box14942_6_gram6_run0 0 0 3 4 (36363100297632) true = box14942_6_gram6_right := by decide +kernel

private def box14942_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_6_gram6_left.bind (run row14942Orientation.signs 14 0x83a9a397a7b4a3b4a791ba81a197a7b47493a143ba81a84194318431))).map Grid.toRows)
private def box14942_6_gram7_run0 : Option (Grid 12) := box14942_6_gram7_run0Rows.map Grid.ofRows
private theorem box14942_6_gram7_run0_eq : (box14942_6_gram6_left.bind (run row14942Orientation.signs 14 0x83a9a397a7b4a3b4a791ba81a197a7b47493a143ba81a84194318431)) = box14942_6_gram7_run0 := by decide +kernel

private theorem box14942_6_gram7_run : box14942_6_gram6_left.bind (run row14942Orientation.signs 14 0x83a9a397a7b4a3b4a791ba81a197a7b47493a143ba81a84194318431) = box14942_6_gram7_run0 :=
  box14942_6_gram7_run0_eq

def box14942_6_gram7 : Tree 12 := .close 14 0x83a9a397a7b4a3b4a791ba81a197a7b47493a143ba81a84194318431
private theorem box14942_6_gram7_checked : box14942_6_gram7.checkToFrom row14942Orientation.signs (fun _ => false) box14942_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box14942_6_gram7_run (by decide +kernel)

private def box14942_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_6_gram6_right.bind (run row14942Orientation.signs 3 0xb197b9a49431))).map Grid.toRows)
private def box14942_6_gram8_run0 : Option (Grid 12) := box14942_6_gram8_run0Rows.map Grid.ofRows
private theorem box14942_6_gram8_run0_eq : (box14942_6_gram6_right.bind (run row14942Orientation.signs 3 0xb197b9a49431)) = box14942_6_gram8_run0 := by decide +kernel

private theorem box14942_6_gram8_run : box14942_6_gram6_right.bind (run row14942Orientation.signs 3 0xb197b9a49431) = box14942_6_gram8_run0 :=
  box14942_6_gram8_run0_eq

def box14942_6_gram8 : Tree 12 := .close 3 0xb197b9a49431
private theorem box14942_6_gram8_checked : box14942_6_gram8.checkToFrom row14942Orientation.signs (fun _ => false) box14942_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box14942_6_gram8_run (by decide +kernel)

def box14942_6_gram6 : Tree 12 := .split 7 0xba54b543b381b971b87181939173 3 4 (36363100297632) box14942_6_gram7 box14942_6_gram8
private theorem box14942_6_gram6_checked : box14942_6_gram6.checkToFrom row14942Orientation.signs (fun _ => false) box14942_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box14942_6_gram6_run box14942_6_gram6_left_eq box14942_6_gram6_right_eq box14942_6_gram7_checked box14942_6_gram8_checked

def box14942_6_gram2 : Tree 12 := .split 0 0x0 1 7 (46126987560638) box14942_6_gram3 box14942_6_gram6
private theorem box14942_6_gram2_checked : box14942_6_gram2.checkToFrom row14942Orientation.signs (fun _ => false) box14942_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box14942_6_gram2_run box14942_6_gram2_left_eq box14942_6_gram2_right_eq box14942_6_gram3_checked box14942_6_gram6_checked

private def box14942_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_6_gram1_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_6_gram9_run0 : Option (Grid 12) := box14942_6_gram9_run0Rows.map Grid.ofRows
private theorem box14942_6_gram9_run0_eq : (box14942_6_gram1_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_6_gram9_run0 := by decide +kernel

private theorem box14942_6_gram9_run : box14942_6_gram1_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_6_gram9_run0 :=
  box14942_6_gram9_run0_eq

def box14942_6_gram9 : Tree 12 := .close 2 0x43204031
private theorem box14942_6_gram9_checked : box14942_6_gram9.checkToFrom row14942Orientation.signs (fun _ => false) box14942_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box14942_6_gram9_run (by decide +kernel)

def box14942_6_gram1 : Tree 12 := .split 0 0x0 3 4 (52662092509286) box14942_6_gram2 box14942_6_gram9
private theorem box14942_6_gram1_checked : box14942_6_gram1.checkToFrom row14942Orientation.signs (fun _ => false) box14942_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box14942_6_gram1_run box14942_6_gram1_left_eq box14942_6_gram1_right_eq box14942_6_gram2_checked box14942_6_gram9_checked

private def box14942_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_6_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box14942_6_gram10_run0 : Option (Grid 12) := box14942_6_gram10_run0Rows.map Grid.ofRows
private theorem box14942_6_gram10_run0_eq : (box14942_6_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031)) = box14942_6_gram10_run0 := by decide +kernel

private theorem box14942_6_gram10_run : box14942_6_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031) = box14942_6_gram10_run0 :=
  box14942_6_gram10_run0_eq

def box14942_6_gram10 : Tree 12 := .close 3 0x432042534031
private theorem box14942_6_gram10_checked : box14942_6_gram10.checkToFrom row14942Orientation.signs (fun _ => false) box14942_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box14942_6_gram10_run (by decide +kernel)

def box14942_6_gram0 : Tree 12 := .split 6 0x3210b987b871b07121303210 3 4 (85260076932594) box14942_6_gram1 box14942_6_gram10
private theorem box14942_6_gram0_checked : box14942_6_gram0.checkToFrom row14942Orientation.signs (fun _ => false) box14942_6_start = true :=
  Tree.checkToFrom_split_eq box14942_6_gram0_run box14942_6_gram0_left_eq box14942_6_gram0_right_eq box14942_6_gram1_checked box14942_6_gram10_checked

def box14942_6 : CoherenceTree 12 := .box box14942_6_gram0

theorem box14942_6_checked : box14942_6.withAngles row14942Pattern row14942Orientation.signs row14942Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14942Pattern) (s := row14942Orientation.signs) (cuts := row14942Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box14942_6_gram0)
    box14942_6_start_eq box14942_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
