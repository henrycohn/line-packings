module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14942 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14942_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14942Pattern row14942Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box14942_10_start : Option (Grid 12) := box14942_10_startRows.map Grid.ofRows
private theorem box14942_10_start_eq : (some (angleStart row14942Pattern row14942Cuts (207482242207841, 207851678114774))) = box14942_10_start := by decide +kernel

private def box14942_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_10_start.bind (run row14942Orientation.signs 8 0x321021303210b9874253b871b0712130))).map Grid.toRows)
private def box14942_10_gram0_run0 : Option (Grid 12) := box14942_10_gram0_run0Rows.map Grid.ofRows
private theorem box14942_10_gram0_run0_eq : (box14942_10_start.bind (run row14942Orientation.signs 8 0x321021303210b9874253b871b0712130)) = box14942_10_gram0_run0 := by decide +kernel

private theorem box14942_10_gram0_run : box14942_10_start.bind (run row14942Orientation.signs 8 0x321021303210b9874253b871b0712130) = box14942_10_gram0_run0 :=
  box14942_10_gram0_run0_eq

private def box14942_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram0_run0 0 0 3 4 (87948001841466) false).map Grid.toRows)
private def box14942_10_gram0_left : Option (Grid 12) := box14942_10_gram0_leftRows.map Grid.ofRows
private theorem box14942_10_gram0_left_eq : splitChild? row14942Orientation.signs box14942_10_gram0_run0 0 0 3 4 (87948001841466) false = box14942_10_gram0_left := by decide +kernel

private def box14942_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram0_run0 0 0 3 4 (87948001841466) true).map Grid.toRows)
private def box14942_10_gram0_right : Option (Grid 12) := box14942_10_gram0_rightRows.map Grid.ofRows
private theorem box14942_10_gram0_right_eq : splitChild? row14942Orientation.signs box14942_10_gram0_run0 0 0 3 4 (87948001841466) true = box14942_10_gram0_right := by decide +kernel

private theorem box14942_10_gram1_run : box14942_10_gram0_left.bind (run row14942Orientation.signs 0 0x0) = box14942_10_gram0_left :=
  run_from_zero row14942Orientation.signs 0 box14942_10_gram0_left

private def box14942_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram0_left 0 0 3 4 (56176860352858) false).map Grid.toRows)
private def box14942_10_gram1_left : Option (Grid 12) := box14942_10_gram1_leftRows.map Grid.ofRows
private theorem box14942_10_gram1_left_eq : splitChild? row14942Orientation.signs box14942_10_gram0_left 0 0 3 4 (56176860352858) false = box14942_10_gram1_left := by decide +kernel

private def box14942_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram0_left 0 0 3 4 (56176860352858) true).map Grid.toRows)
private def box14942_10_gram1_right : Option (Grid 12) := box14942_10_gram1_rightRows.map Grid.ofRows
private theorem box14942_10_gram1_right_eq : splitChild? row14942Orientation.signs box14942_10_gram0_left 0 0 3 4 (56176860352858) true = box14942_10_gram1_right := by decide +kernel

private theorem box14942_10_gram2_run : box14942_10_gram1_left.bind (run row14942Orientation.signs 0 0x0) = box14942_10_gram1_left :=
  run_from_zero row14942Orientation.signs 0 box14942_10_gram1_left

private def box14942_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram1_left 0 0 1 7 (50140251992321) false).map Grid.toRows)
private def box14942_10_gram2_left : Option (Grid 12) := box14942_10_gram2_leftRows.map Grid.ofRows
private theorem box14942_10_gram2_left_eq : splitChild? row14942Orientation.signs box14942_10_gram1_left 0 0 1 7 (50140251992321) false = box14942_10_gram2_left := by decide +kernel

private def box14942_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram1_left 0 0 1 7 (50140251992321) true).map Grid.toRows)
private def box14942_10_gram2_right : Option (Grid 12) := box14942_10_gram2_rightRows.map Grid.ofRows
private theorem box14942_10_gram2_right_eq : splitChild? row14942Orientation.signs box14942_10_gram1_left 0 0 1 7 (50140251992321) true = box14942_10_gram2_right := by decide +kernel

private theorem box14942_10_gram3_run : box14942_10_gram2_left.bind (run row14942Orientation.signs 0 0x0) = box14942_10_gram2_left :=
  run_from_zero row14942Orientation.signs 0 box14942_10_gram2_left

private def box14942_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram2_left 0 0 3 4 (40291289608554) false).map Grid.toRows)
private def box14942_10_gram3_left : Option (Grid 12) := box14942_10_gram3_leftRows.map Grid.ofRows
private theorem box14942_10_gram3_left_eq : splitChild? row14942Orientation.signs box14942_10_gram2_left 0 0 3 4 (40291289608554) false = box14942_10_gram3_left := by decide +kernel

private def box14942_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram2_left 0 0 3 4 (40291289608554) true).map Grid.toRows)
private def box14942_10_gram3_right : Option (Grid 12) := box14942_10_gram3_rightRows.map Grid.ofRows
private theorem box14942_10_gram3_right_eq : splitChild? row14942Orientation.signs box14942_10_gram2_left 0 0 3 4 (40291289608554) true = box14942_10_gram3_right := by decide +kernel

private def box14942_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_10_gram3_left.bind (run row14942Orientation.signs 4 0xa041a143a3414031))).map Grid.toRows)
private def box14942_10_gram4_run0 : Option (Grid 12) := box14942_10_gram4_run0Rows.map Grid.ofRows
private theorem box14942_10_gram4_run0_eq : (box14942_10_gram3_left.bind (run row14942Orientation.signs 4 0xa041a143a3414031)) = box14942_10_gram4_run0 := by decide +kernel

private theorem box14942_10_gram4_run : box14942_10_gram3_left.bind (run row14942Orientation.signs 4 0xa041a143a3414031) = box14942_10_gram4_run0 :=
  box14942_10_gram4_run0_eq

private def box14942_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram4_run0 0 0 1 7 (39369216196331) false).map Grid.toRows)
private def box14942_10_gram4_left : Option (Grid 12) := box14942_10_gram4_leftRows.map Grid.ofRows
private theorem box14942_10_gram4_left_eq : splitChild? row14942Orientation.signs box14942_10_gram4_run0 0 0 1 7 (39369216196331) false = box14942_10_gram4_left := by decide +kernel

private def box14942_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram4_run0 0 0 1 7 (39369216196331) true).map Grid.toRows)
private def box14942_10_gram4_right : Option (Grid 12) := box14942_10_gram4_rightRows.map Grid.ofRows
private theorem box14942_10_gram4_right_eq : splitChild? row14942Orientation.signs box14942_10_gram4_run0 0 0 1 7 (39369216196331) true = box14942_10_gram4_right := by decide +kernel

private def box14942_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_10_gram4_left.bind (run row14942Orientation.signs 21 0x91a7a197a7b4a193ba81a890a897a7b4a3b4ba53b543a043a791b387917390738073b871a74174317031))).map Grid.toRows)
private def box14942_10_gram5_run0 : Option (Grid 12) := box14942_10_gram5_run0Rows.map Grid.ofRows
private theorem box14942_10_gram5_run0_eq : (box14942_10_gram4_left.bind (run row14942Orientation.signs 21 0x91a7a197a7b4a193ba81a890a897a7b4a3b4ba53b543a043a791b387917390738073b871a74174317031)) = box14942_10_gram5_run0 := by decide +kernel

private theorem box14942_10_gram5_run : box14942_10_gram4_left.bind (run row14942Orientation.signs 21 0x91a7a197a7b4a193ba81a890a897a7b4a3b4ba53b543a043a791b387917390738073b871a74174317031) = box14942_10_gram5_run0 :=
  box14942_10_gram5_run0_eq

def box14942_10_gram5 : Tree 12 := .close 21 0x91a7a197a7b4a193ba81a890a897a7b4a3b4ba53b543a043a791b387917390738073b871a74174317031
private theorem box14942_10_gram5_checked : box14942_10_gram5.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box14942_10_gram5_run (by decide +kernel)

private def box14942_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_10_gram4_right.bind (run row14942Orientation.signs 15 0xb841b897b197b9a4ba53b54394b1a391b97194318431b38781939173b871))).map Grid.toRows)
private def box14942_10_gram6_run0 : Option (Grid 12) := box14942_10_gram6_run0Rows.map Grid.ofRows
private theorem box14942_10_gram6_run0_eq : (box14942_10_gram4_right.bind (run row14942Orientation.signs 15 0xb841b897b197b9a4ba53b54394b1a391b97194318431b38781939173b871)) = box14942_10_gram6_run0 := by decide +kernel

private theorem box14942_10_gram6_run : box14942_10_gram4_right.bind (run row14942Orientation.signs 15 0xb841b897b197b9a4ba53b54394b1a391b97194318431b38781939173b871) = box14942_10_gram6_run0 :=
  box14942_10_gram6_run0_eq

def box14942_10_gram6 : Tree 12 := .close 15 0xb841b897b197b9a4ba53b54394b1a391b97194318431b38781939173b871
private theorem box14942_10_gram6_checked : box14942_10_gram6.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box14942_10_gram6_run (by decide +kernel)

def box14942_10_gram4 : Tree 12 := .split 4 0xa041a143a3414031 1 7 (39369216196331) box14942_10_gram5 box14942_10_gram6
private theorem box14942_10_gram4_checked : box14942_10_gram4.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box14942_10_gram4_run box14942_10_gram4_left_eq box14942_10_gram4_right_eq box14942_10_gram5_checked box14942_10_gram6_checked

private def box14942_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_10_gram3_right.bind (run row14942Orientation.signs 7 0x4320403132404320421042534031))).map Grid.toRows)
private def box14942_10_gram7_run0 : Option (Grid 12) := box14942_10_gram7_run0Rows.map Grid.ofRows
private theorem box14942_10_gram7_run0_eq : (box14942_10_gram3_right.bind (run row14942Orientation.signs 7 0x4320403132404320421042534031)) = box14942_10_gram7_run0 := by decide +kernel

private theorem box14942_10_gram7_run : box14942_10_gram3_right.bind (run row14942Orientation.signs 7 0x4320403132404320421042534031) = box14942_10_gram7_run0 :=
  box14942_10_gram7_run0_eq

def box14942_10_gram7 : Tree 12 := .close 7 0x4320403132404320421042534031
private theorem box14942_10_gram7_checked : box14942_10_gram7.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box14942_10_gram7_run (by decide +kernel)

def box14942_10_gram3 : Tree 12 := .split 0 0x0 3 4 (40291289608554) box14942_10_gram4 box14942_10_gram7
private theorem box14942_10_gram3_checked : box14942_10_gram3.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box14942_10_gram3_run box14942_10_gram3_left_eq box14942_10_gram3_right_eq box14942_10_gram4_checked box14942_10_gram7_checked

private def box14942_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_10_gram2_right.bind (run row14942Orientation.signs 11 0xba42b230b381b081b9718193917390738073b8717031))).map Grid.toRows)
private def box14942_10_gram8_run0 : Option (Grid 12) := box14942_10_gram8_run0Rows.map Grid.ofRows
private theorem box14942_10_gram8_run0_eq : (box14942_10_gram2_right.bind (run row14942Orientation.signs 11 0xba42b230b381b081b9718193917390738073b8717031)) = box14942_10_gram8_run0 := by decide +kernel

private theorem box14942_10_gram8_run : box14942_10_gram2_right.bind (run row14942Orientation.signs 11 0xba42b230b381b081b9718193917390738073b8717031) = box14942_10_gram8_run0 :=
  box14942_10_gram8_run0_eq

private def box14942_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram8_run0 0 0 3 4 (40291289608554) false).map Grid.toRows)
private def box14942_10_gram8_left : Option (Grid 12) := box14942_10_gram8_leftRows.map Grid.ofRows
private theorem box14942_10_gram8_left_eq : splitChild? row14942Orientation.signs box14942_10_gram8_run0 0 0 3 4 (40291289608554) false = box14942_10_gram8_left := by decide +kernel

private def box14942_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_10_gram8_run0 0 0 3 4 (40291289608554) true).map Grid.toRows)
private def box14942_10_gram8_right : Option (Grid 12) := box14942_10_gram8_rightRows.map Grid.ofRows
private theorem box14942_10_gram8_right_eq : splitChild? row14942Orientation.signs box14942_10_gram8_run0 0 0 3 4 (40291289608554) true = box14942_10_gram8_right := by decide +kernel

private def box14942_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_10_gram8_left.bind (run row14942Orientation.signs 26 0x83a9a397a387a7b47493a78194a0a890a197a097a791a081a197a7b4ba81a8907493a143a043a841a341a0419431843174314031))).map Grid.toRows)
private def box14942_10_gram9_run0 : Option (Grid 12) := box14942_10_gram9_run0Rows.map Grid.ofRows
private theorem box14942_10_gram9_run0_eq : (box14942_10_gram8_left.bind (run row14942Orientation.signs 26 0x83a9a397a387a7b47493a78194a0a890a197a097a791a081a197a7b4ba81a8907493a143a043a841a341a0419431843174314031)) = box14942_10_gram9_run0 := by decide +kernel

private theorem box14942_10_gram9_run : box14942_10_gram8_left.bind (run row14942Orientation.signs 26 0x83a9a397a387a7b47493a78194a0a890a197a097a791a081a197a7b4ba81a8907493a143a043a841a341a0419431843174314031) = box14942_10_gram9_run0 :=
  box14942_10_gram9_run0_eq

def box14942_10_gram9 : Tree 12 := .close 26 0x83a9a397a387a7b47493a78194a0a890a197a097a791a081a197a7b4ba81a8907493a143a043a841a341a0419431843174314031
private theorem box14942_10_gram9_checked : box14942_10_gram9.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box14942_10_gram9_run (by decide +kernel)

private def box14942_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_10_gram8_right.bind (run row14942Orientation.signs 11 0xb9a4ba91b971943143204210b197b9a4425394314031))).map Grid.toRows)
private def box14942_10_gram10_run0 : Option (Grid 12) := box14942_10_gram10_run0Rows.map Grid.ofRows
private theorem box14942_10_gram10_run0_eq : (box14942_10_gram8_right.bind (run row14942Orientation.signs 11 0xb9a4ba91b971943143204210b197b9a4425394314031)) = box14942_10_gram10_run0 := by decide +kernel

private theorem box14942_10_gram10_run : box14942_10_gram8_right.bind (run row14942Orientation.signs 11 0xb9a4ba91b971943143204210b197b9a4425394314031) = box14942_10_gram10_run0 :=
  box14942_10_gram10_run0_eq

def box14942_10_gram10 : Tree 12 := .close 11 0xb9a4ba91b971943143204210b197b9a4425394314031
private theorem box14942_10_gram10_checked : box14942_10_gram10.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box14942_10_gram10_run (by decide +kernel)

def box14942_10_gram8 : Tree 12 := .split 11 0xba42b230b381b081b9718193917390738073b8717031 3 4 (40291289608554) box14942_10_gram9 box14942_10_gram10
private theorem box14942_10_gram8_checked : box14942_10_gram8.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box14942_10_gram8_run box14942_10_gram8_left_eq box14942_10_gram8_right_eq box14942_10_gram9_checked box14942_10_gram10_checked

def box14942_10_gram2 : Tree 12 := .split 0 0x0 1 7 (50140251992321) box14942_10_gram3 box14942_10_gram8
private theorem box14942_10_gram2_checked : box14942_10_gram2.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box14942_10_gram2_run box14942_10_gram2_left_eq box14942_10_gram2_right_eq box14942_10_gram3_checked box14942_10_gram8_checked

private def box14942_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_10_gram1_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_10_gram11_run0 : Option (Grid 12) := box14942_10_gram11_run0Rows.map Grid.ofRows
private theorem box14942_10_gram11_run0_eq : (box14942_10_gram1_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_10_gram11_run0 := by decide +kernel

private theorem box14942_10_gram11_run : box14942_10_gram1_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_10_gram11_run0 :=
  box14942_10_gram11_run0_eq

def box14942_10_gram11 : Tree 12 := .close 2 0x43204031
private theorem box14942_10_gram11_checked : box14942_10_gram11.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box14942_10_gram11_run (by decide +kernel)

def box14942_10_gram1 : Tree 12 := .split 0 0x0 3 4 (56176860352858) box14942_10_gram2 box14942_10_gram11
private theorem box14942_10_gram1_checked : box14942_10_gram1.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box14942_10_gram1_run box14942_10_gram1_left_eq box14942_10_gram1_right_eq box14942_10_gram2_checked box14942_10_gram11_checked

private def box14942_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_10_gram0_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_10_gram12_run0 : Option (Grid 12) := box14942_10_gram12_run0Rows.map Grid.ofRows
private theorem box14942_10_gram12_run0_eq : (box14942_10_gram0_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_10_gram12_run0 := by decide +kernel

private theorem box14942_10_gram12_run : box14942_10_gram0_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_10_gram12_run0 :=
  box14942_10_gram12_run0_eq

def box14942_10_gram12 : Tree 12 := .close 2 0x43204031
private theorem box14942_10_gram12_checked : box14942_10_gram12.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box14942_10_gram12_run (by decide +kernel)

def box14942_10_gram0 : Tree 12 := .split 8 0x321021303210b9874253b871b0712130 3 4 (87948001841466) box14942_10_gram1 box14942_10_gram12
private theorem box14942_10_gram0_checked : box14942_10_gram0.checkToFrom row14942Orientation.signs (fun _ => false) box14942_10_start = true :=
  Tree.checkToFrom_split_eq box14942_10_gram0_run box14942_10_gram0_left_eq box14942_10_gram0_right_eq box14942_10_gram1_checked box14942_10_gram12_checked

def box14942_10 : CoherenceTree 12 := .box box14942_10_gram0

theorem box14942_10_checked : box14942_10.withAngles row14942Pattern row14942Orientation.signs row14942Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14942Pattern) (s := row14942Orientation.signs) (cuts := row14942Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box14942_10_gram0)
    box14942_10_start_eq box14942_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
