module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12270 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12270_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12270Pattern row12270Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12270_11_start : Option (Grid 12) := box12270_11_startRows.map Grid.ofRows
private theorem box12270_11_start_eq : (some (angleStart row12270Pattern row12270Cuts (208221114021707, 208590549928640))) = box12270_11_start := by decide +kernel

private def box12270_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_11_start.bind (run row12270Orientation.signs 19 0x612091a4a1942130321091a4a1942130321091a4a1942130321097b691a4a194b05221303210))).map Grid.toRows)
private def box12270_11_gram0_run0 : Option (Grid 12) := box12270_11_gram0_run0Rows.map Grid.ofRows
private theorem box12270_11_gram0_run0_eq : (box12270_11_start.bind (run row12270Orientation.signs 19 0x612091a4a1942130321091a4a1942130321091a4a1942130321097b691a4a194b05221303210)) = box12270_11_gram0_run0 := by decide +kernel

private theorem box12270_11_gram0_run : box12270_11_start.bind (run row12270Orientation.signs 19 0x612091a4a1942130321091a4a1942130321091a4a1942130321097b691a4a194b05221303210) = box12270_11_gram0_run0 :=
  box12270_11_gram0_run0_eq

private def box12270_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_11_gram0_run0 0 0 3 9 (110690814025283) false).map Grid.toRows)
private def box12270_11_gram0_left : Option (Grid 12) := box12270_11_gram0_leftRows.map Grid.ofRows
private theorem box12270_11_gram0_left_eq : splitChild? row12270Orientation.signs box12270_11_gram0_run0 0 0 3 9 (110690814025283) false = box12270_11_gram0_left := by decide +kernel

private def box12270_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_11_gram0_run0 0 0 3 9 (110690814025283) true).map Grid.toRows)
private def box12270_11_gram0_right : Option (Grid 12) := box12270_11_gram0_rightRows.map Grid.ofRows
private theorem box12270_11_gram0_right_eq : splitChild? row12270Orientation.signs box12270_11_gram0_run0 0 0 3 9 (110690814025283) true = box12270_11_gram0_right := by decide +kernel

private theorem box12270_11_gram1_run : box12270_11_gram0_left.bind (run row12270Orientation.signs 0 0x0) = box12270_11_gram0_left :=
  run_from_zero row12270Orientation.signs 0 box12270_11_gram0_left

private def box12270_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_11_gram0_left 0 0 7 9 (-131919912123289) false).map Grid.toRows)
private def box12270_11_gram1_left : Option (Grid 12) := box12270_11_gram1_leftRows.map Grid.ofRows
private theorem box12270_11_gram1_left_eq : splitChild? row12270Orientation.signs box12270_11_gram0_left 0 0 7 9 (-131919912123289) false = box12270_11_gram1_left := by decide +kernel

private def box12270_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_11_gram0_left 0 0 7 9 (-131919912123289) true).map Grid.toRows)
private def box12270_11_gram1_right : Option (Grid 12) := box12270_11_gram1_rightRows.map Grid.ofRows
private theorem box12270_11_gram1_right_eq : splitChild? row12270Orientation.signs box12270_11_gram0_left 0 0 7 9 (-131919912123289) true = box12270_11_gram1_right := by decide +kernel

private def box12270_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_11_gram1_left.bind (run row12270Orientation.signs 3 0x91a4a1949173))).map Grid.toRows)
private def box12270_11_gram2_run0 : Option (Grid 12) := box12270_11_gram2_run0Rows.map Grid.ofRows
private theorem box12270_11_gram2_run0_eq : (box12270_11_gram1_left.bind (run row12270Orientation.signs 3 0x91a4a1949173)) = box12270_11_gram2_run0 := by decide +kernel

private theorem box12270_11_gram2_run : box12270_11_gram1_left.bind (run row12270Orientation.signs 3 0x91a4a1949173) = box12270_11_gram2_run0 :=
  box12270_11_gram2_run0_eq

private def box12270_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_11_gram2_run0 0 0 3 9 (68639487754870) false).map Grid.toRows)
private def box12270_11_gram2_left : Option (Grid 12) := box12270_11_gram2_leftRows.map Grid.ofRows
private theorem box12270_11_gram2_left_eq : splitChild? row12270Orientation.signs box12270_11_gram2_run0 0 0 3 9 (68639487754870) false = box12270_11_gram2_left := by decide +kernel

private def box12270_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_11_gram2_run0 0 0 3 9 (68639487754870) true).map Grid.toRows)
private def box12270_11_gram2_right : Option (Grid 12) := box12270_11_gram2_rightRows.map Grid.ofRows
private theorem box12270_11_gram2_right_eq : splitChild? row12270Orientation.signs box12270_11_gram2_run0 0 0 3 9 (68639487754870) true = box12270_11_gram2_right := by decide +kernel

private def box12270_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_11_gram2_left.bind (run row12270Orientation.signs 13 0x9073904370439031431043a993a44031431040314310403143a9))).map Grid.toRows)
private def box12270_11_gram3_run0 : Option (Grid 12) := box12270_11_gram3_run0Rows.map Grid.ofRows
private theorem box12270_11_gram3_run0_eq : (box12270_11_gram2_left.bind (run row12270Orientation.signs 13 0x9073904370439031431043a993a44031431040314310403143a9)) = box12270_11_gram3_run0 := by decide +kernel

private theorem box12270_11_gram3_run : box12270_11_gram2_left.bind (run row12270Orientation.signs 13 0x9073904370439031431043a993a44031431040314310403143a9) = box12270_11_gram3_run0 :=
  box12270_11_gram3_run0_eq

def box12270_11_gram3 : Tree 12 := .close 13 0x9073904370439031431043a993a44031431040314310403143a9
private theorem box12270_11_gram3_checked : box12270_11_gram3.checkToFrom row12270Orientation.signs (fun _ => false) box12270_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box12270_11_gram3_run (by decide +kernel)

private def box12270_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_11_gram2_right.bind (run row12270Orientation.signs 1 0x9173))).map Grid.toRows)
private def box12270_11_gram4_run0 : Option (Grid 12) := box12270_11_gram4_run0Rows.map Grid.ofRows
private theorem box12270_11_gram4_run0_eq : (box12270_11_gram2_right.bind (run row12270Orientation.signs 1 0x9173)) = box12270_11_gram4_run0 := by decide +kernel

private theorem box12270_11_gram4_run : box12270_11_gram2_right.bind (run row12270Orientation.signs 1 0x9173) = box12270_11_gram4_run0 :=
  box12270_11_gram4_run0_eq

def box12270_11_gram4 : Tree 12 := .close 1 0x9173
private theorem box12270_11_gram4_checked : box12270_11_gram4.checkToFrom row12270Orientation.signs (fun _ => false) box12270_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box12270_11_gram4_run (by decide +kernel)

def box12270_11_gram2 : Tree 12 := .split 3 0x91a4a1949173 3 9 (68639487754870) box12270_11_gram3 box12270_11_gram4
private theorem box12270_11_gram2_checked : box12270_11_gram2.checkToFrom row12270Orientation.signs (fun _ => false) box12270_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12270_11_gram2_run box12270_11_gram2_left_eq box12270_11_gram2_right_eq box12270_11_gram3_checked box12270_11_gram4_checked

private def box12270_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_11_gram1_right.bind (run row12270Orientation.signs 8 0x40316174439161a9a697a19461949174))).map Grid.toRows)
private def box12270_11_gram5_run0 : Option (Grid 12) := box12270_11_gram5_run0Rows.map Grid.ofRows
private theorem box12270_11_gram5_run0_eq : (box12270_11_gram1_right.bind (run row12270Orientation.signs 8 0x40316174439161a9a697a19461949174)) = box12270_11_gram5_run0 := by decide +kernel

private theorem box12270_11_gram5_run : box12270_11_gram1_right.bind (run row12270Orientation.signs 8 0x40316174439161a9a697a19461949174) = box12270_11_gram5_run0 :=
  box12270_11_gram5_run0_eq

private def box12270_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_11_gram5_run0 0 0 3 9 (68639487754870) false).map Grid.toRows)
private def box12270_11_gram5_left : Option (Grid 12) := box12270_11_gram5_leftRows.map Grid.ofRows
private theorem box12270_11_gram5_left_eq : splitChild? row12270Orientation.signs box12270_11_gram5_run0 0 0 3 9 (68639487754870) false = box12270_11_gram5_left := by decide +kernel

private def box12270_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_11_gram5_run0 0 0 3 9 (68639487754870) true).map Grid.toRows)
private def box12270_11_gram5_right : Option (Grid 12) := box12270_11_gram5_rightRows.map Grid.ofRows
private theorem box12270_11_gram5_right_eq : splitChild? row12270Orientation.signs box12270_11_gram5_run0 0 0 3 9 (68639487754870) true = box12270_11_gram5_right := by decide +kernel

private def box12270_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_11_gram5_left.bind (run row12270Orientation.signs 9 0x304143a993a44310403143104031431043a9))).map Grid.toRows)
private def box12270_11_gram6_run0 : Option (Grid 12) := box12270_11_gram6_run0Rows.map Grid.ofRows
private theorem box12270_11_gram6_run0_eq : (box12270_11_gram5_left.bind (run row12270Orientation.signs 9 0x304143a993a44310403143104031431043a9)) = box12270_11_gram6_run0 := by decide +kernel

private theorem box12270_11_gram6_run : box12270_11_gram5_left.bind (run row12270Orientation.signs 9 0x304143a993a44310403143104031431043a9) = box12270_11_gram6_run0 :=
  box12270_11_gram6_run0_eq

def box12270_11_gram6 : Tree 12 := .close 9 0x304143a993a44310403143104031431043a9
private theorem box12270_11_gram6_checked : box12270_11_gram6.checkToFrom row12270Orientation.signs (fun _ => false) box12270_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box12270_11_gram6_run (by decide +kernel)

private def box12270_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_11_gram5_right.bind (run row12270Orientation.signs 27 0x74304310407660747064603140316130431060b963946073403143107064607363714031431040314310b09370934391903140314310))).map Grid.toRows)
private def box12270_11_gram7_run0 : Option (Grid 12) := box12270_11_gram7_run0Rows.map Grid.ofRows
private theorem box12270_11_gram7_run0_eq : (box12270_11_gram5_right.bind (run row12270Orientation.signs 27 0x74304310407660747064603140316130431060b963946073403143107064607363714031431040314310b09370934391903140314310)) = box12270_11_gram7_run0 := by decide +kernel

private theorem box12270_11_gram7_run : box12270_11_gram5_right.bind (run row12270Orientation.signs 27 0x74304310407660747064603140316130431060b963946073403143107064607363714031431040314310b09370934391903140314310) = box12270_11_gram7_run0 :=
  box12270_11_gram7_run0_eq

def box12270_11_gram7 : Tree 12 := .close 27 0x74304310407660747064603140316130431060b963946073403143107064607363714031431040314310b09370934391903140314310
private theorem box12270_11_gram7_checked : box12270_11_gram7.checkToFrom row12270Orientation.signs (fun _ => false) box12270_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box12270_11_gram7_run (by decide +kernel)

def box12270_11_gram5 : Tree 12 := .split 8 0x40316174439161a9a697a19461949174 3 9 (68639487754870) box12270_11_gram6 box12270_11_gram7
private theorem box12270_11_gram5_checked : box12270_11_gram5.checkToFrom row12270Orientation.signs (fun _ => false) box12270_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12270_11_gram5_run box12270_11_gram5_left_eq box12270_11_gram5_right_eq box12270_11_gram6_checked box12270_11_gram7_checked

def box12270_11_gram1 : Tree 12 := .split 0 0x0 7 9 (-131919912123289) box12270_11_gram2 box12270_11_gram5
private theorem box12270_11_gram1_checked : box12270_11_gram1.checkToFrom row12270Orientation.signs (fun _ => false) box12270_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12270_11_gram1_run box12270_11_gram1_left_eq box12270_11_gram1_right_eq box12270_11_gram2_checked box12270_11_gram5_checked

private def box12270_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_11_gram0_right.bind (run row12270Orientation.signs 8 0x61a761a4a19471949174a69391739731))).map Grid.toRows)
private def box12270_11_gram8_run0 : Option (Grid 12) := box12270_11_gram8_run0Rows.map Grid.ofRows
private theorem box12270_11_gram8_run0_eq : (box12270_11_gram0_right.bind (run row12270Orientation.signs 8 0x61a761a4a19471949174a69391739731)) = box12270_11_gram8_run0 := by decide +kernel

private theorem box12270_11_gram8_run : box12270_11_gram0_right.bind (run row12270Orientation.signs 8 0x61a761a4a19471949174a69391739731) = box12270_11_gram8_run0 :=
  box12270_11_gram8_run0_eq

def box12270_11_gram8 : Tree 12 := .close 8 0x61a761a4a19471949174a69391739731
private theorem box12270_11_gram8_checked : box12270_11_gram8.checkToFrom row12270Orientation.signs (fun _ => false) box12270_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box12270_11_gram8_run (by decide +kernel)

def box12270_11_gram0 : Tree 12 := .split 19 0x612091a4a1942130321091a4a1942130321091a4a1942130321097b691a4a194b05221303210 3 9 (110690814025283) box12270_11_gram1 box12270_11_gram8
private theorem box12270_11_gram0_checked : box12270_11_gram0.checkToFrom row12270Orientation.signs (fun _ => false) box12270_11_start = true :=
  Tree.checkToFrom_split_eq box12270_11_gram0_run box12270_11_gram0_left_eq box12270_11_gram0_right_eq box12270_11_gram1_checked box12270_11_gram8_checked

def box12270_11 : CoherenceTree 12 := .box box12270_11_gram0

theorem box12270_11_checked : box12270_11.withAngles row12270Pattern row12270Orientation.signs row12270Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12270Pattern) (s := row12270Orientation.signs) (cuts := row12270Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12270_11_gram0)
    box12270_11_start_eq box12270_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
