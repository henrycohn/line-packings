module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12270 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12270_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12270Pattern row12270Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12270_10_start : Option (Grid 12) := box12270_10_startRows.map Grid.ofRows
private theorem box12270_10_start_eq : (some (angleStart row12270Pattern row12270Cuts (207851678114774, 208221114021707))) = box12270_10_start := by decide +kernel

private def box12270_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_10_start.bind (run row12270Orientation.signs 14 0x612091a4a1942130321091a4a1942130321091a42130321097b6b052))).map Grid.toRows)
private def box12270_10_gram0_run0 : Option (Grid 12) := box12270_10_gram0_run0Rows.map Grid.ofRows
private theorem box12270_10_gram0_run0_eq : (box12270_10_start.bind (run row12270Orientation.signs 14 0x612091a4a1942130321091a4a1942130321091a42130321097b6b052)) = box12270_10_gram0_run0 := by decide +kernel

private theorem box12270_10_gram0_run : box12270_10_start.bind (run row12270Orientation.signs 14 0x612091a4a1942130321091a4a1942130321091a42130321097b6b052) = box12270_10_gram0_run0 :=
  box12270_10_gram0_run0_eq

private def box12270_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_10_gram0_run0 0 0 3 9 (110216407776790) false).map Grid.toRows)
private def box12270_10_gram0_left : Option (Grid 12) := box12270_10_gram0_leftRows.map Grid.ofRows
private theorem box12270_10_gram0_left_eq : splitChild? row12270Orientation.signs box12270_10_gram0_run0 0 0 3 9 (110216407776790) false = box12270_10_gram0_left := by decide +kernel

private def box12270_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_10_gram0_run0 0 0 3 9 (110216407776790) true).map Grid.toRows)
private def box12270_10_gram0_right : Option (Grid 12) := box12270_10_gram0_rightRows.map Grid.ofRows
private theorem box12270_10_gram0_right_eq : splitChild? row12270Orientation.signs box12270_10_gram0_run0 0 0 3 9 (110216407776790) true = box12270_10_gram0_right := by decide +kernel

private theorem box12270_10_gram1_run : box12270_10_gram0_left.bind (run row12270Orientation.signs 0 0x0) = box12270_10_gram0_left :=
  run_from_zero row12270Orientation.signs 0 box12270_10_gram0_left

private def box12270_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_10_gram0_left 0 0 7 9 (-131280148111517) false).map Grid.toRows)
private def box12270_10_gram1_left : Option (Grid 12) := box12270_10_gram1_leftRows.map Grid.ofRows
private theorem box12270_10_gram1_left_eq : splitChild? row12270Orientation.signs box12270_10_gram0_left 0 0 7 9 (-131280148111517) false = box12270_10_gram1_left := by decide +kernel

private def box12270_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_10_gram0_left 0 0 7 9 (-131280148111517) true).map Grid.toRows)
private def box12270_10_gram1_right : Option (Grid 12) := box12270_10_gram1_rightRows.map Grid.ofRows
private theorem box12270_10_gram1_right_eq : splitChild? row12270Orientation.signs box12270_10_gram0_left 0 0 7 9 (-131280148111517) true = box12270_10_gram1_right := by decide +kernel

private theorem box12270_10_gram2_run : box12270_10_gram1_left.bind (run row12270Orientation.signs 0 0x0) = box12270_10_gram1_left :=
  run_from_zero row12270Orientation.signs 0 box12270_10_gram1_left

private def box12270_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_10_gram1_left 0 0 3 9 (67856189090944) false).map Grid.toRows)
private def box12270_10_gram2_left : Option (Grid 12) := box12270_10_gram2_leftRows.map Grid.ofRows
private theorem box12270_10_gram2_left_eq : splitChild? row12270Orientation.signs box12270_10_gram1_left 0 0 3 9 (67856189090944) false = box12270_10_gram2_left := by decide +kernel

private def box12270_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_10_gram1_left 0 0 3 9 (67856189090944) true).map Grid.toRows)
private def box12270_10_gram2_right : Option (Grid 12) := box12270_10_gram2_rightRows.map Grid.ofRows
private theorem box12270_10_gram2_right_eq : splitChild? row12270Orientation.signs box12270_10_gram1_left 0 0 3 9 (67856189090944) true = box12270_10_gram2_right := by decide +kernel

private def box12270_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_10_gram2_left.bind (run row12270Orientation.signs 9 0x431043a993a44031431040314310403143a9))).map Grid.toRows)
private def box12270_10_gram3_run0 : Option (Grid 12) := box12270_10_gram3_run0Rows.map Grid.ofRows
private theorem box12270_10_gram3_run0_eq : (box12270_10_gram2_left.bind (run row12270Orientation.signs 9 0x431043a993a44031431040314310403143a9)) = box12270_10_gram3_run0 := by decide +kernel

private theorem box12270_10_gram3_run : box12270_10_gram2_left.bind (run row12270Orientation.signs 9 0x431043a993a44031431040314310403143a9) = box12270_10_gram3_run0 :=
  box12270_10_gram3_run0_eq

def box12270_10_gram3 : Tree 12 := .close 9 0x431043a993a44031431040314310403143a9
private theorem box12270_10_gram3_checked : box12270_10_gram3.checkToFrom row12270Orientation.signs (fun _ => false) box12270_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box12270_10_gram3_run (by decide +kernel)

private def box12270_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_10_gram2_right.bind (run row12270Orientation.signs 3 0x91a4a1949173))).map Grid.toRows)
private def box12270_10_gram4_run0 : Option (Grid 12) := box12270_10_gram4_run0Rows.map Grid.ofRows
private theorem box12270_10_gram4_run0_eq : (box12270_10_gram2_right.bind (run row12270Orientation.signs 3 0x91a4a1949173)) = box12270_10_gram4_run0 := by decide +kernel

private theorem box12270_10_gram4_run : box12270_10_gram2_right.bind (run row12270Orientation.signs 3 0x91a4a1949173) = box12270_10_gram4_run0 :=
  box12270_10_gram4_run0_eq

def box12270_10_gram4 : Tree 12 := .close 3 0x91a4a1949173
private theorem box12270_10_gram4_checked : box12270_10_gram4.checkToFrom row12270Orientation.signs (fun _ => false) box12270_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box12270_10_gram4_run (by decide +kernel)

def box12270_10_gram2 : Tree 12 := .split 0 0x0 3 9 (67856189090944) box12270_10_gram3 box12270_10_gram4
private theorem box12270_10_gram2_checked : box12270_10_gram2.checkToFrom row12270Orientation.signs (fun _ => false) box12270_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12270_10_gram2_run box12270_10_gram2_left_eq box12270_10_gram2_right_eq box12270_10_gram3_checked box12270_10_gram4_checked

private def box12270_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_10_gram1_right.bind (run row12270Orientation.signs 6 0x6174439161a9a69761949174))).map Grid.toRows)
private def box12270_10_gram5_run0 : Option (Grid 12) := box12270_10_gram5_run0Rows.map Grid.ofRows
private theorem box12270_10_gram5_run0_eq : (box12270_10_gram1_right.bind (run row12270Orientation.signs 6 0x6174439161a9a69761949174)) = box12270_10_gram5_run0 := by decide +kernel

private theorem box12270_10_gram5_run : box12270_10_gram1_right.bind (run row12270Orientation.signs 6 0x6174439161a9a69761949174) = box12270_10_gram5_run0 :=
  box12270_10_gram5_run0_eq

private def box12270_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_10_gram5_run0 0 0 3 9 (67856189090944) false).map Grid.toRows)
private def box12270_10_gram5_left : Option (Grid 12) := box12270_10_gram5_leftRows.map Grid.ofRows
private theorem box12270_10_gram5_left_eq : splitChild? row12270Orientation.signs box12270_10_gram5_run0 0 0 3 9 (67856189090944) false = box12270_10_gram5_left := by decide +kernel

private def box12270_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_10_gram5_run0 0 0 3 9 (67856189090944) true).map Grid.toRows)
private def box12270_10_gram5_right : Option (Grid 12) := box12270_10_gram5_rightRows.map Grid.ofRows
private theorem box12270_10_gram5_right_eq : splitChild? row12270Orientation.signs box12270_10_gram5_run0 0 0 3 9 (67856189090944) true = box12270_10_gram5_right := by decide +kernel

private def box12270_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_10_gram5_left.bind (run row12270Orientation.signs 9 0x94a34310a394403143104031431043a94031))).map Grid.toRows)
private def box12270_10_gram6_run0 : Option (Grid 12) := box12270_10_gram6_run0Rows.map Grid.ofRows
private theorem box12270_10_gram6_run0_eq : (box12270_10_gram5_left.bind (run row12270Orientation.signs 9 0x94a34310a394403143104031431043a94031)) = box12270_10_gram6_run0 := by decide +kernel

private theorem box12270_10_gram6_run : box12270_10_gram5_left.bind (run row12270Orientation.signs 9 0x94a34310a394403143104031431043a94031) = box12270_10_gram6_run0 :=
  box12270_10_gram6_run0_eq

def box12270_10_gram6 : Tree 12 := .close 9 0x94a34310a394403143104031431043a94031
private theorem box12270_10_gram6_checked : box12270_10_gram6.checkToFrom row12270Orientation.signs (fun _ => false) box12270_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box12270_10_gram6_run (by decide +kernel)

private def box12270_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_10_gram5_right.bind (run row12270Orientation.signs 28 0x407660747064603140316130431060b9b0a76394a084706484936073403143107064607363714031431040314310a0937093439190314031))).map Grid.toRows)
private def box12270_10_gram7_run0 : Option (Grid 12) := box12270_10_gram7_run0Rows.map Grid.ofRows
private theorem box12270_10_gram7_run0_eq : (box12270_10_gram5_right.bind (run row12270Orientation.signs 28 0x407660747064603140316130431060b9b0a76394a084706484936073403143107064607363714031431040314310a0937093439190314031)) = box12270_10_gram7_run0 := by decide +kernel

private theorem box12270_10_gram7_run : box12270_10_gram5_right.bind (run row12270Orientation.signs 28 0x407660747064603140316130431060b9b0a76394a084706484936073403143107064607363714031431040314310a0937093439190314031) = box12270_10_gram7_run0 :=
  box12270_10_gram7_run0_eq

def box12270_10_gram7 : Tree 12 := .close 28 0x407660747064603140316130431060b9b0a76394a084706484936073403143107064607363714031431040314310a0937093439190314031
private theorem box12270_10_gram7_checked : box12270_10_gram7.checkToFrom row12270Orientation.signs (fun _ => false) box12270_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box12270_10_gram7_run (by decide +kernel)

def box12270_10_gram5 : Tree 12 := .split 6 0x6174439161a9a69761949174 3 9 (67856189090944) box12270_10_gram6 box12270_10_gram7
private theorem box12270_10_gram5_checked : box12270_10_gram5.checkToFrom row12270Orientation.signs (fun _ => false) box12270_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12270_10_gram5_run box12270_10_gram5_left_eq box12270_10_gram5_right_eq box12270_10_gram6_checked box12270_10_gram7_checked

def box12270_10_gram1 : Tree 12 := .split 0 0x0 7 9 (-131280148111517) box12270_10_gram2 box12270_10_gram5
private theorem box12270_10_gram1_checked : box12270_10_gram1.checkToFrom row12270Orientation.signs (fun _ => false) box12270_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12270_10_gram1_run box12270_10_gram1_left_eq box12270_10_gram1_right_eq box12270_10_gram2_checked box12270_10_gram5_checked

private def box12270_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_10_gram0_right.bind (run row12270Orientation.signs 8 0x61a761a4a19471949174a69391739731))).map Grid.toRows)
private def box12270_10_gram8_run0 : Option (Grid 12) := box12270_10_gram8_run0Rows.map Grid.ofRows
private theorem box12270_10_gram8_run0_eq : (box12270_10_gram0_right.bind (run row12270Orientation.signs 8 0x61a761a4a19471949174a69391739731)) = box12270_10_gram8_run0 := by decide +kernel

private theorem box12270_10_gram8_run : box12270_10_gram0_right.bind (run row12270Orientation.signs 8 0x61a761a4a19471949174a69391739731) = box12270_10_gram8_run0 :=
  box12270_10_gram8_run0_eq

def box12270_10_gram8 : Tree 12 := .close 8 0x61a761a4a19471949174a69391739731
private theorem box12270_10_gram8_checked : box12270_10_gram8.checkToFrom row12270Orientation.signs (fun _ => false) box12270_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box12270_10_gram8_run (by decide +kernel)

def box12270_10_gram0 : Tree 12 := .split 14 0x612091a4a1942130321091a4a1942130321091a42130321097b6b052 3 9 (110216407776790) box12270_10_gram1 box12270_10_gram8
private theorem box12270_10_gram0_checked : box12270_10_gram0.checkToFrom row12270Orientation.signs (fun _ => false) box12270_10_start = true :=
  Tree.checkToFrom_split_eq box12270_10_gram0_run box12270_10_gram0_left_eq box12270_10_gram0_right_eq box12270_10_gram1_checked box12270_10_gram8_checked

def box12270_10 : CoherenceTree 12 := .box box12270_10_gram0

theorem box12270_10_checked : box12270_10.withAngles row12270Pattern row12270Orientation.signs row12270Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12270Pattern) (s := row12270Orientation.signs) (cuts := row12270Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12270_10_gram0)
    box12270_10_start_eq box12270_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
