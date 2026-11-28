module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12270 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12270_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12270Pattern row12270Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12270_1_start : Option (Grid 12) := box12270_1_startRows.map Grid.ofRows
private theorem box12270_1_start_eq : (some (angleStart row12270Pattern row12270Cuts (204526754952379, 204896190859312))) = box12270_1_start := by decide +kernel

private def box12270_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_1_start.bind (run row12270Orientation.signs 10 0x91a4a19461202130321091a4a1942130321097b6))).map Grid.toRows)
private def box12270_1_gram0_run0 : Option (Grid 12) := box12270_1_gram0_run0Rows.map Grid.ofRows
private theorem box12270_1_gram0_run0_eq : (box12270_1_start.bind (run row12270Orientation.signs 10 0x91a4a19461202130321091a4a1942130321097b6)) = box12270_1_gram0_run0 := by decide +kernel

private theorem box12270_1_gram0_run : box12270_1_start.bind (run row12270Orientation.signs 10 0x91a4a19461202130321091a4a1942130321097b6) = box12270_1_gram0_run0 :=
  box12270_1_gram0_run0_eq

private def box12270_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_1_gram0_run0 0 0 3 9 (105781031965478) false).map Grid.toRows)
private def box12270_1_gram0_left : Option (Grid 12) := box12270_1_gram0_leftRows.map Grid.ofRows
private theorem box12270_1_gram0_left_eq : splitChild? row12270Orientation.signs box12270_1_gram0_run0 0 0 3 9 (105781031965478) false = box12270_1_gram0_left := by decide +kernel

private def box12270_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_1_gram0_run0 0 0 3 9 (105781031965478) true).map Grid.toRows)
private def box12270_1_gram0_right : Option (Grid 12) := box12270_1_gram0_rightRows.map Grid.ofRows
private theorem box12270_1_gram0_right_eq : splitChild? row12270Orientation.signs box12270_1_gram0_run0 0 0 3 9 (105781031965478) true = box12270_1_gram0_right := by decide +kernel

private def box12270_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_1_gram0_left.bind (run row12270Orientation.signs 16 0x94a3431093a4a3944031431043a993a4403143104031431040314310403143a9))).map Grid.toRows)
private def box12270_1_gram1_run0 : Option (Grid 12) := box12270_1_gram1_run0Rows.map Grid.ofRows
private theorem box12270_1_gram1_run0_eq : (box12270_1_gram0_left.bind (run row12270Orientation.signs 16 0x94a3431093a4a3944031431043a993a4403143104031431040314310403143a9)) = box12270_1_gram1_run0 := by decide +kernel

private theorem box12270_1_gram1_run : box12270_1_gram0_left.bind (run row12270Orientation.signs 16 0x94a3431093a4a3944031431043a993a4403143104031431040314310403143a9) = box12270_1_gram1_run0 :=
  box12270_1_gram1_run0_eq

def box12270_1_gram1 : Tree 12 := .close 16 0x94a3431093a4a3944031431043a993a4403143104031431040314310403143a9
private theorem box12270_1_gram1_checked : box12270_1_gram1.checkToFrom row12270Orientation.signs (fun _ => false) box12270_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box12270_1_gram1_run (by decide +kernel)

private def box12270_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_1_gram0_right.bind (run row12270Orientation.signs 8 0x61a7a194719461949174a69391739731))).map Grid.toRows)
private def box12270_1_gram2_run0 : Option (Grid 12) := box12270_1_gram2_run0Rows.map Grid.ofRows
private theorem box12270_1_gram2_run0_eq : (box12270_1_gram0_right.bind (run row12270Orientation.signs 8 0x61a7a194719461949174a69391739731)) = box12270_1_gram2_run0 := by decide +kernel

private theorem box12270_1_gram2_run : box12270_1_gram0_right.bind (run row12270Orientation.signs 8 0x61a7a194719461949174a69391739731) = box12270_1_gram2_run0 :=
  box12270_1_gram2_run0_eq

def box12270_1_gram2 : Tree 12 := .close 8 0x61a7a194719461949174a69391739731
private theorem box12270_1_gram2_checked : box12270_1_gram2.checkToFrom row12270Orientation.signs (fun _ => false) box12270_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box12270_1_gram2_run (by decide +kernel)

def box12270_1_gram0 : Tree 12 := .split 10 0x91a4a19461202130321091a4a1942130321097b6 3 9 (105781031965478) box12270_1_gram1 box12270_1_gram2
private theorem box12270_1_gram0_checked : box12270_1_gram0.checkToFrom row12270Orientation.signs (fun _ => false) box12270_1_start = true :=
  Tree.checkToFrom_split_eq box12270_1_gram0_run box12270_1_gram0_left_eq box12270_1_gram0_right_eq box12270_1_gram1_checked box12270_1_gram2_checked

def box12270_1 : CoherenceTree 12 := .box box12270_1_gram0

theorem box12270_1_checked : box12270_1.withAngles row12270Pattern row12270Orientation.signs row12270Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12270Pattern) (s := row12270Orientation.signs) (cuts := row12270Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12270_1_gram0)
    box12270_1_start_eq box12270_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
