module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box17629_1_start : Option (Grid 12) := box17629_1_startRows.map Grid.ofRows
private theorem box17629_1_start_eq : (some (angleStart row17629Pattern row17629Cuts (204526754952379, 205265626766245))) = box17629_1_start := by decide +kernel

private def box17629_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_1_start.bind (run row17629Orientation.signs 22 0x92b0b9609460709540b26142b0426042a185426571a47452b0525142504242b697a5a185a87561b476b2b062))).map Grid.toRows)
private def box17629_1_gram0_run0 : Option (Grid 12) := box17629_1_gram0_run0Rows.map Grid.ofRows
private theorem box17629_1_gram0_run0_eq : (box17629_1_start.bind (run row17629Orientation.signs 22 0x92b0b9609460709540b26142b0426042a185426571a47452b0525142504242b697a5a185a87561b476b2b062)) = box17629_1_gram0_run0 := by decide +kernel

private theorem box17629_1_gram0_run : box17629_1_start.bind (run row17629Orientation.signs 22 0x92b0b9609460709540b26142b0426042a185426571a47452b0525142504242b697a5a185a87561b476b2b062) = box17629_1_gram0_run0 :=
  box17629_1_gram0_run0_eq

private def box17629_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_1_gram0_run0 0 0 4 7 (-131336053845408) false).map Grid.toRows)
private def box17629_1_gram0_left : Option (Grid 12) := box17629_1_gram0_leftRows.map Grid.ofRows
private theorem box17629_1_gram0_left_eq : splitChild? row17629Orientation.signs box17629_1_gram0_run0 0 0 4 7 (-131336053845408) false = box17629_1_gram0_left := by decide +kernel

private def box17629_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_1_gram0_run0 0 0 4 7 (-131336053845408) true).map Grid.toRows)
private def box17629_1_gram0_right : Option (Grid 12) := box17629_1_gram0_rightRows.map Grid.ofRows
private theorem box17629_1_gram0_right_eq : splitChild? row17629Orientation.signs box17629_1_gram0_run0 0 0 4 7 (-131336053845408) true = box17629_1_gram0_right := by decide +kernel

private def box17629_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_1_gram0_left.bind (run row17629Orientation.signs 1 0xb765))).map Grid.toRows)
private def box17629_1_gram1_run0 : Option (Grid 12) := box17629_1_gram1_run0Rows.map Grid.ofRows
private theorem box17629_1_gram1_run0_eq : (box17629_1_gram0_left.bind (run row17629Orientation.signs 1 0xb765)) = box17629_1_gram1_run0 := by decide +kernel

private theorem box17629_1_gram1_run : box17629_1_gram0_left.bind (run row17629Orientation.signs 1 0xb765) = box17629_1_gram1_run0 :=
  box17629_1_gram1_run0_eq

private def box17629_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_1_gram1_run0 0 0 4 7 (-168300840305827) false).map Grid.toRows)
private def box17629_1_gram1_left : Option (Grid 12) := box17629_1_gram1_leftRows.map Grid.ofRows
private theorem box17629_1_gram1_left_eq : splitChild? row17629Orientation.signs box17629_1_gram1_run0 0 0 4 7 (-168300840305827) false = box17629_1_gram1_left := by decide +kernel

private def box17629_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_1_gram1_run0 0 0 4 7 (-168300840305827) true).map Grid.toRows)
private def box17629_1_gram1_right : Option (Grid 12) := box17629_1_gram1_rightRows.map Grid.ofRows
private theorem box17629_1_gram1_right_eq : splitChild? row17629Orientation.signs box17629_1_gram1_run0 0 0 4 7 (-168300840305827) true = box17629_1_gram1_right := by decide +kernel

private def box17629_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_1_gram1_left.bind (run row17629Orientation.signs 27 0x312032b9b39892b72187b795b975987582b497a471a4956492649742b781924074a994a797a5a185a875847571a47462974276427542))).map Grid.toRows)
private def box17629_1_gram2_run0 : Option (Grid 12) := box17629_1_gram2_run0Rows.map Grid.ofRows
private theorem box17629_1_gram2_run0_eq : (box17629_1_gram1_left.bind (run row17629Orientation.signs 27 0x312032b9b39892b72187b795b975987582b497a471a4956492649742b781924074a994a797a5a185a875847571a47462974276427542)) = box17629_1_gram2_run0 := by decide +kernel

private theorem box17629_1_gram2_run : box17629_1_gram1_left.bind (run row17629Orientation.signs 27 0x312032b9b39892b72187b795b975987582b497a471a4956492649742b781924074a994a797a5a185a875847571a47462974276427542) = box17629_1_gram2_run0 :=
  box17629_1_gram2_run0_eq

def box17629_1_gram2 : Tree 12 := .close 27 0x312032b9b39892b72187b795b975987582b497a471a4956492649742b781924074a994a797a5a185a875847571a47462974276427542
private theorem box17629_1_gram2_checked : box17629_1_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box17629_1_gram2_run (by decide +kernel)

private def box17629_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_1_gram1_right.bind (run row17629Orientation.signs 10 0xb97297b092b0b960b09792b6b97570b2b78171a4))).map Grid.toRows)
private def box17629_1_gram3_run0 : Option (Grid 12) := box17629_1_gram3_run0Rows.map Grid.ofRows
private theorem box17629_1_gram3_run0_eq : (box17629_1_gram1_right.bind (run row17629Orientation.signs 10 0xb97297b092b0b960b09792b6b97570b2b78171a4)) = box17629_1_gram3_run0 := by decide +kernel

private theorem box17629_1_gram3_run : box17629_1_gram1_right.bind (run row17629Orientation.signs 10 0xb97297b092b0b960b09792b6b97570b2b78171a4) = box17629_1_gram3_run0 :=
  box17629_1_gram3_run0_eq

def box17629_1_gram3 : Tree 12 := .close 10 0xb97297b092b0b960b09792b6b97570b2b78171a4
private theorem box17629_1_gram3_checked : box17629_1_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box17629_1_gram3_run (by decide +kernel)

def box17629_1_gram1 : Tree 12 := .split 1 0xb765 4 7 (-168300840305827) box17629_1_gram2 box17629_1_gram3
private theorem box17629_1_gram1_checked : box17629_1_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_1_gram1_run box17629_1_gram1_left_eq box17629_1_gram1_right_eq box17629_1_gram2_checked box17629_1_gram3_checked

private def box17629_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_1_gram0_right.bind (run row17629Orientation.signs 6 0x761071b8b765716476427042))).map Grid.toRows)
private def box17629_1_gram4_run0 : Option (Grid 12) := box17629_1_gram4_run0Rows.map Grid.ofRows
private theorem box17629_1_gram4_run0_eq : (box17629_1_gram0_right.bind (run row17629Orientation.signs 6 0x761071b8b765716476427042)) = box17629_1_gram4_run0 := by decide +kernel

private theorem box17629_1_gram4_run : box17629_1_gram0_right.bind (run row17629Orientation.signs 6 0x761071b8b765716476427042) = box17629_1_gram4_run0 :=
  box17629_1_gram4_run0_eq

def box17629_1_gram4 : Tree 12 := .close 6 0x761071b8b765716476427042
private theorem box17629_1_gram4_checked : box17629_1_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_1_gram4_run (by decide +kernel)

def box17629_1_gram0 : Tree 12 := .split 22 0x92b0b9609460709540b26142b0426042a185426571a47452b0525142504242b697a5a185a87561b476b2b062 4 7 (-131336053845408) box17629_1_gram1 box17629_1_gram4
private theorem box17629_1_gram0_checked : box17629_1_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_1_start = true :=
  Tree.checkToFrom_split_eq box17629_1_gram0_run box17629_1_gram0_left_eq box17629_1_gram0_right_eq box17629_1_gram1_checked box17629_1_gram4_checked

def box17629_1 : CoherenceTree 12 := .box box17629_1_gram0

theorem box17629_1_checked : box17629_1.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box17629_1_gram0)
    box17629_1_start_eq box17629_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
