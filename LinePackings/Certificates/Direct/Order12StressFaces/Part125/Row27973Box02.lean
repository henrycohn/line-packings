module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27973_2_start : Option (Grid 12) := box27973_2_startRows.map Grid.ofRows
private theorem box27973_2_start_eq : (some (angleStart row27973Pattern row27973Cuts (204896190859312, 205265626766245))) = box27973_2_start := by decide +kernel

private def box27973_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_2_start.bind (run row27973Orientation.signs 10 0x9163436092406130213085ba94bab4a76042b781))).map Grid.toRows)
private def box27973_2_gram0_run0 : Option (Grid 12) := box27973_2_gram0_run0Rows.map Grid.ofRows
private theorem box27973_2_gram0_run0_eq : (box27973_2_start.bind (run row27973Orientation.signs 10 0x9163436092406130213085ba94bab4a76042b781)) = box27973_2_gram0_run0 := by decide +kernel

private theorem box27973_2_gram0_run : box27973_2_start.bind (run row27973Orientation.signs 10 0x9163436092406130213085ba94bab4a76042b781) = box27973_2_gram0_run0 :=
  box27973_2_gram0_run0_eq

private def box27973_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_2_gram0_run0 0 0 1 9 (110127856692241) false).map Grid.toRows)
private def box27973_2_gram0_left : Option (Grid 12) := box27973_2_gram0_leftRows.map Grid.ofRows
private theorem box27973_2_gram0_left_eq : splitChild? row27973Orientation.signs box27973_2_gram0_run0 0 0 1 9 (110127856692241) false = box27973_2_gram0_left := by decide +kernel

private def box27973_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_2_gram0_run0 0 0 1 9 (110127856692241) true).map Grid.toRows)
private def box27973_2_gram0_right : Option (Grid 12) := box27973_2_gram0_rightRows.map Grid.ofRows
private theorem box27973_2_gram0_right_eq : splitChild? row27973Orientation.signs box27973_2_gram0_run0 0 0 1 9 (110127856692241) true = box27973_2_gram0_right := by decide +kernel

private def box27973_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_2_gram0_left.bind (run row27973Orientation.signs 2 0x918398b1))).map Grid.toRows)
private def box27973_2_gram1_run0 : Option (Grid 12) := box27973_2_gram1_run0Rows.map Grid.ofRows
private theorem box27973_2_gram1_run0_eq : (box27973_2_gram0_left.bind (run row27973Orientation.signs 2 0x918398b1)) = box27973_2_gram1_run0 := by decide +kernel

private theorem box27973_2_gram1_run : box27973_2_gram0_left.bind (run row27973Orientation.signs 2 0x918398b1) = box27973_2_gram1_run0 :=
  box27973_2_gram1_run0_eq

private def box27973_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_2_gram1_run0 0 0 5 9 (-92550790709263) false).map Grid.toRows)
private def box27973_2_gram1_left : Option (Grid 12) := box27973_2_gram1_leftRows.map Grid.ofRows
private theorem box27973_2_gram1_left_eq : splitChild? row27973Orientation.signs box27973_2_gram1_run0 0 0 5 9 (-92550790709263) false = box27973_2_gram1_left := by decide +kernel

private def box27973_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_2_gram1_run0 0 0 5 9 (-92550790709263) true).map Grid.toRows)
private def box27973_2_gram1_right : Option (Grid 12) := box27973_2_gram1_rightRows.map Grid.ofRows
private theorem box27973_2_gram1_right_eq : splitChild? row27973Orientation.signs box27973_2_gram1_run0 0 0 5 9 (-92550790709263) true = box27973_2_gram1_right := by decide +kernel

private def box27973_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_2_gram1_left.bind (run row27973Orientation.signs 10 0x5142425152412130321052962154924052969451))).map Grid.toRows)
private def box27973_2_gram2_run0 : Option (Grid 12) := box27973_2_gram2_run0Rows.map Grid.ofRows
private theorem box27973_2_gram2_run0_eq : (box27973_2_gram1_left.bind (run row27973Orientation.signs 10 0x5142425152412130321052962154924052969451)) = box27973_2_gram2_run0 := by decide +kernel

private theorem box27973_2_gram2_run : box27973_2_gram1_left.bind (run row27973Orientation.signs 10 0x5142425152412130321052962154924052969451) = box27973_2_gram2_run0 :=
  box27973_2_gram2_run0_eq

def box27973_2_gram2 : Tree 12 := .close 10 0x5142425152412130321052962154924052969451
private theorem box27973_2_gram2_checked : box27973_2_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27973_2_gram2_run (by decide +kernel)

private theorem box27973_2_gram3_run : box27973_2_gram1_right.bind (run row27973Orientation.signs 0 0x0) = box27973_2_gram1_right :=
  run_from_zero row27973Orientation.signs 0 box27973_2_gram1_right

private def box27973_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_2_gram1_right 0 0 5 9 (-54689527932953) false).map Grid.toRows)
private def box27973_2_gram3_left : Option (Grid 12) := box27973_2_gram3_leftRows.map Grid.ofRows
private theorem box27973_2_gram3_left_eq : splitChild? row27973Orientation.signs box27973_2_gram1_right 0 0 5 9 (-54689527932953) false = box27973_2_gram3_left := by decide +kernel

private def box27973_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_2_gram1_right 0 0 5 9 (-54689527932953) true).map Grid.toRows)
private def box27973_2_gram3_right : Option (Grid 12) := box27973_2_gram3_rightRows.map Grid.ofRows
private theorem box27973_2_gram3_right_eq : splitChild? row27973Orientation.signs box27973_2_gram1_right 0 0 5 9 (-54689527932953) true = box27973_2_gram3_right := by decide +kernel

private def box27973_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_2_gram3_left.bind (run row27973Orientation.signs 2 0xb365b695))).map Grid.toRows)
private def box27973_2_gram4_run0 : Option (Grid 12) := box27973_2_gram4_run0Rows.map Grid.ofRows
private theorem box27973_2_gram4_run0_eq : (box27973_2_gram3_left.bind (run row27973Orientation.signs 2 0xb365b695)) = box27973_2_gram4_run0 := by decide +kernel

private theorem box27973_2_gram4_run : box27973_2_gram3_left.bind (run row27973Orientation.signs 2 0xb365b695) = box27973_2_gram4_run0 :=
  box27973_2_gram4_run0_eq

private def box27973_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_2_gram4_run0 0 0 1 9 (73787384463799) false).map Grid.toRows)
private def box27973_2_gram4_left : Option (Grid 12) := box27973_2_gram4_leftRows.map Grid.ofRows
private theorem box27973_2_gram4_left_eq : splitChild? row27973Orientation.signs box27973_2_gram4_run0 0 0 1 9 (73787384463799) false = box27973_2_gram4_left := by decide +kernel

private def box27973_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_2_gram4_run0 0 0 1 9 (73787384463799) true).map Grid.toRows)
private def box27973_2_gram4_right : Option (Grid 12) := box27973_2_gram4_rightRows.map Grid.ofRows
private theorem box27973_2_gram4_right_eq : splitChild? row27973Orientation.signs box27973_2_gram4_run0 0 0 1 9 (73787384463799) true = box27973_2_gram4_right := by decide +kernel

private def box27973_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_2_gram4_left.bind (run row27973Orientation.signs 5 0x74a994a797a497b19451))).map Grid.toRows)
private def box27973_2_gram5_run0 : Option (Grid 12) := box27973_2_gram5_run0Rows.map Grid.ofRows
private theorem box27973_2_gram5_run0_eq : (box27973_2_gram4_left.bind (run row27973Orientation.signs 5 0x74a994a797a497b19451)) = box27973_2_gram5_run0 := by decide +kernel

private theorem box27973_2_gram5_run : box27973_2_gram4_left.bind (run row27973Orientation.signs 5 0x74a994a797a497b19451) = box27973_2_gram5_run0 :=
  box27973_2_gram5_run0_eq

def box27973_2_gram5 : Tree 12 := .close 5 0x74a994a797a497b19451
private theorem box27973_2_gram5_checked : box27973_2_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27973_2_gram5_run (by decide +kernel)

private def box27973_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_2_gram4_right.bind (run row27973Orientation.signs 32 0x60545083506363426042643253414031432143602130321060b950b9b0962154b09152412130321060b95296b0652154506243919240213094a7529697a432909460924060b9b08380915091945194319031))).map Grid.toRows)
private def box27973_2_gram6_run0 : Option (Grid 12) := box27973_2_gram6_run0Rows.map Grid.ofRows
private theorem box27973_2_gram6_run0_eq : (box27973_2_gram4_right.bind (run row27973Orientation.signs 32 0x60545083506363426042643253414031432143602130321060b950b9b0962154b09152412130321060b95296b0652154506243919240213094a7529697a432909460924060b9b08380915091945194319031)) = box27973_2_gram6_run0 := by decide +kernel

private def box27973_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_2_gram6_run0.bind (run row27973Orientation.signs 9 0x605450835063634260426432534140314321))).map Grid.toRows)
private def box27973_2_gram6_run32 : Option (Grid 12) := box27973_2_gram6_run32Rows.map Grid.ofRows
private theorem box27973_2_gram6_run32_eq : (box27973_2_gram6_run0.bind (run row27973Orientation.signs 9 0x605450835063634260426432534140314321)) = box27973_2_gram6_run32 := by decide +kernel

private theorem box27973_2_gram6_run : box27973_2_gram4_right.bind (run row27973Orientation.signs 41 0x60545083506363426042643253414031432143602130321060b950b9b0962154b09152412130321060b95296b0652154506243919240213094a7529697a432909460924060b9b08380915091945194319031) = box27973_2_gram6_run32 :=
  run_from_eq row27973Orientation.signs 32 9 0x60545083506363426042643253414031432143602130321060b950b9b0962154b09152412130321060b95296b0652154506243919240213094a7529697a432909460924060b9b08380915091945194319031 box27973_2_gram6_run0_eq (box27973_2_gram6_run32_eq)

def box27973_2_gram6 : Tree 12 := .close 41 0x60545083506363426042643253414031432143602130321060b950b9b0962154b09152412130321060b95296b0652154506243919240213094a7529697a432909460924060b9b08380915091945194319031
private theorem box27973_2_gram6_checked : box27973_2_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27973_2_gram6_run (by decide +kernel)

def box27973_2_gram4 : Tree 12 := .split 2 0xb365b695 1 9 (73787384463799) box27973_2_gram5 box27973_2_gram6
private theorem box27973_2_gram4_checked : box27973_2_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box27973_2_gram4_run box27973_2_gram4_left_eq box27973_2_gram4_right_eq box27973_2_gram5_checked box27973_2_gram6_checked

private def box27973_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_2_gram3_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_2_gram7_run0 : Option (Grid 12) := box27973_2_gram7_run0Rows.map Grid.ofRows
private theorem box27973_2_gram7_run0_eq : (box27973_2_gram3_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_2_gram7_run0 := by decide +kernel

private theorem box27973_2_gram7_run : box27973_2_gram3_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_2_gram7_run0 :=
  box27973_2_gram7_run0_eq

def box27973_2_gram7 : Tree 12 := .close 1 0xb695
private theorem box27973_2_gram7_checked : box27973_2_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box27973_2_gram7_run (by decide +kernel)

def box27973_2_gram3 : Tree 12 := .split 0 0x0 5 9 (-54689527932953) box27973_2_gram4 box27973_2_gram7
private theorem box27973_2_gram3_checked : box27973_2_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_2_gram3_run box27973_2_gram3_left_eq box27973_2_gram3_right_eq box27973_2_gram4_checked box27973_2_gram7_checked

def box27973_2_gram1 : Tree 12 := .split 2 0x918398b1 5 9 (-92550790709263) box27973_2_gram2 box27973_2_gram3
private theorem box27973_2_gram1_checked : box27973_2_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_2_gram1_run box27973_2_gram1_left_eq box27973_2_gram1_right_eq box27973_2_gram2_checked box27973_2_gram3_checked

private def box27973_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_2_gram0_right.bind (run row27973Orientation.signs 14 0x97a49762924076b994a7429797a4924094a797a494a797a4b6919431))).map Grid.toRows)
private def box27973_2_gram8_run0 : Option (Grid 12) := box27973_2_gram8_run0Rows.map Grid.ofRows
private theorem box27973_2_gram8_run0_eq : (box27973_2_gram0_right.bind (run row27973Orientation.signs 14 0x97a49762924076b994a7429797a4924094a797a494a797a4b6919431)) = box27973_2_gram8_run0 := by decide +kernel

private theorem box27973_2_gram8_run : box27973_2_gram0_right.bind (run row27973Orientation.signs 14 0x97a49762924076b994a7429797a4924094a797a494a797a4b6919431) = box27973_2_gram8_run0 :=
  box27973_2_gram8_run0_eq

def box27973_2_gram8 : Tree 12 := .close 14 0x97a49762924076b994a7429797a4924094a797a494a797a4b6919431
private theorem box27973_2_gram8_checked : box27973_2_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box27973_2_gram8_run (by decide +kernel)

def box27973_2_gram0 : Tree 12 := .split 10 0x9163436092406130213085ba94bab4a76042b781 1 9 (110127856692241) box27973_2_gram1 box27973_2_gram8
private theorem box27973_2_gram0_checked : box27973_2_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_2_start = true :=
  Tree.checkToFrom_split_eq box27973_2_gram0_run box27973_2_gram0_left_eq box27973_2_gram0_right_eq box27973_2_gram1_checked box27973_2_gram8_checked

def box27973_2 : CoherenceTree 12 := .box box27973_2_gram0

theorem box27973_2_checked : box27973_2.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27973_2_gram0)
    box27973_2_start_eq box27973_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
