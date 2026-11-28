module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box27709_1_start : Option (Grid 12) := box27709_1_startRows.map Grid.ofRows
private theorem box27709_1_start_eq : (some (angleStart row27709Pattern row27709Cuts (205265626766245, 206004498580110))) = box27709_1_start := by decide +kernel

private def box27709_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_1_start.bind (run row27709Orientation.signs 22 0x21303210b296b1a52130321092b6b296a1b5b1a5a1b5b1a52130321092b632a6b296a1b5b195918598532130))).map Grid.toRows)
private def box27709_1_gram0_run0 : Option (Grid 12) := box27709_1_gram0_run0Rows.map Grid.ofRows
private theorem box27709_1_gram0_run0_eq : (box27709_1_start.bind (run row27709Orientation.signs 22 0x21303210b296b1a52130321092b6b296a1b5b1a5a1b5b1a52130321092b632a6b296a1b5b195918598532130)) = box27709_1_gram0_run0 := by decide +kernel

private theorem box27709_1_gram0_run : box27709_1_start.bind (run row27709Orientation.signs 22 0x21303210b296b1a52130321092b6b296a1b5b1a5a1b5b1a52130321092b632a6b296a1b5b195918598532130) = box27709_1_gram0_run0 :=
  box27709_1_gram0_run0_eq

private def box27709_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_1_gram0_run0 0 0 1 11 (84745868785860) false).map Grid.toRows)
private def box27709_1_gram0_left : Option (Grid 12) := box27709_1_gram0_leftRows.map Grid.ofRows
private theorem box27709_1_gram0_left_eq : splitChild? row27709Orientation.signs box27709_1_gram0_run0 0 0 1 11 (84745868785860) false = box27709_1_gram0_left := by decide +kernel

private def box27709_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_1_gram0_run0 0 0 1 11 (84745868785860) true).map Grid.toRows)
private def box27709_1_gram0_right : Option (Grid 12) := box27709_1_gram0_rightRows.map Grid.ofRows
private theorem box27709_1_gram0_right_eq : splitChild? row27709Orientation.signs box27709_1_gram0_run0 0 0 1 11 (84745868785860) true = box27709_1_gram0_right := by decide +kernel

private def box27709_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_1_gram0_left.bind (run row27709Orientation.signs 32 0x917297429732913242b12130321042b973a892b632a6b29671b4b1a2a2b1b2a1a3212130a38792b632a6b296a1b5b1a5a1b2b2a1a3212130321073a8a38792b632a6b296a321213073a892b632a6b2a1a321a1b5))).map Grid.toRows)
private def box27709_1_gram1_run0 : Option (Grid 12) := box27709_1_gram1_run0Rows.map Grid.ofRows
private theorem box27709_1_gram1_run0_eq : (box27709_1_gram0_left.bind (run row27709Orientation.signs 32 0x917297429732913242b12130321042b973a892b632a6b29671b4b1a2a2b1b2a1a3212130a38792b632a6b296a1b5b1a5a1b2b2a1a3212130321073a8a38792b632a6b296a321213073a892b632a6b2a1a321a1b5)) = box27709_1_gram1_run0 := by decide +kernel

private def box27709_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_1_gram1_run0.bind (run row27709Orientation.signs 10 0x917297429732913242b12130321042b973a892b6))).map Grid.toRows)
private def box27709_1_gram1_run32 : Option (Grid 12) := box27709_1_gram1_run32Rows.map Grid.ofRows
private theorem box27709_1_gram1_run32_eq : (box27709_1_gram1_run0.bind (run row27709Orientation.signs 10 0x917297429732913242b12130321042b973a892b6)) = box27709_1_gram1_run32 := by decide +kernel

private theorem box27709_1_gram1_run : box27709_1_gram0_left.bind (run row27709Orientation.signs 42 0x917297429732913242b12130321042b973a892b632a6b29671b4b1a2a2b1b2a1a3212130a38792b632a6b296a1b5b1a5a1b2b2a1a3212130321073a8a38792b632a6b296a321213073a892b632a6b2a1a321a1b5) = box27709_1_gram1_run32 :=
  run_from_eq row27709Orientation.signs 32 10 0x917297429732913242b12130321042b973a892b632a6b29671b4b1a2a2b1b2a1a3212130a38792b632a6b296a1b5b1a5a1b2b2a1a3212130321073a8a38792b632a6b296a321213073a892b632a6b2a1a321a1b5 box27709_1_gram1_run0_eq (box27709_1_gram1_run32_eq)

def box27709_1_gram1 : Tree 12 := .close 42 0x917297429732913242b12130321042b973a892b632a6b29671b4b1a2a2b1b2a1a3212130a38792b632a6b296a1b5b1a5a1b2b2a1a3212130321073a8a38792b632a6b296a321213073a892b632a6b2a1a321a1b5
private theorem box27709_1_gram1_checked : box27709_1_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box27709_1_gram1_run (by decide +kernel)

private def box27709_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_1_gram0_right.bind (run row27709Orientation.signs 13 0x61a2a281a271827181ba71ba61ba61b9b1a871a8a1b591b4b851))).map Grid.toRows)
private def box27709_1_gram2_run0 : Option (Grid 12) := box27709_1_gram2_run0Rows.map Grid.ofRows
private theorem box27709_1_gram2_run0_eq : (box27709_1_gram0_right.bind (run row27709Orientation.signs 13 0x61a2a281a271827181ba71ba61ba61b9b1a871a8a1b591b4b851)) = box27709_1_gram2_run0 := by decide +kernel

private theorem box27709_1_gram2_run : box27709_1_gram0_right.bind (run row27709Orientation.signs 13 0x61a2a281a271827181ba71ba61ba61b9b1a871a8a1b591b4b851) = box27709_1_gram2_run0 :=
  box27709_1_gram2_run0_eq

def box27709_1_gram2 : Tree 12 := .close 13 0x61a2a281a271827181ba71ba61ba61b9b1a871a8a1b591b4b851
private theorem box27709_1_gram2_checked : box27709_1_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box27709_1_gram2_run (by decide +kernel)

def box27709_1_gram0 : Tree 12 := .split 22 0x21303210b296b1a52130321092b6b296a1b5b1a5a1b5b1a52130321092b632a6b296a1b5b195918598532130 1 11 (84745868785860) box27709_1_gram1 box27709_1_gram2
private theorem box27709_1_gram0_checked : box27709_1_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_1_start = true :=
  Tree.checkToFrom_split_eq box27709_1_gram0_run box27709_1_gram0_left_eq box27709_1_gram0_right_eq box27709_1_gram1_checked box27709_1_gram2_checked

def box27709_1 : CoherenceTree 12 := .box box27709_1_gram0

theorem box27709_1_checked : box27709_1.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box27709_1_gram0)
    box27709_1_start_eq box27709_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
