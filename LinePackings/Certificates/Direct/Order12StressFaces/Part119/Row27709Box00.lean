module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box27709_0_start : Option (Grid 12) := box27709_0_startRows.map Grid.ofRows
private theorem box27709_0_start_eq : (some (angleStart row27709Pattern row27709Cuts (203787883138514, 205265626766245))) = box27709_0_start := by decide +kernel

private def box27709_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_0_start.bind (run row27709Orientation.signs 30 0x8230213052103210b296a4b5a1b5b1a598545083805121303210549892b6b296a1b5b1a55083805121303210509892b632a6a1b5b195918398535481))).map Grid.toRows)
private def box27709_0_gram0_run0 : Option (Grid 12) := box27709_0_gram0_run0Rows.map Grid.ofRows
private theorem box27709_0_gram0_run0_eq : (box27709_0_start.bind (run row27709Orientation.signs 30 0x8230213052103210b296a4b5a1b5b1a598545083805121303210549892b6b296a1b5b1a55083805121303210509892b632a6a1b5b195918398535481)) = box27709_0_gram0_run0 := by decide +kernel

private theorem box27709_0_gram0_run : box27709_0_start.bind (run row27709Orientation.signs 30 0x8230213052103210b296a4b5a1b5b1a598545083805121303210549892b6b296a1b5b1a55083805121303210509892b632a6a1b5b195918398535481) = box27709_0_gram0_run0 :=
  box27709_0_gram0_run0_eq

private def box27709_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_0_gram0_run0 0 0 1 11 (82486803110657) false).map Grid.toRows)
private def box27709_0_gram0_left : Option (Grid 12) := box27709_0_gram0_leftRows.map Grid.ofRows
private theorem box27709_0_gram0_left_eq : splitChild? row27709Orientation.signs box27709_0_gram0_run0 0 0 1 11 (82486803110657) false = box27709_0_gram0_left := by decide +kernel

private def box27709_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_0_gram0_run0 0 0 1 11 (82486803110657) true).map Grid.toRows)
private def box27709_0_gram0_right : Option (Grid 12) := box27709_0_gram0_rightRows.map Grid.ofRows
private theorem box27709_0_gram0_right_eq : splitChild? row27709Orientation.signs box27709_0_gram0_run0 0 0 1 11 (82486803110657) true = box27709_0_gram0_right := by decide +kernel

private def box27709_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_0_gram0_left.bind (run row27709Orientation.signs 17 0x21b55293529892b6b296b2a18290213092b632a6b296b2a182a1a32192b6a1b5b2a1))).map Grid.toRows)
private def box27709_0_gram1_run0 : Option (Grid 12) := box27709_0_gram1_run0Rows.map Grid.ofRows
private theorem box27709_0_gram1_run0_eq : (box27709_0_gram0_left.bind (run row27709Orientation.signs 17 0x21b55293529892b6b296b2a18290213092b632a6b296b2a182a1a32192b6a1b5b2a1)) = box27709_0_gram1_run0 := by decide +kernel

private theorem box27709_0_gram1_run : box27709_0_gram0_left.bind (run row27709Orientation.signs 17 0x21b55293529892b6b296b2a18290213092b632a6b296b2a182a1a32192b6a1b5b2a1) = box27709_0_gram1_run0 :=
  box27709_0_gram1_run0_eq

def box27709_0_gram1 : Tree 12 := .close 17 0x21b55293529892b6b296b2a18290213092b632a6b296b2a182a1a32192b6a1b5b2a1
private theorem box27709_0_gram1_checked : box27709_0_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box27709_0_gram1_run (by decide +kernel)

private def box27709_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_0_gram0_right.bind (run row27709Orientation.signs 3 0xa481a451a1b5))).map Grid.toRows)
private def box27709_0_gram2_run0 : Option (Grid 12) := box27709_0_gram2_run0Rows.map Grid.ofRows
private theorem box27709_0_gram2_run0_eq : (box27709_0_gram0_right.bind (run row27709Orientation.signs 3 0xa481a451a1b5)) = box27709_0_gram2_run0 := by decide +kernel

private theorem box27709_0_gram2_run : box27709_0_gram0_right.bind (run row27709Orientation.signs 3 0xa481a451a1b5) = box27709_0_gram2_run0 :=
  box27709_0_gram2_run0_eq

def box27709_0_gram2 : Tree 12 := .close 3 0xa481a451a1b5
private theorem box27709_0_gram2_checked : box27709_0_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box27709_0_gram2_run (by decide +kernel)

def box27709_0_gram0 : Tree 12 := .split 30 0x8230213052103210b296a4b5a1b5b1a598545083805121303210549892b6b296a1b5b1a55083805121303210509892b632a6a1b5b195918398535481 1 11 (82486803110657) box27709_0_gram1 box27709_0_gram2
private theorem box27709_0_gram0_checked : box27709_0_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_0_start = true :=
  Tree.checkToFrom_split_eq box27709_0_gram0_run box27709_0_gram0_left_eq box27709_0_gram0_right_eq box27709_0_gram1_checked box27709_0_gram2_checked

def box27709_0 : CoherenceTree 12 := .box box27709_0_gram0

theorem box27709_0_checked : box27709_0.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box27709_0_gram0)
    box27709_0_start_eq box27709_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
