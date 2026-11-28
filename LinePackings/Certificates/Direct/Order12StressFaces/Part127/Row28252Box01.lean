module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28252 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28252_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28252Pattern row28252Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box28252_1_start : Option (Grid 12) := box28252_1_startRows.map Grid.ofRows
private theorem box28252_1_start_eq : (some (angleStart row28252Pattern row28252Cuts (205265626766245, 206743370393976))) = box28252_1_start := by decide +kernel

private def box28252_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_1_start.bind (run row28252Orientation.signs 15 0xb76375637653526121806198978486b365b3619381439043804382302130))).map Grid.toRows)
private def box28252_1_gram0_run0 : Option (Grid 12) := box28252_1_gram0_run0Rows.map Grid.ofRows
private theorem box28252_1_gram0_run0_eq : (box28252_1_start.bind (run row28252Orientation.signs 15 0xb76375637653526121806198978486b365b3619381439043804382302130)) = box28252_1_gram0_run0 := by decide +kernel

private theorem box28252_1_gram0_run : box28252_1_start.bind (run row28252Orientation.signs 15 0xb76375637653526121806198978486b365b3619381439043804382302130) = box28252_1_gram0_run0 :=
  box28252_1_gram0_run0_eq

private def box28252_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_1_gram0_run0 0 0 7 11 (-100458035696582) false).map Grid.toRows)
private def box28252_1_gram0_left : Option (Grid 12) := box28252_1_gram0_leftRows.map Grid.ofRows
private theorem box28252_1_gram0_left_eq : splitChild? row28252Orientation.signs box28252_1_gram0_run0 0 0 7 11 (-100458035696582) false = box28252_1_gram0_left := by decide +kernel

private def box28252_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_1_gram0_run0 0 0 7 11 (-100458035696582) true).map Grid.toRows)
private def box28252_1_gram0_right : Option (Grid 12) := box28252_1_gram0_rightRows.map Grid.ofRows
private theorem box28252_1_gram0_right_eq : splitChild? row28252Orientation.signs box28252_1_gram0_run0 0 0 7 11 (-100458035696582) true = box28252_1_gram0_right := by decide +kernel

private def box28252_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_1_gram0_left.bind (run row28252Orientation.signs 3 0xb37575b3b753))).map Grid.toRows)
private def box28252_1_gram1_run0 : Option (Grid 12) := box28252_1_gram1_run0Rows.map Grid.ofRows
private theorem box28252_1_gram1_run0_eq : (box28252_1_gram0_left.bind (run row28252Orientation.signs 3 0xb37575b3b753)) = box28252_1_gram1_run0 := by decide +kernel

private theorem box28252_1_gram1_run : box28252_1_gram0_left.bind (run row28252Orientation.signs 3 0xb37575b3b753) = box28252_1_gram1_run0 :=
  box28252_1_gram1_run0_eq

def box28252_1_gram1 : Tree 12 := .close 3 0xb37575b3b753
private theorem box28252_1_gram1_checked : box28252_1_gram1.checkToFrom row28252Orientation.signs (fun _ => false) box28252_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box28252_1_gram1_run (by decide +kernel)

private def box28252_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_1_gram0_right.bind (run row28252Orientation.signs 3 0x76b3b763b753))).map Grid.toRows)
private def box28252_1_gram2_run0 : Option (Grid 12) := box28252_1_gram2_run0Rows.map Grid.ofRows
private theorem box28252_1_gram2_run0_eq : (box28252_1_gram0_right.bind (run row28252Orientation.signs 3 0x76b3b763b753)) = box28252_1_gram2_run0 := by decide +kernel

private theorem box28252_1_gram2_run : box28252_1_gram0_right.bind (run row28252Orientation.signs 3 0x76b3b763b753) = box28252_1_gram2_run0 :=
  box28252_1_gram2_run0_eq

private def box28252_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_1_gram2_run0 0 0 2 5 (-15144397090200) false).map Grid.toRows)
private def box28252_1_gram2_left : Option (Grid 12) := box28252_1_gram2_leftRows.map Grid.ofRows
private theorem box28252_1_gram2_left_eq : splitChild? row28252Orientation.signs box28252_1_gram2_run0 0 0 2 5 (-15144397090200) false = box28252_1_gram2_left := by decide +kernel

private def box28252_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_1_gram2_run0 0 0 2 5 (-15144397090200) true).map Grid.toRows)
private def box28252_1_gram2_right : Option (Grid 12) := box28252_1_gram2_rightRows.map Grid.ofRows
private theorem box28252_1_gram2_right_eq : splitChild? row28252Orientation.signs box28252_1_gram2_run0 0 0 2 5 (-15144397090200) true = box28252_1_gram2_right := by decide +kernel

private def box28252_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_1_gram2_left.bind (run row28252Orientation.signs 16 0x87a1874171a971a4a491a981a481a1b5ba81b1987194b9739740706260535021))).map Grid.toRows)
private def box28252_1_gram3_run0 : Option (Grid 12) := box28252_1_gram3_run0Rows.map Grid.ofRows
private theorem box28252_1_gram3_run0_eq : (box28252_1_gram2_left.bind (run row28252Orientation.signs 16 0x87a1874171a971a4a491a981a481a1b5ba81b1987194b9739740706260535021)) = box28252_1_gram3_run0 := by decide +kernel

private theorem box28252_1_gram3_run : box28252_1_gram2_left.bind (run row28252Orientation.signs 16 0x87a1874171a971a4a491a981a481a1b5ba81b1987194b9739740706260535021) = box28252_1_gram3_run0 :=
  box28252_1_gram3_run0_eq

def box28252_1_gram3 : Tree 12 := .close 16 0x87a1874171a971a4a491a981a481a1b5ba81b1987194b9739740706260535021
private theorem box28252_1_gram3_checked : box28252_1_gram3.checkToFrom row28252Orientation.signs (fun _ => false) box28252_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box28252_1_gram3_run (by decide +kernel)

private def box28252_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_1_gram2_right.bind (run row28252Orientation.signs 8 0x32103265216561525261218082303265))).map Grid.toRows)
private def box28252_1_gram4_run0 : Option (Grid 12) := box28252_1_gram4_run0Rows.map Grid.ofRows
private theorem box28252_1_gram4_run0_eq : (box28252_1_gram2_right.bind (run row28252Orientation.signs 8 0x32103265216561525261218082303265)) = box28252_1_gram4_run0 := by decide +kernel

private theorem box28252_1_gram4_run : box28252_1_gram2_right.bind (run row28252Orientation.signs 8 0x32103265216561525261218082303265) = box28252_1_gram4_run0 :=
  box28252_1_gram4_run0_eq

def box28252_1_gram4 : Tree 12 := .close 8 0x32103265216561525261218082303265
private theorem box28252_1_gram4_checked : box28252_1_gram4.checkToFrom row28252Orientation.signs (fun _ => false) box28252_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box28252_1_gram4_run (by decide +kernel)

def box28252_1_gram2 : Tree 12 := .split 3 0x76b3b763b753 2 5 (-15144397090200) box28252_1_gram3 box28252_1_gram4
private theorem box28252_1_gram2_checked : box28252_1_gram2.checkToFrom row28252Orientation.signs (fun _ => false) box28252_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box28252_1_gram2_run box28252_1_gram2_left_eq box28252_1_gram2_right_eq box28252_1_gram3_checked box28252_1_gram4_checked

def box28252_1_gram0 : Tree 12 := .split 15 0xb76375637653526121806198978486b365b3619381439043804382302130 7 11 (-100458035696582) box28252_1_gram1 box28252_1_gram2
private theorem box28252_1_gram0_checked : box28252_1_gram0.checkToFrom row28252Orientation.signs (fun _ => false) box28252_1_start = true :=
  Tree.checkToFrom_split_eq box28252_1_gram0_run box28252_1_gram0_left_eq box28252_1_gram0_right_eq box28252_1_gram1_checked box28252_1_gram2_checked

def box28252_1 : CoherenceTree 12 := .box box28252_1_gram0

theorem box28252_1_checked : box28252_1.withAngles row28252Pattern row28252Orientation.signs row28252Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28252Pattern) (s := row28252Orientation.signs) (cuts := row28252Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box28252_1_gram0)
    box28252_1_start_eq box28252_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
