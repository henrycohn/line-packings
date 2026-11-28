module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box00.Bounds

/-! # Gram checks for row 27029 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram0_left.bind (run row27029Orientation.signs 9 0xa051a153a0537031a3b873b8a3b5b753b153))).map Grid.toRows)
private def box27029_0_gram1_run0 : Option (Grid 12) := box27029_0_gram1_run0Rows.map Grid.ofRows
private theorem box27029_0_gram1_run0_eq : (box27029_0_gram0_left.bind (run row27029Orientation.signs 9 0xa051a153a0537031a3b873b8a3b5b753b153)) = box27029_0_gram1_run0 := by decide +kernel

private theorem box27029_0_gram1_run : box27029_0_gram0_left.bind (run row27029Orientation.signs 9 0xa051a153a0537031a3b873b8a3b5b753b153) = box27029_0_gram1_run0 :=
  box27029_0_gram1_run0_eq

private def box27029_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram1_run0 0 0 1 11 (95957887853722) false).map Grid.toRows)
private def box27029_0_gram1_left : Option (Grid 12) := box27029_0_gram1_leftRows.map Grid.ofRows
private theorem box27029_0_gram1_left_eq : splitChild? row27029Orientation.signs box27029_0_gram1_run0 0 0 1 11 (95957887853722) false = box27029_0_gram1_left := by decide +kernel

private def box27029_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram1_run0 0 0 1 11 (95957887853722) true).map Grid.toRows)
private def box27029_0_gram1_right : Option (Grid 12) := box27029_0_gram1_rightRows.map Grid.ofRows
private theorem box27029_0_gram1_right_eq : splitChild? row27029Orientation.signs box27029_0_gram1_run0 0 0 1 11 (95957887853722) true = box27029_0_gram1_right := by decide +kernel

private def box27029_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram1_left.bind (run row27029Orientation.signs 9 0xa341a175a4737431741073b871b5b781b751))).map Grid.toRows)
private def box27029_0_gram2_run0 : Option (Grid 12) := box27029_0_gram2_run0Rows.map Grid.ofRows
private theorem box27029_0_gram2_run0_eq : (box27029_0_gram1_left.bind (run row27029Orientation.signs 9 0xa341a175a4737431741073b871b5b781b751)) = box27029_0_gram2_run0 := by decide +kernel

private theorem box27029_0_gram2_run : box27029_0_gram1_left.bind (run row27029Orientation.signs 9 0xa341a175a4737431741073b871b5b781b751) = box27029_0_gram2_run0 :=
  box27029_0_gram2_run0_eq

def box27029_0_gram2 : Tree 12 := .close 9 0xa341a175a4737431741073b871b5b781b751
private theorem box27029_0_gram2_checked : box27029_0_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram2_run (by decide +kernel)

private def box27029_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram1_right.bind (run row27029Orientation.signs 7 0xa431a143a341a4b0b043b051b431))).map Grid.toRows)
private def box27029_0_gram3_run0 : Option (Grid 12) := box27029_0_gram3_run0Rows.map Grid.ofRows
private theorem box27029_0_gram3_run0_eq : (box27029_0_gram1_right.bind (run row27029Orientation.signs 7 0xa431a143a341a4b0b043b051b431)) = box27029_0_gram3_run0 := by decide +kernel

private theorem box27029_0_gram3_run : box27029_0_gram1_right.bind (run row27029Orientation.signs 7 0xa431a143a341a4b0b043b051b431) = box27029_0_gram3_run0 :=
  box27029_0_gram3_run0_eq

def box27029_0_gram3 : Tree 12 := .close 7 0xa431a143a341a4b0b043b051b431
private theorem box27029_0_gram3_checked : box27029_0_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram3_run (by decide +kernel)

def box27029_0_gram1 : Tree 12 := .split 9 0xa051a153a0537031a3b873b8a3b5b753b153 1 11 (95957887853722) box27029_0_gram2 box27029_0_gram3
theorem box27029_0_gram1_checked : box27029_0_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram1_run box27029_0_gram1_left_eq box27029_0_gram1_right_eq box27029_0_gram2_checked box27029_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
