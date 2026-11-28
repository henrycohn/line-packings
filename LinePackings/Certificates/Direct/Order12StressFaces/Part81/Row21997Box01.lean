module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21997 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21997_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21997Pattern row21997Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box21997_1_start : Option (Grid 12) := box21997_1_startRows.map Grid.ofRows
private theorem box21997_1_start_eq : (some (angleStart row21997Pattern row21997Cuts (205265626766245, 206004498580110))) = box21997_1_start := by decide +kernel

private def box21997_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_1_start.bind (run row21997Orientation.signs 16 0x2153718321303210b198738591857185b27595b39583b7532153946021303210))).map Grid.toRows)
private def box21997_1_gram0_run0 : Option (Grid 12) := box21997_1_gram0_run0Rows.map Grid.ofRows
private theorem box21997_1_gram0_run0_eq : (box21997_1_start.bind (run row21997Orientation.signs 16 0x2153718321303210b198738591857185b27595b39583b7532153946021303210)) = box21997_1_gram0_run0 := by decide +kernel

private theorem box21997_1_gram0_run : box21997_1_start.bind (run row21997Orientation.signs 16 0x2153718321303210b198738591857185b27595b39583b7532153946021303210) = box21997_1_gram0_run0 :=
  box21997_1_gram0_run0_eq

private def box21997_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_1_gram0_run0 0 0 1 11 (124537986353181) false).map Grid.toRows)
private def box21997_1_gram0_left : Option (Grid 12) := box21997_1_gram0_leftRows.map Grid.ofRows
private theorem box21997_1_gram0_left_eq : splitChild? row21997Orientation.signs box21997_1_gram0_run0 0 0 1 11 (124537986353181) false = box21997_1_gram0_left := by decide +kernel

private def box21997_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_1_gram0_run0 0 0 1 11 (124537986353181) true).map Grid.toRows)
private def box21997_1_gram0_right : Option (Grid 12) := box21997_1_gram0_rightRows.map Grid.ofRows
private theorem box21997_1_gram0_right_eq : splitChild? row21997Orientation.signs box21997_1_gram0_run0 0 0 1 11 (124537986353181) true = box21997_1_gram0_right := by decide +kernel

private def box21997_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_1_gram0_left.bind (run row21997Orientation.signs 13 0x21b882b381b321b3b13232b1b2312130321021b5b25321303210))).map Grid.toRows)
private def box21997_1_gram1_run0 : Option (Grid 12) := box21997_1_gram1_run0Rows.map Grid.ofRows
private theorem box21997_1_gram1_run0_eq : (box21997_1_gram0_left.bind (run row21997Orientation.signs 13 0x21b882b381b321b3b13232b1b2312130321021b5b25321303210)) = box21997_1_gram1_run0 := by decide +kernel

private theorem box21997_1_gram1_run : box21997_1_gram0_left.bind (run row21997Orientation.signs 13 0x21b882b381b321b3b13232b1b2312130321021b5b25321303210) = box21997_1_gram1_run0 :=
  box21997_1_gram1_run0_eq

def box21997_1_gram1 : Tree 12 := .close 13 0x21b882b381b321b3b13232b1b2312130321021b5b25321303210
private theorem box21997_1_gram1_checked : box21997_1_gram1.checkToFrom row21997Orientation.signs (fun _ => false) box21997_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box21997_1_gram1_run (by decide +kernel)

private def box21997_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_1_gram0_right.bind (run row21997Orientation.signs 16 0xa09690a4a094a06494a0a690a640a097a091a197a0977091719071a9a19791b5))).map Grid.toRows)
private def box21997_1_gram2_run0 : Option (Grid 12) := box21997_1_gram2_run0Rows.map Grid.ofRows
private theorem box21997_1_gram2_run0_eq : (box21997_1_gram0_right.bind (run row21997Orientation.signs 16 0xa09690a4a094a06494a0a690a640a097a091a197a0977091719071a9a19791b5)) = box21997_1_gram2_run0 := by decide +kernel

private theorem box21997_1_gram2_run : box21997_1_gram0_right.bind (run row21997Orientation.signs 16 0xa09690a4a094a06494a0a690a640a097a091a197a0977091719071a9a19791b5) = box21997_1_gram2_run0 :=
  box21997_1_gram2_run0_eq

def box21997_1_gram2 : Tree 12 := .close 16 0xa09690a4a094a06494a0a690a640a097a091a197a0977091719071a9a19791b5
private theorem box21997_1_gram2_checked : box21997_1_gram2.checkToFrom row21997Orientation.signs (fun _ => false) box21997_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box21997_1_gram2_run (by decide +kernel)

def box21997_1_gram0 : Tree 12 := .split 16 0x2153718321303210b198738591857185b27595b39583b7532153946021303210 1 11 (124537986353181) box21997_1_gram1 box21997_1_gram2
private theorem box21997_1_gram0_checked : box21997_1_gram0.checkToFrom row21997Orientation.signs (fun _ => false) box21997_1_start = true :=
  Tree.checkToFrom_split_eq box21997_1_gram0_run box21997_1_gram0_left_eq box21997_1_gram0_right_eq box21997_1_gram1_checked box21997_1_gram2_checked

def box21997_1 : CoherenceTree 12 := .box box21997_1_gram0

theorem box21997_1_checked : box21997_1.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21997Pattern) (s := row21997Orientation.signs) (cuts := row21997Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box21997_1_gram0)
    box21997_1_start_eq box21997_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
