module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box14.Bounds

/-! # Gram checks for row 17549 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17549_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_gram0_left.bind (run row17549Orientation.signs 26 0x2154426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2426564b26452426564b2))).map Grid.toRows)
private def box17549_14_gram1_run0 : Option (Grid 12) := box17549_14_gram1_run0Rows.map Grid.ofRows
private theorem box17549_14_gram1_run0_eq : (box17549_14_gram0_left.bind (run row17549Orientation.signs 26 0x2154426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2426564b26452426564b2)) = box17549_14_gram1_run0 := by decide +kernel

private theorem box17549_14_gram1_run : box17549_14_gram0_left.bind (run row17549Orientation.signs 26 0x2154426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2426564b26452426564b2) = box17549_14_gram1_run0 :=
  box17549_14_gram1_run0_eq

private def box17549_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram1_run0 0 0 1 2 (84641751944285) false).map Grid.toRows)
private def box17549_14_gram1_left : Option (Grid 12) := box17549_14_gram1_leftRows.map Grid.ofRows
private theorem box17549_14_gram1_left_eq : splitChild? row17549Orientation.signs box17549_14_gram1_run0 0 0 1 2 (84641751944285) false = box17549_14_gram1_left := by decide +kernel

private def box17549_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram1_run0 0 0 1 2 (84641751944285) true).map Grid.toRows)
private def box17549_14_gram1_right : Option (Grid 12) := box17549_14_gram1_rightRows.map Grid.ofRows
private theorem box17549_14_gram1_right_eq : splitChild? row17549Orientation.signs box17549_14_gram1_run0 0 0 1 2 (84641751944285) true = box17549_14_gram1_right := by decide +kernel

private def box17549_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_gram1_left.bind (run row17549Orientation.signs 24 0xb152b26121b021b6b06261526052b261b061504140314321502121b551b2b56251626152b2613241b52121b661b26152))).map Grid.toRows)
private def box17549_14_gram2_run0 : Option (Grid 12) := box17549_14_gram2_run0Rows.map Grid.ofRows
private theorem box17549_14_gram2_run0_eq : (box17549_14_gram1_left.bind (run row17549Orientation.signs 24 0xb152b26121b021b6b06261526052b261b061504140314321502121b551b2b56251626152b2613241b52121b661b26152)) = box17549_14_gram2_run0 := by decide +kernel

private theorem box17549_14_gram2_run : box17549_14_gram1_left.bind (run row17549Orientation.signs 24 0xb152b26121b021b6b06261526052b261b061504140314321502121b551b2b56251626152b2613241b52121b661b26152) = box17549_14_gram2_run0 :=
  box17549_14_gram2_run0_eq

def box17549_14_gram2 : Tree 12 := .close 24 0xb152b26121b021b6b06261526052b261b061504140314321502121b551b2b56251626152b2613241b52121b661b26152
private theorem box17549_14_gram2_checked : box17549_14_gram2.checkToFrom row17549Orientation.signs (fun _ => false) box17549_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box17549_14_gram2_run (by decide +kernel)

private def box17549_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_gram1_right.bind (run row17549Orientation.signs 4 0xb162615221303210))).map Grid.toRows)
private def box17549_14_gram3_run0 : Option (Grid 12) := box17549_14_gram3_run0Rows.map Grid.ofRows
private theorem box17549_14_gram3_run0_eq : (box17549_14_gram1_right.bind (run row17549Orientation.signs 4 0xb162615221303210)) = box17549_14_gram3_run0 := by decide +kernel

private theorem box17549_14_gram3_run : box17549_14_gram1_right.bind (run row17549Orientation.signs 4 0xb162615221303210) = box17549_14_gram3_run0 :=
  box17549_14_gram3_run0_eq

def box17549_14_gram3 : Tree 12 := .close 4 0xb162615221303210
private theorem box17549_14_gram3_checked : box17549_14_gram3.checkToFrom row17549Orientation.signs (fun _ => false) box17549_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box17549_14_gram3_run (by decide +kernel)

def box17549_14_gram1 : Tree 12 := .split 26 0x2154426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2426564b26452426564b2 1 2 (84641751944285) box17549_14_gram2 box17549_14_gram3
theorem box17549_14_gram1_checked : box17549_14_gram1.checkToFrom row17549Orientation.signs (fun _ => false) box17549_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box17549_14_gram1_run box17549_14_gram1_left_eq box17549_14_gram1_right_eq box17549_14_gram2_checked box17549_14_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
