module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram750_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731))).map Grid.toRows)
private def box27686_1_gram751_run0 : Option (Grid 12) := box27686_1_gram751_run0Rows.map Grid.ofRows
private theorem box27686_1_gram751_run0_eq : (box27686_1_gram750_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731)) = box27686_1_gram751_run0 := by decide +kernel

private theorem box27686_1_gram751_run : box27686_1_gram750_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731) = box27686_1_gram751_run0 :=
  box27686_1_gram751_run0_eq

private def box27686_1_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram751_run0 0 0 3 7 (131296192493134) false).map Grid.toRows)
private def box27686_1_gram751_left : Option (Grid 12) := box27686_1_gram751_leftRows.map Grid.ofRows
private theorem box27686_1_gram751_left_eq : splitChild? row27686Orientation.signs box27686_1_gram751_run0 0 0 3 7 (131296192493134) false = box27686_1_gram751_left := by decide +kernel

private def box27686_1_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram751_run0 0 0 3 7 (131296192493134) true).map Grid.toRows)
private def box27686_1_gram751_right : Option (Grid 12) := box27686_1_gram751_rightRows.map Grid.ofRows
private theorem box27686_1_gram751_right_eq : splitChild? row27686Orientation.signs box27686_1_gram751_run0 0 0 3 7 (131296192493134) true = box27686_1_gram751_right := by decide +kernel

private def box27686_1_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram751_left.bind (run row27686Orientation.signs 3 0xa27382737031))).map Grid.toRows)
private def box27686_1_gram752_run0 : Option (Grid 12) := box27686_1_gram752_run0Rows.map Grid.ofRows
private theorem box27686_1_gram752_run0_eq : (box27686_1_gram751_left.bind (run row27686Orientation.signs 3 0xa27382737031)) = box27686_1_gram752_run0 := by decide +kernel

private theorem box27686_1_gram752_run : box27686_1_gram751_left.bind (run row27686Orientation.signs 3 0xa27382737031) = box27686_1_gram752_run0 :=
  box27686_1_gram752_run0_eq

private def box27686_1_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram752_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram752_left : Option (Grid 12) := box27686_1_gram752_leftRows.map Grid.ofRows
private theorem box27686_1_gram752_left_eq : splitChild? row27686Orientation.signs box27686_1_gram752_run0 0 0 1 10 (85399659460456) false = box27686_1_gram752_left := by decide +kernel

private def box27686_1_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram752_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram752_right : Option (Grid 12) := box27686_1_gram752_rightRows.map Grid.ofRows
private theorem box27686_1_gram752_right_eq : splitChild? row27686Orientation.signs box27686_1_gram752_run0 0 0 1 10 (85399659460456) true = box27686_1_gram752_right := by decide +kernel

private def box27686_1_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram752_left.bind (run row27686Orientation.signs 3 0x81a7718387a1))).map Grid.toRows)
private def box27686_1_gram753_run0 : Option (Grid 12) := box27686_1_gram753_run0Rows.map Grid.ofRows
private theorem box27686_1_gram753_run0_eq : (box27686_1_gram752_left.bind (run row27686Orientation.signs 3 0x81a7718387a1)) = box27686_1_gram753_run0 := by decide +kernel

private theorem box27686_1_gram753_run : box27686_1_gram752_left.bind (run row27686Orientation.signs 3 0x81a7718387a1) = box27686_1_gram753_run0 :=
  box27686_1_gram753_run0_eq

def box27686_1_gram753 : Tree 12 := .close 3 0x81a7718387a1
private theorem box27686_1_gram753_checked : box27686_1_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram752_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram753_run (by decide +kernel)

private def box27686_1_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram752_right.bind (run row27686Orientation.signs 13 0x81748490983084a78173807387a17051507387a282a1a471a271))).map Grid.toRows)
private def box27686_1_gram754_run0 : Option (Grid 12) := box27686_1_gram754_run0Rows.map Grid.ofRows
private theorem box27686_1_gram754_run0_eq : (box27686_1_gram752_right.bind (run row27686Orientation.signs 13 0x81748490983084a78173807387a17051507387a282a1a471a271)) = box27686_1_gram754_run0 := by decide +kernel

private theorem box27686_1_gram754_run : box27686_1_gram752_right.bind (run row27686Orientation.signs 13 0x81748490983084a78173807387a17051507387a282a1a471a271) = box27686_1_gram754_run0 :=
  box27686_1_gram754_run0_eq

def box27686_1_gram754 : Tree 12 := .close 13 0x81748490983084a78173807387a17051507387a282a1a471a271
private theorem box27686_1_gram754_checked : box27686_1_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram752_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram754_run (by decide +kernel)

def box27686_1_gram752 : Tree 12 := .split 3 0xa27382737031 1 10 (85399659460456) box27686_1_gram753 box27686_1_gram754
private theorem box27686_1_gram752_checked : box27686_1_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram751_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram752_run box27686_1_gram752_left_eq box27686_1_gram752_right_eq box27686_1_gram753_checked box27686_1_gram754_checked

private def box27686_1_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram751_right.bind (run row27686Orientation.signs 6 0xa18787a5857387a187317531))).map Grid.toRows)
private def box27686_1_gram755_run0 : Option (Grid 12) := box27686_1_gram755_run0Rows.map Grid.ofRows
private theorem box27686_1_gram755_run0_eq : (box27686_1_gram751_right.bind (run row27686Orientation.signs 6 0xa18787a5857387a187317531)) = box27686_1_gram755_run0 := by decide +kernel

private theorem box27686_1_gram755_run : box27686_1_gram751_right.bind (run row27686Orientation.signs 6 0xa18787a5857387a187317531) = box27686_1_gram755_run0 :=
  box27686_1_gram755_run0_eq

def box27686_1_gram755 : Tree 12 := .close 6 0xa18787a5857387a187317531
private theorem box27686_1_gram755_checked : box27686_1_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram751_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram755_run (by decide +kernel)

def box27686_1_gram751 : Tree 12 := .split 7 0x21303210213082a775a132718731 3 7 (131296192493134) box27686_1_gram752 box27686_1_gram755
theorem box27686_1_gram751_checked : box27686_1_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram750_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram751_run box27686_1_gram751_left_eq box27686_1_gram751_right_eq box27686_1_gram752_checked box27686_1_gram755_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
