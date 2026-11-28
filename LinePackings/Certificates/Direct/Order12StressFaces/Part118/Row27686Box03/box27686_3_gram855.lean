module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram854_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731))).map Grid.toRows)
private def box27686_3_gram855_run0 : Option (Grid 12) := box27686_3_gram855_run0Rows.map Grid.ofRows
private theorem box27686_3_gram855_run0_eq : (box27686_3_gram854_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731)) = box27686_3_gram855_run0 := by decide +kernel

private theorem box27686_3_gram855_run : box27686_3_gram854_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731) = box27686_3_gram855_run0 :=
  box27686_3_gram855_run0_eq

private def box27686_3_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram855_run0 0 0 3 7 (131825312756305) false).map Grid.toRows)
private def box27686_3_gram855_left : Option (Grid 12) := box27686_3_gram855_leftRows.map Grid.ofRows
private theorem box27686_3_gram855_left_eq : splitChild? row27686Orientation.signs box27686_3_gram855_run0 0 0 3 7 (131825312756305) false = box27686_3_gram855_left := by decide +kernel

private def box27686_3_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram855_run0 0 0 3 7 (131825312756305) true).map Grid.toRows)
private def box27686_3_gram855_right : Option (Grid 12) := box27686_3_gram855_rightRows.map Grid.ofRows
private theorem box27686_3_gram855_right_eq : splitChild? row27686Orientation.signs box27686_3_gram855_run0 0 0 3 7 (131825312756305) true = box27686_3_gram855_right := by decide +kernel

private def box27686_3_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram855_left.bind (run row27686Orientation.signs 3 0xa27382737031))).map Grid.toRows)
private def box27686_3_gram856_run0 : Option (Grid 12) := box27686_3_gram856_run0Rows.map Grid.ofRows
private theorem box27686_3_gram856_run0_eq : (box27686_3_gram855_left.bind (run row27686Orientation.signs 3 0xa27382737031)) = box27686_3_gram856_run0 := by decide +kernel

private theorem box27686_3_gram856_run : box27686_3_gram855_left.bind (run row27686Orientation.signs 3 0xa27382737031) = box27686_3_gram856_run0 :=
  box27686_3_gram856_run0_eq

private def box27686_3_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram856_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram856_left : Option (Grid 12) := box27686_3_gram856_leftRows.map Grid.ofRows
private theorem box27686_3_gram856_left_eq : splitChild? row27686Orientation.signs box27686_3_gram856_run0 0 0 1 10 (86208089128671) false = box27686_3_gram856_left := by decide +kernel

private def box27686_3_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram856_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram856_right : Option (Grid 12) := box27686_3_gram856_rightRows.map Grid.ofRows
private theorem box27686_3_gram856_right_eq : splitChild? row27686Orientation.signs box27686_3_gram856_run0 0 0 1 10 (86208089128671) true = box27686_3_gram856_right := by decide +kernel

private def box27686_3_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram856_left.bind (run row27686Orientation.signs 3 0x81a7718387a1))).map Grid.toRows)
private def box27686_3_gram857_run0 : Option (Grid 12) := box27686_3_gram857_run0Rows.map Grid.ofRows
private theorem box27686_3_gram857_run0_eq : (box27686_3_gram856_left.bind (run row27686Orientation.signs 3 0x81a7718387a1)) = box27686_3_gram857_run0 := by decide +kernel

private theorem box27686_3_gram857_run : box27686_3_gram856_left.bind (run row27686Orientation.signs 3 0x81a7718387a1) = box27686_3_gram857_run0 :=
  box27686_3_gram857_run0_eq

def box27686_3_gram857 : Tree 12 := .close 3 0x81a7718387a1
private theorem box27686_3_gram857_checked : box27686_3_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram856_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram857_run (by decide +kernel)

private def box27686_3_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram856_right.bind (run row27686Orientation.signs 12 0x817481738490983084a77183807387a187a282a1a471a271))).map Grid.toRows)
private def box27686_3_gram858_run0 : Option (Grid 12) := box27686_3_gram858_run0Rows.map Grid.ofRows
private theorem box27686_3_gram858_run0_eq : (box27686_3_gram856_right.bind (run row27686Orientation.signs 12 0x817481738490983084a77183807387a187a282a1a471a271)) = box27686_3_gram858_run0 := by decide +kernel

private theorem box27686_3_gram858_run : box27686_3_gram856_right.bind (run row27686Orientation.signs 12 0x817481738490983084a77183807387a187a282a1a471a271) = box27686_3_gram858_run0 :=
  box27686_3_gram858_run0_eq

def box27686_3_gram858 : Tree 12 := .close 12 0x817481738490983084a77183807387a187a282a1a471a271
private theorem box27686_3_gram858_checked : box27686_3_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram856_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram858_run (by decide +kernel)

def box27686_3_gram856 : Tree 12 := .split 3 0xa27382737031 1 10 (86208089128671) box27686_3_gram857 box27686_3_gram858
private theorem box27686_3_gram856_checked : box27686_3_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram855_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram856_run box27686_3_gram856_left_eq box27686_3_gram856_right_eq box27686_3_gram857_checked box27686_3_gram858_checked

private def box27686_3_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram855_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531))).map Grid.toRows)
private def box27686_3_gram859_run0 : Option (Grid 12) := box27686_3_gram859_run0Rows.map Grid.ofRows
private theorem box27686_3_gram859_run0_eq : (box27686_3_gram855_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531)) = box27686_3_gram859_run0 := by decide +kernel

private theorem box27686_3_gram859_run : box27686_3_gram855_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531) = box27686_3_gram859_run0 :=
  box27686_3_gram859_run0_eq

def box27686_3_gram859 : Tree 12 := .close 6 0x81a787a5857387a187317531
private theorem box27686_3_gram859_checked : box27686_3_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram855_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram859_run (by decide +kernel)

def box27686_3_gram855 : Tree 12 := .split 7 0x21303210213082a775a132718731 3 7 (131825312756305) box27686_3_gram856 box27686_3_gram859
theorem box27686_3_gram855_checked : box27686_3_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram854_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram855_run box27686_3_gram855_left_eq box27686_3_gram855_right_eq box27686_3_gram856_checked box27686_3_gram859_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
