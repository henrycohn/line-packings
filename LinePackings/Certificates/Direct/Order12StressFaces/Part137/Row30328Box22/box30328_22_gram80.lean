module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram2_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7))).map Grid.toRows)
private def box30328_22_gram80_run0 : Option (Grid 12) := box30328_22_gram80_run0Rows.map Grid.ofRows
private theorem box30328_22_gram80_run0_eq : (box30328_22_gram2_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7)) = box30328_22_gram80_run0 := by decide +kernel

private theorem box30328_22_gram80_run : box30328_22_gram2_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7) = box30328_22_gram80_run0 :=
  box30328_22_gram80_run0_eq

private def box30328_22_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram80_run0 0 0 0 5 (71131076820883) false).map Grid.toRows)
private def box30328_22_gram80_left : Option (Grid 12) := box30328_22_gram80_leftRows.map Grid.ofRows
private theorem box30328_22_gram80_left_eq : splitChild? row30328Orientation.signs box30328_22_gram80_run0 0 0 0 5 (71131076820883) false = box30328_22_gram80_left := by decide +kernel

private def box30328_22_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram80_run0 0 0 0 5 (71131076820883) true).map Grid.toRows)
private def box30328_22_gram80_right : Option (Grid 12) := box30328_22_gram80_rightRows.map Grid.ofRows
private theorem box30328_22_gram80_right_eq : splitChild? row30328Orientation.signs box30328_22_gram80_run0 0 0 0 5 (71131076820883) true = box30328_22_gram80_right := by decide +kernel

private def box30328_22_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram80_left.bind (run row30328Orientation.signs 6 0x605265706075605250212150))).map Grid.toRows)
private def box30328_22_gram81_run0 : Option (Grid 12) := box30328_22_gram81_run0Rows.map Grid.ofRows
private theorem box30328_22_gram81_run0_eq : (box30328_22_gram80_left.bind (run row30328Orientation.signs 6 0x605265706075605250212150)) = box30328_22_gram81_run0 := by decide +kernel

private theorem box30328_22_gram81_run : box30328_22_gram80_left.bind (run row30328Orientation.signs 6 0x605265706075605250212150) = box30328_22_gram81_run0 :=
  box30328_22_gram81_run0_eq

def box30328_22_gram81 : Tree 12 := .close 6 0x605265706075605250212150
private theorem box30328_22_gram81_checked : box30328_22_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram80_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram81_run (by decide +kernel)

private def box30328_22_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram80_right.bind (run row30328Orientation.signs 2 0x60756052))).map Grid.toRows)
private def box30328_22_gram82_run0 : Option (Grid 12) := box30328_22_gram82_run0Rows.map Grid.ofRows
private theorem box30328_22_gram82_run0_eq : (box30328_22_gram80_right.bind (run row30328Orientation.signs 2 0x60756052)) = box30328_22_gram82_run0 := by decide +kernel

private theorem box30328_22_gram82_run : box30328_22_gram80_right.bind (run row30328Orientation.signs 2 0x60756052) = box30328_22_gram82_run0 :=
  box30328_22_gram82_run0_eq

private def box30328_22_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram82_run0 0 0 0 7 (71131076820883) false).map Grid.toRows)
private def box30328_22_gram82_left : Option (Grid 12) := box30328_22_gram82_leftRows.map Grid.ofRows
private theorem box30328_22_gram82_left_eq : splitChild? row30328Orientation.signs box30328_22_gram82_run0 0 0 0 7 (71131076820883) false = box30328_22_gram82_left := by decide +kernel

private def box30328_22_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram82_run0 0 0 0 7 (71131076820883) true).map Grid.toRows)
private def box30328_22_gram82_right : Option (Grid 12) := box30328_22_gram82_rightRows.map Grid.ofRows
private theorem box30328_22_gram82_right_eq : splitChild? row30328Orientation.signs box30328_22_gram82_run0 0 0 0 7 (71131076820883) true = box30328_22_gram82_right := by decide +kernel

private def box30328_22_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram82_left.bind (run row30328Orientation.signs 2 0x60526570))).map Grid.toRows)
private def box30328_22_gram83_run0 : Option (Grid 12) := box30328_22_gram83_run0Rows.map Grid.ofRows
private theorem box30328_22_gram83_run0_eq : (box30328_22_gram82_left.bind (run row30328Orientation.signs 2 0x60526570)) = box30328_22_gram83_run0 := by decide +kernel

private theorem box30328_22_gram83_run : box30328_22_gram82_left.bind (run row30328Orientation.signs 2 0x60526570) = box30328_22_gram83_run0 :=
  box30328_22_gram83_run0_eq

def box30328_22_gram83 : Tree 12 := .close 2 0x60526570
private theorem box30328_22_gram83_checked : box30328_22_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram82_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram83_run (by decide +kernel)

private theorem box30328_22_gram84_run : box30328_22_gram82_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram82_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram82_right

private def box30328_22_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram82_right 0 0 5 7 (-86072190764855) false).map Grid.toRows)
private def box30328_22_gram84_left : Option (Grid 12) := box30328_22_gram84_leftRows.map Grid.ofRows
private theorem box30328_22_gram84_left_eq : splitChild? row30328Orientation.signs box30328_22_gram82_right 0 0 5 7 (-86072190764855) false = box30328_22_gram84_left := by decide +kernel

private def box30328_22_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram82_right 0 0 5 7 (-86072190764855) true).map Grid.toRows)
private def box30328_22_gram84_right : Option (Grid 12) := box30328_22_gram84_rightRows.map Grid.ofRows
private theorem box30328_22_gram84_right_eq : splitChild? row30328Orientation.signs box30328_22_gram82_right 0 0 5 7 (-86072190764855) true = box30328_22_gram84_right := by decide +kernel

private def box30328_22_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram84_left.bind (run row30328Orientation.signs 12 0x65707620652072b560756052652065b7b2a6a6b5ba756075))).map Grid.toRows)
private def box30328_22_gram85_run0 : Option (Grid 12) := box30328_22_gram85_run0Rows.map Grid.ofRows
private theorem box30328_22_gram85_run0_eq : (box30328_22_gram84_left.bind (run row30328Orientation.signs 12 0x65707620652072b560756052652065b7b2a6a6b5ba756075)) = box30328_22_gram85_run0 := by decide +kernel

private theorem box30328_22_gram85_run : box30328_22_gram84_left.bind (run row30328Orientation.signs 12 0x65707620652072b560756052652065b7b2a6a6b5ba756075) = box30328_22_gram85_run0 :=
  box30328_22_gram85_run0_eq

def box30328_22_gram85 : Tree 12 := .close 12 0x65707620652072b560756052652065b7b2a6a6b5ba756075
private theorem box30328_22_gram85_checked : box30328_22_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram85_run (by decide +kernel)

private def box30328_22_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram84_right.bind (run row30328Orientation.signs 2 0x60526570))).map Grid.toRows)
private def box30328_22_gram86_run0 : Option (Grid 12) := box30328_22_gram86_run0Rows.map Grid.ofRows
private theorem box30328_22_gram86_run0_eq : (box30328_22_gram84_right.bind (run row30328Orientation.signs 2 0x60526570)) = box30328_22_gram86_run0 := by decide +kernel

private theorem box30328_22_gram86_run : box30328_22_gram84_right.bind (run row30328Orientation.signs 2 0x60526570) = box30328_22_gram86_run0 :=
  box30328_22_gram86_run0_eq

def box30328_22_gram86 : Tree 12 := .close 2 0x60526570
private theorem box30328_22_gram86_checked : box30328_22_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram84_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram86_run (by decide +kernel)

def box30328_22_gram84 : Tree 12 := .split 0 0x0 5 7 (-86072190764855) box30328_22_gram85 box30328_22_gram86
private theorem box30328_22_gram84_checked : box30328_22_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram82_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram84_run box30328_22_gram84_left_eq box30328_22_gram84_right_eq box30328_22_gram85_checked box30328_22_gram86_checked

def box30328_22_gram82 : Tree 12 := .split 2 0x60756052 0 7 (71131076820883) box30328_22_gram83 box30328_22_gram84
private theorem box30328_22_gram82_checked : box30328_22_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram80_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram82_run box30328_22_gram82_left_eq box30328_22_gram82_right_eq box30328_22_gram83_checked box30328_22_gram84_checked

def box30328_22_gram80 : Tree 12 := .split 4 0x65b775a665b765a7 0 5 (71131076820883) box30328_22_gram81 box30328_22_gram82
theorem box30328_22_gram80_checked : box30328_22_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram80_run box30328_22_gram80_left_eq box30328_22_gram80_right_eq box30328_22_gram81_checked box30328_22_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
