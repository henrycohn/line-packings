module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

/-! # Gram checks for row 27031 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_2_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram344_right.bind (run row27031Orientation.signs 2 0x70a2a230))).map Grid.toRows)
private def box27031_2_gram434_run0 : Option (Grid 12) := box27031_2_gram434_run0Rows.map Grid.ofRows
private theorem box27031_2_gram434_run0_eq : (box27031_2_gram344_right.bind (run row27031Orientation.signs 2 0x70a2a230)) = box27031_2_gram434_run0 := by decide +kernel

private theorem box27031_2_gram434_run : box27031_2_gram344_right.bind (run row27031Orientation.signs 2 0x70a2a230) = box27031_2_gram434_run0 :=
  box27031_2_gram434_run0_eq

private def box27031_2_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram434_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box27031_2_gram434_left : Option (Grid 12) := box27031_2_gram434_leftRows.map Grid.ofRows
private theorem box27031_2_gram434_left_eq : splitChild? row27031Orientation.signs box27031_2_gram434_run0 0 0 4 7 (-110324860391599) false = box27031_2_gram434_left := by decide +kernel

private def box27031_2_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram434_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box27031_2_gram434_right : Option (Grid 12) := box27031_2_gram434_rightRows.map Grid.ofRows
private theorem box27031_2_gram434_right_eq : splitChild? row27031Orientation.signs box27031_2_gram434_run0 0 0 4 7 (-110324860391599) true = box27031_2_gram434_right := by decide +kernel

private def box27031_2_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram434_left.bind (run row27031Orientation.signs 27 0x40a550a4a04354a1a45154a0a140a430a451a0515041a14054a1a0515041a14054a1a451a140a120a4302130a04332a0a497a043a470))).map Grid.toRows)
private def box27031_2_gram435_run0 : Option (Grid 12) := box27031_2_gram435_run0Rows.map Grid.ofRows
private theorem box27031_2_gram435_run0_eq : (box27031_2_gram434_left.bind (run row27031Orientation.signs 27 0x40a550a4a04354a1a45154a0a140a430a451a0515041a14054a1a0515041a14054a1a451a140a120a4302130a04332a0a497a043a470)) = box27031_2_gram435_run0 := by decide +kernel

private theorem box27031_2_gram435_run : box27031_2_gram434_left.bind (run row27031Orientation.signs 27 0x40a550a4a04354a1a45154a0a140a430a451a0515041a14054a1a0515041a14054a1a451a140a120a4302130a04332a0a497a043a470) = box27031_2_gram435_run0 :=
  box27031_2_gram435_run0_eq

def box27031_2_gram435 : Tree 12 := .close 27 0x40a550a4a04354a1a45154a0a140a430a451a0515041a14054a1a0515041a14054a1a451a140a120a4302130a04332a0a497a043a470
private theorem box27031_2_gram435_checked : box27031_2_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram434_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram435_run (by decide +kernel)

private theorem box27031_2_gram436_run : box27031_2_gram434_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram434_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram434_right

private def box27031_2_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram434_right 0 0 0 10 (128961437743373) false).map Grid.toRows)
private def box27031_2_gram436_left : Option (Grid 12) := box27031_2_gram436_leftRows.map Grid.ofRows
private theorem box27031_2_gram436_left_eq : splitChild? row27031Orientation.signs box27031_2_gram434_right 0 0 0 10 (128961437743373) false = box27031_2_gram436_left := by decide +kernel

private def box27031_2_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram434_right 0 0 0 10 (128961437743373) true).map Grid.toRows)
private def box27031_2_gram436_right : Option (Grid 12) := box27031_2_gram436_rightRows.map Grid.ofRows
private theorem box27031_2_gram436_right_eq : splitChild? row27031Orientation.signs box27031_2_gram434_right 0 0 0 10 (128961437743373) true = box27031_2_gram436_right := by decide +kernel

private def box27031_2_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram436_left.bind (run row27031Orientation.signs 10 0xa051504154a054a1a4515021a120213032a0a430))).map Grid.toRows)
private def box27031_2_gram437_run0 : Option (Grid 12) := box27031_2_gram437_run0Rows.map Grid.ofRows
private theorem box27031_2_gram437_run0_eq : (box27031_2_gram436_left.bind (run row27031Orientation.signs 10 0xa051504154a054a1a4515021a120213032a0a430)) = box27031_2_gram437_run0 := by decide +kernel

private theorem box27031_2_gram437_run : box27031_2_gram436_left.bind (run row27031Orientation.signs 10 0xa051504154a054a1a4515021a120213032a0a430) = box27031_2_gram437_run0 :=
  box27031_2_gram437_run0_eq

def box27031_2_gram437 : Tree 12 := .close 10 0xa051504154a054a1a4515021a120213032a0a430
private theorem box27031_2_gram437_checked : box27031_2_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram436_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram437_run (by decide +kernel)

private def box27031_2_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram436_right.bind (run row27031Orientation.signs 8 0xa15454a3a14354a1a451a430a320a120))).map Grid.toRows)
private def box27031_2_gram438_run0 : Option (Grid 12) := box27031_2_gram438_run0Rows.map Grid.ofRows
private theorem box27031_2_gram438_run0_eq : (box27031_2_gram436_right.bind (run row27031Orientation.signs 8 0xa15454a3a14354a1a451a430a320a120)) = box27031_2_gram438_run0 := by decide +kernel

private theorem box27031_2_gram438_run : box27031_2_gram436_right.bind (run row27031Orientation.signs 8 0xa15454a3a14354a1a451a430a320a120) = box27031_2_gram438_run0 :=
  box27031_2_gram438_run0_eq

def box27031_2_gram438 : Tree 12 := .close 8 0xa15454a3a14354a1a451a430a320a120
private theorem box27031_2_gram438_checked : box27031_2_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram436_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram438_run (by decide +kernel)

def box27031_2_gram436 : Tree 12 := .split 0 0x0 0 10 (128961437743373) box27031_2_gram437 box27031_2_gram438
private theorem box27031_2_gram436_checked : box27031_2_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram434_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram436_run box27031_2_gram436_left_eq box27031_2_gram436_right_eq box27031_2_gram437_checked box27031_2_gram438_checked

def box27031_2_gram434 : Tree 12 := .split 2 0x70a2a230 4 7 (-110324860391599) box27031_2_gram435 box27031_2_gram436
theorem box27031_2_gram434_checked : box27031_2_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram344_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram434_run box27031_2_gram434_left_eq box27031_2_gram434_right_eq box27031_2_gram435_checked box27031_2_gram436_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
