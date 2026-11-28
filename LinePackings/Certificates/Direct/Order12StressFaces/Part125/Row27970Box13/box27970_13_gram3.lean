module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

/-! # Gram checks for row 27970 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_13_gram3_run : box27970_13_gram2_left.bind (run row27970Orientation.signs 0 0x0) = box27970_13_gram2_left :=
  run_from_zero row27970Orientation.signs 0 box27970_13_gram2_left

private def box27970_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram2_left 0 0 3 11 (-186300274118918) false).map Grid.toRows)
private def box27970_13_gram3_left : Option (Grid 12) := box27970_13_gram3_leftRows.map Grid.ofRows
private theorem box27970_13_gram3_left_eq : splitChild? row27970Orientation.signs box27970_13_gram2_left 0 0 3 11 (-186300274118918) false = box27970_13_gram3_left := by decide +kernel

private def box27970_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram2_left 0 0 3 11 (-186300274118918) true).map Grid.toRows)
private def box27970_13_gram3_right : Option (Grid 12) := box27970_13_gram3_rightRows.map Grid.ofRows
private theorem box27970_13_gram3_right_eq : splitChild? row27970Orientation.signs box27970_13_gram2_left 0 0 3 11 (-186300274118918) true = box27970_13_gram3_right := by decide +kernel

private def box27970_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram3_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_13_gram4_run0 : Option (Grid 12) := box27970_13_gram4_run0Rows.map Grid.ofRows
private theorem box27970_13_gram4_run0_eq : (box27970_13_gram3_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_13_gram4_run0 := by decide +kernel

private theorem box27970_13_gram4_run : box27970_13_gram3_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_13_gram4_run0 :=
  box27970_13_gram4_run0_eq

def box27970_13_gram4 : Tree 12 := .close 1 0xb031
private theorem box27970_13_gram4_checked : box27970_13_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram4_run (by decide +kernel)

private def box27970_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram3_right.bind (run row27970Orientation.signs 10 0x63b996a565b363b996a565b363b996a565b363b9))).map Grid.toRows)
private def box27970_13_gram5_run0 : Option (Grid 12) := box27970_13_gram5_run0Rows.map Grid.ofRows
private theorem box27970_13_gram5_run0_eq : (box27970_13_gram3_right.bind (run row27970Orientation.signs 10 0x63b996a565b363b996a565b363b996a565b363b9)) = box27970_13_gram5_run0 := by decide +kernel

private theorem box27970_13_gram5_run : box27970_13_gram3_right.bind (run row27970Orientation.signs 10 0x63b996a565b363b996a565b363b996a565b363b9) = box27970_13_gram5_run0 :=
  box27970_13_gram5_run0_eq

private def box27970_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram5_run0 0 0 1 11 (43328541329939) false).map Grid.toRows)
private def box27970_13_gram5_left : Option (Grid 12) := box27970_13_gram5_leftRows.map Grid.ofRows
private theorem box27970_13_gram5_left_eq : splitChild? row27970Orientation.signs box27970_13_gram5_run0 0 0 1 11 (43328541329939) false = box27970_13_gram5_left := by decide +kernel

private def box27970_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram5_run0 0 0 1 11 (43328541329939) true).map Grid.toRows)
private def box27970_13_gram5_right : Option (Grid 12) := box27970_13_gram5_rightRows.map Grid.ofRows
private theorem box27970_13_gram5_right_eq : splitChild? row27970Orientation.signs box27970_13_gram5_run0 0 0 1 11 (43328541329939) true = box27970_13_gram5_right := by decide +kernel

private def box27970_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram5_left.bind (run row27970Orientation.signs 4 0x63b996a565b353b1))).map Grid.toRows)
private def box27970_13_gram6_run0 : Option (Grid 12) := box27970_13_gram6_run0Rows.map Grid.ofRows
private theorem box27970_13_gram6_run0_eq : (box27970_13_gram5_left.bind (run row27970Orientation.signs 4 0x63b996a565b353b1)) = box27970_13_gram6_run0 := by decide +kernel

private theorem box27970_13_gram6_run : box27970_13_gram5_left.bind (run row27970Orientation.signs 4 0x63b996a565b353b1) = box27970_13_gram6_run0 :=
  box27970_13_gram6_run0_eq

private def box27970_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram6_run0 0 0 3 11 (-174970418260590) false).map Grid.toRows)
private def box27970_13_gram6_left : Option (Grid 12) := box27970_13_gram6_leftRows.map Grid.ofRows
private theorem box27970_13_gram6_left_eq : splitChild? row27970Orientation.signs box27970_13_gram6_run0 0 0 3 11 (-174970418260590) false = box27970_13_gram6_left := by decide +kernel

private def box27970_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram6_run0 0 0 3 11 (-174970418260590) true).map Grid.toRows)
private def box27970_13_gram6_right : Option (Grid 12) := box27970_13_gram6_rightRows.map Grid.ofRows
private theorem box27970_13_gram6_right_eq : splitChild? row27970Orientation.signs box27970_13_gram6_run0 0 0 3 11 (-174970418260590) true = box27970_13_gram6_right := by decide +kernel

private def box27970_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram6_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_13_gram7_run0 : Option (Grid 12) := box27970_13_gram7_run0Rows.map Grid.ofRows
private theorem box27970_13_gram7_run0_eq : (box27970_13_gram6_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_13_gram7_run0 := by decide +kernel

private theorem box27970_13_gram7_run : box27970_13_gram6_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_13_gram7_run0 :=
  box27970_13_gram7_run0_eq

def box27970_13_gram7 : Tree 12 := .close 1 0xb031
private theorem box27970_13_gram7_checked : box27970_13_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram7_run (by decide +kernel)

private def box27970_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram6_right.bind (run row27970Orientation.signs 6 0x605465b363b996a595b365b3))).map Grid.toRows)
private def box27970_13_gram8_run0 : Option (Grid 12) := box27970_13_gram8_run0Rows.map Grid.ofRows
private theorem box27970_13_gram8_run0_eq : (box27970_13_gram6_right.bind (run row27970Orientation.signs 6 0x605465b363b996a595b365b3)) = box27970_13_gram8_run0 := by decide +kernel

private theorem box27970_13_gram8_run : box27970_13_gram6_right.bind (run row27970Orientation.signs 6 0x605465b363b996a595b365b3) = box27970_13_gram8_run0 :=
  box27970_13_gram8_run0_eq

def box27970_13_gram8 : Tree 12 := .close 6 0x605465b363b996a595b365b3
private theorem box27970_13_gram8_checked : box27970_13_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram8_run (by decide +kernel)

def box27970_13_gram6 : Tree 12 := .split 4 0x63b996a565b353b1 3 11 (-174970418260590) box27970_13_gram7 box27970_13_gram8
private theorem box27970_13_gram6_checked : box27970_13_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram6_run box27970_13_gram6_left_eq box27970_13_gram6_right_eq box27970_13_gram7_checked box27970_13_gram8_checked

private def box27970_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram5_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_13_gram9_run0 : Option (Grid 12) := box27970_13_gram9_run0Rows.map Grid.ofRows
private theorem box27970_13_gram9_run0_eq : (box27970_13_gram5_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_13_gram9_run0 := by decide +kernel

private theorem box27970_13_gram9_run : box27970_13_gram5_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_13_gram9_run0 :=
  box27970_13_gram9_run0_eq

def box27970_13_gram9 : Tree 12 := .close 1 0xb031
private theorem box27970_13_gram9_checked : box27970_13_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram9_run (by decide +kernel)

def box27970_13_gram5 : Tree 12 := .split 10 0x63b996a565b363b996a565b363b996a565b363b9 1 11 (43328541329939) box27970_13_gram6 box27970_13_gram9
private theorem box27970_13_gram5_checked : box27970_13_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram5_run box27970_13_gram5_left_eq box27970_13_gram5_right_eq box27970_13_gram6_checked box27970_13_gram9_checked

def box27970_13_gram3 : Tree 12 := .split 0 0x0 3 11 (-186300274118918) box27970_13_gram4 box27970_13_gram5
theorem box27970_13_gram3_checked : box27970_13_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram3_run box27970_13_gram3_left_eq box27970_13_gram3_right_eq box27970_13_gram4_checked box27970_13_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
