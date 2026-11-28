module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

/-! # Gram checks for row 27970 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram2_left.bind (run row27970Orientation.signs 14 0x63a996a565b3b15353b163a996a5a39565b3b15353b1b15353b163a9))).map Grid.toRows)
private def box27970_14_gram3_run0 : Option (Grid 12) := box27970_14_gram3_run0Rows.map Grid.ofRows
private theorem box27970_14_gram3_run0_eq : (box27970_14_gram2_left.bind (run row27970Orientation.signs 14 0x63a996a565b3b15353b163a996a5a39565b3b15353b1b15353b163a9)) = box27970_14_gram3_run0 := by decide +kernel

private theorem box27970_14_gram3_run : box27970_14_gram2_left.bind (run row27970Orientation.signs 14 0x63a996a565b3b15353b163a996a5a39565b3b15353b1b15353b163a9) = box27970_14_gram3_run0 :=
  box27970_14_gram3_run0_eq

private def box27970_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram3_run0 0 0 3 11 (-186760539307032) false).map Grid.toRows)
private def box27970_14_gram3_left : Option (Grid 12) := box27970_14_gram3_leftRows.map Grid.ofRows
private theorem box27970_14_gram3_left_eq : splitChild? row27970Orientation.signs box27970_14_gram3_run0 0 0 3 11 (-186760539307032) false = box27970_14_gram3_left := by decide +kernel

private def box27970_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram3_run0 0 0 3 11 (-186760539307032) true).map Grid.toRows)
private def box27970_14_gram3_right : Option (Grid 12) := box27970_14_gram3_rightRows.map Grid.ofRows
private theorem box27970_14_gram3_right_eq : splitChild? row27970Orientation.signs box27970_14_gram3_run0 0 0 3 11 (-186760539307032) true = box27970_14_gram3_right := by decide +kernel

private def box27970_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram3_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_14_gram4_run0 : Option (Grid 12) := box27970_14_gram4_run0Rows.map Grid.ofRows
private theorem box27970_14_gram4_run0_eq : (box27970_14_gram3_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_14_gram4_run0 := by decide +kernel

private theorem box27970_14_gram4_run : box27970_14_gram3_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_14_gram4_run0 :=
  box27970_14_gram4_run0_eq

def box27970_14_gram4 : Tree 12 := .close 1 0xb031
private theorem box27970_14_gram4_checked : box27970_14_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram4_run (by decide +kernel)

private def box27970_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram3_right.bind (run row27970Orientation.signs 26 0x605465b353b163b996a565b3b15353b163b996a565b3b18353b163b996a565b38193b15353b163b996a598b365b391b3b15353b1))).map Grid.toRows)
private def box27970_14_gram5_run0 : Option (Grid 12) := box27970_14_gram5_run0Rows.map Grid.ofRows
private theorem box27970_14_gram5_run0_eq : (box27970_14_gram3_right.bind (run row27970Orientation.signs 26 0x605465b353b163b996a565b3b15353b163b996a565b3b18353b163b996a565b38193b15353b163b996a598b365b391b3b15353b1)) = box27970_14_gram5_run0 := by decide +kernel

private theorem box27970_14_gram5_run : box27970_14_gram3_right.bind (run row27970Orientation.signs 26 0x605465b353b163b996a565b3b15353b163b996a565b3b18353b163b996a565b38193b15353b163b996a598b365b391b3b15353b1) = box27970_14_gram5_run0 :=
  box27970_14_gram5_run0_eq

def box27970_14_gram5 : Tree 12 := .close 26 0x605465b353b163b996a565b3b15353b163b996a565b3b18353b163b996a565b38193b15353b163b996a598b365b391b3b15353b1
private theorem box27970_14_gram5_checked : box27970_14_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram5_run (by decide +kernel)

def box27970_14_gram3 : Tree 12 := .split 14 0x63a996a565b3b15353b163a996a5a39565b3b15353b1b15353b163a9 3 11 (-186760539307032) box27970_14_gram4 box27970_14_gram5
theorem box27970_14_gram3_checked : box27970_14_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram3_run box27970_14_gram3_left_eq box27970_14_gram3_right_eq box27970_14_gram4_checked box27970_14_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
