module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram598_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_7_gram599_run0 : Option (Grid 12) := box27686_7_gram599_run0Rows.map Grid.ofRows
private theorem box27686_7_gram599_run0_eq : (box27686_7_gram598_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_7_gram599_run0 := by decide +kernel

private theorem box27686_7_gram599_run : box27686_7_gram598_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_7_gram599_run0 :=
  box27686_7_gram599_run0_eq

private def box27686_7_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram599_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram599_left : Option (Grid 12) := box27686_7_gram599_leftRows.map Grid.ofRows
private theorem box27686_7_gram599_left_eq : splitChild? row27686Orientation.signs box27686_7_gram599_run0 0 0 1 10 (87828585099816) false = box27686_7_gram599_left := by decide +kernel

private def box27686_7_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram599_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram599_right : Option (Grid 12) := box27686_7_gram599_rightRows.map Grid.ofRows
private theorem box27686_7_gram599_right_eq : splitChild? row27686Orientation.signs box27686_7_gram599_run0 0 0 1 10 (87828585099816) true = box27686_7_gram599_right := by decide +kernel

private def box27686_7_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram599_left.bind (run row27686Orientation.signs 22 0x87a1874184909840817440818471874184a08490a0814081a0518490983084a781738073507387a175a1a471))).map Grid.toRows)
private def box27686_7_gram600_run0 : Option (Grid 12) := box27686_7_gram600_run0Rows.map Grid.ofRows
private theorem box27686_7_gram600_run0_eq : (box27686_7_gram599_left.bind (run row27686Orientation.signs 22 0x87a1874184909840817440818471874184a08490a0814081a0518490983084a781738073507387a175a1a471)) = box27686_7_gram600_run0 := by decide +kernel

private theorem box27686_7_gram600_run : box27686_7_gram599_left.bind (run row27686Orientation.signs 22 0x87a1874184909840817440818471874184a08490a0814081a0518490983084a781738073507387a175a1a471) = box27686_7_gram600_run0 :=
  box27686_7_gram600_run0_eq

def box27686_7_gram600 : Tree 12 := .close 22 0x87a1874184909840817440818471874184a08490a0814081a0518490983084a781738073507387a175a1a471
private theorem box27686_7_gram600_checked : box27686_7_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram599_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram600_run (by decide +kernel)

private theorem box27686_7_gram601_run : box27686_7_gram599_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram599_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram599_right

private def box27686_7_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram599_right 0 0 3 7 (96699644592924) false).map Grid.toRows)
private def box27686_7_gram601_left : Option (Grid 12) := box27686_7_gram601_leftRows.map Grid.ofRows
private theorem box27686_7_gram601_left_eq : splitChild? row27686Orientation.signs box27686_7_gram599_right 0 0 3 7 (96699644592924) false = box27686_7_gram601_left := by decide +kernel

private def box27686_7_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram599_right 0 0 3 7 (96699644592924) true).map Grid.toRows)
private def box27686_7_gram601_right : Option (Grid 12) := box27686_7_gram601_rightRows.map Grid.ofRows
private theorem box27686_7_gram601_right_eq : splitChild? row27686Orientation.signs box27686_7_gram599_right 0 0 3 7 (96699644592924) true = box27686_7_gram601_right := by decide +kernel

private def box27686_7_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram601_left.bind (run row27686Orientation.signs 20 0x917397819871973191749783817387a18731819391739810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_7_gram602_run0 : Option (Grid 12) := box27686_7_gram602_run0Rows.map Grid.ofRows
private theorem box27686_7_gram602_run0_eq : (box27686_7_gram601_left.bind (run row27686Orientation.signs 20 0x917397819871973191749783817387a18731819391739810917497839830807387a187a3a3717031)) = box27686_7_gram602_run0 := by decide +kernel

private theorem box27686_7_gram602_run : box27686_7_gram601_left.bind (run row27686Orientation.signs 20 0x917397819871973191749783817387a18731819391739810917497839830807387a187a3a3717031) = box27686_7_gram602_run0 :=
  box27686_7_gram602_run0_eq

def box27686_7_gram602 : Tree 12 := .close 20 0x917397819871973191749783817387a18731819391739810917497839830807387a187a3a3717031
private theorem box27686_7_gram602_checked : box27686_7_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram601_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram602_run (by decide +kernel)

private def box27686_7_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram601_right.bind (run row27686Orientation.signs 17 0x917497839183817387a1873181939173917497839830807387a187a3a37187317031))).map Grid.toRows)
private def box27686_7_gram603_run0 : Option (Grid 12) := box27686_7_gram603_run0Rows.map Grid.ofRows
private theorem box27686_7_gram603_run0_eq : (box27686_7_gram601_right.bind (run row27686Orientation.signs 17 0x917497839183817387a1873181939173917497839830807387a187a3a37187317031)) = box27686_7_gram603_run0 := by decide +kernel

private theorem box27686_7_gram603_run : box27686_7_gram601_right.bind (run row27686Orientation.signs 17 0x917497839183817387a1873181939173917497839830807387a187a3a37187317031) = box27686_7_gram603_run0 :=
  box27686_7_gram603_run0_eq

def box27686_7_gram603 : Tree 12 := .close 17 0x917497839183817387a1873181939173917497839830807387a187a3a37187317031
private theorem box27686_7_gram603_checked : box27686_7_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram601_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram603_run (by decide +kernel)

def box27686_7_gram601 : Tree 12 := .split 0 0x0 3 7 (96699644592924) box27686_7_gram602 box27686_7_gram603
private theorem box27686_7_gram601_checked : box27686_7_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram599_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram601_run box27686_7_gram601_left_eq box27686_7_gram601_right_eq box27686_7_gram602_checked box27686_7_gram603_checked

def box27686_7_gram599 : Tree 12 := .split 2 0x84717031 1 10 (87828585099816) box27686_7_gram600 box27686_7_gram601
theorem box27686_7_gram599_checked : box27686_7_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram598_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram599_run box27686_7_gram599_left_eq box27686_7_gram599_right_eq box27686_7_gram600_checked box27686_7_gram601_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
