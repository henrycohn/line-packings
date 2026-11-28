module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram554_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_5_gram555_run0 : Option (Grid 12) := box27686_5_gram555_run0Rows.map Grid.ofRows
private theorem box27686_5_gram555_run0_eq : (box27686_5_gram554_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_5_gram555_run0 := by decide +kernel

private theorem box27686_5_gram555_run : box27686_5_gram554_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_5_gram555_run0 :=
  box27686_5_gram555_run0_eq

private def box27686_5_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram555_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram555_left : Option (Grid 12) := box27686_5_gram555_leftRows.map Grid.ofRows
private theorem box27686_5_gram555_left_eq : splitChild? row27686Orientation.signs box27686_5_gram555_run0 0 0 1 10 (87017731008459) false = box27686_5_gram555_left := by decide +kernel

private def box27686_5_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram555_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram555_right : Option (Grid 12) := box27686_5_gram555_rightRows.map Grid.ofRows
private theorem box27686_5_gram555_right_eq : splitChild? row27686Orientation.signs box27686_5_gram555_run0 0 0 1 10 (87017731008459) true = box27686_5_gram555_right := by decide +kernel

private def box27686_5_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram555_left.bind (run row27686Orientation.signs 24 0xa87187418490984071848174807387a140818471874184a0a0814081a0518490983084a781738073507387a175a1a471))).map Grid.toRows)
private def box27686_5_gram556_run0 : Option (Grid 12) := box27686_5_gram556_run0Rows.map Grid.ofRows
private theorem box27686_5_gram556_run0_eq : (box27686_5_gram555_left.bind (run row27686Orientation.signs 24 0xa87187418490984071848174807387a140818471874184a0a0814081a0518490983084a781738073507387a175a1a471)) = box27686_5_gram556_run0 := by decide +kernel

private theorem box27686_5_gram556_run : box27686_5_gram555_left.bind (run row27686Orientation.signs 24 0xa87187418490984071848174807387a140818471874184a0a0814081a0518490983084a781738073507387a175a1a471) = box27686_5_gram556_run0 :=
  box27686_5_gram556_run0_eq

def box27686_5_gram556 : Tree 12 := .close 24 0xa87187418490984071848174807387a140818471874184a0a0814081a0518490983084a781738073507387a175a1a471
private theorem box27686_5_gram556_checked : box27686_5_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram555_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram556_run (by decide +kernel)

private def box27686_5_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram555_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471))).map Grid.toRows)
private def box27686_5_gram557_run0 : Option (Grid 12) := box27686_5_gram557_run0Rows.map Grid.ofRows
private theorem box27686_5_gram557_run0_eq : (box27686_5_gram555_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471)) = box27686_5_gram557_run0 := by decide +kernel

private theorem box27686_5_gram557_run : box27686_5_gram555_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471) = box27686_5_gram557_run0 :=
  box27686_5_gram557_run0_eq

private def box27686_5_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram557_run0 0 0 3 7 (96085928685271) false).map Grid.toRows)
private def box27686_5_gram557_left : Option (Grid 12) := box27686_5_gram557_leftRows.map Grid.ofRows
private theorem box27686_5_gram557_left_eq : splitChild? row27686Orientation.signs box27686_5_gram557_run0 0 0 3 7 (96085928685271) false = box27686_5_gram557_left := by decide +kernel

private def box27686_5_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram557_run0 0 0 3 7 (96085928685271) true).map Grid.toRows)
private def box27686_5_gram557_right : Option (Grid 12) := box27686_5_gram557_rightRows.map Grid.ofRows
private theorem box27686_5_gram557_right_eq : splitChild? row27686Orientation.signs box27686_5_gram557_run0 0 0 3 7 (96085928685271) true = box27686_5_gram557_right := by decide +kernel

private def box27686_5_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram557_left.bind (run row27686Orientation.signs 19 0x917497839183817387a1987197318731819391739810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_5_gram558_run0 : Option (Grid 12) := box27686_5_gram558_run0Rows.map Grid.ofRows
private theorem box27686_5_gram558_run0_eq : (box27686_5_gram557_left.bind (run row27686Orientation.signs 19 0x917497839183817387a1987197318731819391739810917497839830807387a187a3a3717031)) = box27686_5_gram558_run0 := by decide +kernel

private theorem box27686_5_gram558_run : box27686_5_gram557_left.bind (run row27686Orientation.signs 19 0x917497839183817387a1987197318731819391739810917497839830807387a187a3a3717031) = box27686_5_gram558_run0 :=
  box27686_5_gram558_run0_eq

def box27686_5_gram558 : Tree 12 := .close 19 0x917497839183817387a1987197318731819391739810917497839830807387a187a3a3717031
private theorem box27686_5_gram558_checked : box27686_5_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram557_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram558_run (by decide +kernel)

private def box27686_5_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram557_right.bind (run row27686Orientation.signs 19 0x87a187318193917391749783874184a084909830807387a1a051403187a3a0735073a3714371))).map Grid.toRows)
private def box27686_5_gram559_run0 : Option (Grid 12) := box27686_5_gram559_run0Rows.map Grid.ofRows
private theorem box27686_5_gram559_run0_eq : (box27686_5_gram557_right.bind (run row27686Orientation.signs 19 0x87a187318193917391749783874184a084909830807387a1a051403187a3a0735073a3714371)) = box27686_5_gram559_run0 := by decide +kernel

private theorem box27686_5_gram559_run : box27686_5_gram557_right.bind (run row27686Orientation.signs 19 0x87a187318193917391749783874184a084909830807387a1a051403187a3a0735073a3714371) = box27686_5_gram559_run0 :=
  box27686_5_gram559_run0_eq

def box27686_5_gram559 : Tree 12 := .close 19 0x87a187318193917391749783874184a084909830807387a1a051403187a3a0735073a3714371
private theorem box27686_5_gram559_checked : box27686_5_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram557_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram559_run (by decide +kernel)

def box27686_5_gram557 : Tree 12 := .split 4 0x4351547175a1a471 3 7 (96085928685271) box27686_5_gram558 box27686_5_gram559
private theorem box27686_5_gram557_checked : box27686_5_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram555_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram557_run box27686_5_gram557_left_eq box27686_5_gram557_right_eq box27686_5_gram558_checked box27686_5_gram559_checked

def box27686_5_gram555 : Tree 12 := .split 2 0x84717031 1 10 (87017731008459) box27686_5_gram556 box27686_5_gram557
theorem box27686_5_gram555_checked : box27686_5_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram554_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram555_run box27686_5_gram555_left_eq box27686_5_gram555_right_eq box27686_5_gram556_checked box27686_5_gram557_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
