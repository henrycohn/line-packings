module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

/-! # Gram checks for row 27658 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram24_left.bind (run row27658Orientation.signs 3 0xb083b3848071))).map Grid.toRows)
private def box27658_4_gram25_run0 : Option (Grid 12) := box27658_4_gram25_run0Rows.map Grid.ofRows
private theorem box27658_4_gram25_run0_eq : (box27658_4_gram24_left.bind (run row27658Orientation.signs 3 0xb083b3848071)) = box27658_4_gram25_run0 := by decide +kernel

private theorem box27658_4_gram25_run : box27658_4_gram24_left.bind (run row27658Orientation.signs 3 0xb083b3848071) = box27658_4_gram25_run0 :=
  box27658_4_gram25_run0_eq

private def box27658_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram25_run0 0 0 0 7 (81842135327323) false).map Grid.toRows)
private def box27658_4_gram25_left : Option (Grid 12) := box27658_4_gram25_leftRows.map Grid.ofRows
private theorem box27658_4_gram25_left_eq : splitChild? row27658Orientation.signs box27658_4_gram25_run0 0 0 0 7 (81842135327323) false = box27658_4_gram25_left := by decide +kernel

private def box27658_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram25_run0 0 0 0 7 (81842135327323) true).map Grid.toRows)
private def box27658_4_gram25_right : Option (Grid 12) := box27658_4_gram25_rightRows.map Grid.ofRows
private theorem box27658_4_gram25_right_eq : splitChild? row27658Orientation.signs box27658_4_gram25_run0 0 0 0 7 (81842135327323) true = box27658_4_gram25_right := by decide +kernel

private def box27658_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram25_left.bind (run row27658Orientation.signs 32 0x63977632a3516397a165657376326132974065ba4031b54043106397b0849073534150414031974043104051403161732173907380736172763254714371507143703270974071307310))).map Grid.toRows)
private def box27658_4_gram26_run0 : Option (Grid 12) := box27658_4_gram26_run0Rows.map Grid.ofRows
private theorem box27658_4_gram26_run0_eq : (box27658_4_gram25_left.bind (run row27658Orientation.signs 32 0x63977632a3516397a165657376326132974065ba4031b54043106397b0849073534150414031974043104051403161732173907380736172763254714371507143703270974071307310)) = box27658_4_gram26_run0 := by decide +kernel

private def box27658_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram26_run0.bind (run row27658Orientation.signs 5 0x63977632a3516397a165))).map Grid.toRows)
private def box27658_4_gram26_run32 : Option (Grid 12) := box27658_4_gram26_run32Rows.map Grid.ofRows
private theorem box27658_4_gram26_run32_eq : (box27658_4_gram26_run0.bind (run row27658Orientation.signs 5 0x63977632a3516397a165)) = box27658_4_gram26_run32 := by decide +kernel

private theorem box27658_4_gram26_run : box27658_4_gram25_left.bind (run row27658Orientation.signs 37 0x63977632a3516397a165657376326132974065ba4031b54043106397b0849073534150414031974043104051403161732173907380736172763254714371507143703270974071307310) = box27658_4_gram26_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x63977632a3516397a165657376326132974065ba4031b54043106397b0849073534150414031974043104051403161732173907380736172763254714371507143703270974071307310 box27658_4_gram26_run0_eq (box27658_4_gram26_run32_eq)

private def box27658_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram26_run32 0 0 0 7 (73339802970774) false).map Grid.toRows)
private def box27658_4_gram26_left : Option (Grid 12) := box27658_4_gram26_leftRows.map Grid.ofRows
private theorem box27658_4_gram26_left_eq : splitChild? row27658Orientation.signs box27658_4_gram26_run32 0 0 0 7 (73339802970774) false = box27658_4_gram26_left := by decide +kernel

private def box27658_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram26_run32 0 0 0 7 (73339802970774) true).map Grid.toRows)
private def box27658_4_gram26_right : Option (Grid 12) := box27658_4_gram26_rightRows.map Grid.ofRows
private theorem box27658_4_gram26_right_eq : splitChild? row27658Orientation.signs box27658_4_gram26_run32 0 0 0 7 (73339802970774) true = box27658_4_gram26_right := by decide +kernel

private def box27658_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram26_left.bind (run row27658Orientation.signs 29 0x716565a3a352763265326132a261534143702130a3b96397a9b6b6a5a165b3846573527376326132547143715341403143703270974071307310))).map Grid.toRows)
private def box27658_4_gram27_run0 : Option (Grid 12) := box27658_4_gram27_run0Rows.map Grid.ofRows
private theorem box27658_4_gram27_run0_eq : (box27658_4_gram26_left.bind (run row27658Orientation.signs 29 0x716565a3a352763265326132a261534143702130a3b96397a9b6b6a5a165b3846573527376326132547143715341403143703270974071307310)) = box27658_4_gram27_run0 := by decide +kernel

private theorem box27658_4_gram27_run : box27658_4_gram26_left.bind (run row27658Orientation.signs 29 0x716565a3a352763265326132a261534143702130a3b96397a9b6b6a5a165b3846573527376326132547143715341403143703270974071307310) = box27658_4_gram27_run0 :=
  box27658_4_gram27_run0_eq

def box27658_4_gram27 : Tree 12 := .close 29 0x716565a3a352763265326132a261534143702130a3b96397a9b6b6a5a165b3846573527376326132547143715341403143703270974071307310
private theorem box27658_4_gram27_checked : box27658_4_gram27.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram27_run (by decide +kernel)

private def box27658_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram26_right.bind (run row27658Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27658_4_gram28_run0 : Option (Grid 12) := box27658_4_gram28_run0Rows.map Grid.ofRows
private theorem box27658_4_gram28_run0_eq : (box27658_4_gram26_right.bind (run row27658Orientation.signs 1 0x3071)) = box27658_4_gram28_run0 := by decide +kernel

private theorem box27658_4_gram28_run : box27658_4_gram26_right.bind (run row27658Orientation.signs 1 0x3071) = box27658_4_gram28_run0 :=
  box27658_4_gram28_run0_eq

def box27658_4_gram28 : Tree 12 := .close 1 0x3071
private theorem box27658_4_gram28_checked : box27658_4_gram28.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram28_run (by decide +kernel)

def box27658_4_gram26 : Tree 12 := .split 37 0x63977632a3516397a165657376326132974065ba4031b54043106397b0849073534150414031974043104051403161732173907380736172763254714371507143703270974071307310 0 7 (73339802970774) box27658_4_gram27 box27658_4_gram28
private theorem box27658_4_gram26_checked : box27658_4_gram26.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram26_run box27658_4_gram26_left_eq box27658_4_gram26_right_eq box27658_4_gram27_checked box27658_4_gram28_checked

private def box27658_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram25_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_4_gram29_run0 : Option (Grid 12) := box27658_4_gram29_run0Rows.map Grid.ofRows
private theorem box27658_4_gram29_run0_eq : (box27658_4_gram25_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_4_gram29_run0 := by decide +kernel

private theorem box27658_4_gram29_run : box27658_4_gram25_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_4_gram29_run0 :=
  box27658_4_gram29_run0_eq

def box27658_4_gram29 : Tree 12 := .close 1 0x7210
private theorem box27658_4_gram29_checked : box27658_4_gram29.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram29_run (by decide +kernel)

def box27658_4_gram25 : Tree 12 := .split 3 0xb083b3848071 0 7 (81842135327323) box27658_4_gram26 box27658_4_gram29
theorem box27658_4_gram25_checked : box27658_4_gram25.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram25_run box27658_4_gram25_left_eq box27658_4_gram25_right_eq box27658_4_gram26_checked box27658_4_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
