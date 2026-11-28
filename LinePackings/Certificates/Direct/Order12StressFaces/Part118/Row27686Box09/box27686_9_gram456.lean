module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram456_run : box27686_9_gram455_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram455_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram455_left

private def box27686_9_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram455_left 0 0 1 10 (65241769148657) false).map Grid.toRows)
private def box27686_9_gram456_left : Option (Grid 12) := box27686_9_gram456_leftRows.map Grid.ofRows
private theorem box27686_9_gram456_left_eq : splitChild? row27686Orientation.signs box27686_9_gram455_left 0 0 1 10 (65241769148657) false = box27686_9_gram456_left := by decide +kernel

private def box27686_9_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram455_left 0 0 1 10 (65241769148657) true).map Grid.toRows)
private def box27686_9_gram456_right : Option (Grid 12) := box27686_9_gram456_rightRows.map Grid.ofRows
private theorem box27686_9_gram456_right_eq : splitChild? row27686Orientation.signs box27686_9_gram455_left 0 0 1 10 (65241769148657) true = box27686_9_gram456_right := by decide +kernel

private theorem box27686_9_gram457_run : box27686_9_gram456_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram456_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram456_left

private def box27686_9_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram456_left 0 0 3 7 (37138344233359) false).map Grid.toRows)
private def box27686_9_gram457_left : Option (Grid 12) := box27686_9_gram457_leftRows.map Grid.ofRows
private theorem box27686_9_gram457_left_eq : splitChild? row27686Orientation.signs box27686_9_gram456_left 0 0 3 7 (37138344233359) false = box27686_9_gram457_left := by decide +kernel

private def box27686_9_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram456_left 0 0 3 7 (37138344233359) true).map Grid.toRows)
private def box27686_9_gram457_right : Option (Grid 12) := box27686_9_gram457_rightRows.map Grid.ofRows
private theorem box27686_9_gram457_right_eq : splitChild? row27686Orientation.signs box27686_9_gram456_left 0 0 3 7 (37138344233359) true = box27686_9_gram457_right := by decide +kernel

private theorem box27686_9_gram458_run : box27686_9_gram457_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram457_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram457_left

private def box27686_9_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram457_left 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram458_left : Option (Grid 12) := box27686_9_gram458_leftRows.map Grid.ofRows
private theorem box27686_9_gram458_left_eq : splitChild? row27686Orientation.signs box27686_9_gram457_left 0 0 1 7 (-88640651402745) false = box27686_9_gram458_left := by decide +kernel

private def box27686_9_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram457_left 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram458_right : Option (Grid 12) := box27686_9_gram458_rightRows.map Grid.ofRows
private theorem box27686_9_gram458_right_eq : splitChild? row27686Orientation.signs box27686_9_gram457_left 0 0 1 7 (-88640651402745) true = box27686_9_gram458_right := by decide +kernel

private def box27686_9_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram458_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_9_gram459_run0 : Option (Grid 12) := box27686_9_gram459_run0Rows.map Grid.ofRows
private theorem box27686_9_gram459_run0_eq : (box27686_9_gram458_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_9_gram459_run0 := by decide +kernel

private theorem box27686_9_gram459_run : box27686_9_gram458_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_9_gram459_run0 :=
  box27686_9_gram459_run0_eq

private def box27686_9_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram459_run0 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram459_left : Option (Grid 12) := box27686_9_gram459_leftRows.map Grid.ofRows
private theorem box27686_9_gram459_left_eq : splitChild? row27686Orientation.signs box27686_9_gram459_run0 0 0 1 10 (41842886894570) false = box27686_9_gram459_left := by decide +kernel

private def box27686_9_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram459_run0 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram459_right : Option (Grid 12) := box27686_9_gram459_rightRows.map Grid.ofRows
private theorem box27686_9_gram459_right_eq : splitChild? row27686Orientation.signs box27686_9_gram459_run0 0 0 1 10 (41842886894570) true = box27686_9_gram459_right := by decide +kernel

private def box27686_9_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram459_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_9_gram460_run0 : Option (Grid 12) := box27686_9_gram460_run0Rows.map Grid.ofRows
private theorem box27686_9_gram460_run0_eq : (box27686_9_gram459_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_9_gram460_run0 := by decide +kernel

private theorem box27686_9_gram460_run : box27686_9_gram459_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_9_gram460_run0 :=
  box27686_9_gram460_run0_eq

def box27686_9_gram460 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_9_gram460_checked : box27686_9_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram459_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram460_run (by decide +kernel)

private def box27686_9_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram459_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_9_gram461_run0 : Option (Grid 12) := box27686_9_gram461_run0Rows.map Grid.ofRows
private theorem box27686_9_gram461_run0_eq : (box27686_9_gram459_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371)) = box27686_9_gram461_run0 := by decide +kernel

private theorem box27686_9_gram461_run : box27686_9_gram459_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371) = box27686_9_gram461_run0 :=
  box27686_9_gram461_run0_eq

def box27686_9_gram461 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a471a371
private theorem box27686_9_gram461_checked : box27686_9_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram459_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram461_run (by decide +kernel)

def box27686_9_gram459 : Tree 12 := .split 2 0x84717031 1 10 (41842886894570) box27686_9_gram460 box27686_9_gram461
private theorem box27686_9_gram459_checked : box27686_9_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram458_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram459_run box27686_9_gram459_left_eq box27686_9_gram459_right_eq box27686_9_gram460_checked box27686_9_gram461_checked

private def box27686_9_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram458_right.bind (run row27686Orientation.signs 13 0x9174978387a197419180984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_9_gram462_run0 : Option (Grid 12) := box27686_9_gram462_run0Rows.map Grid.ofRows
private theorem box27686_9_gram462_run0_eq : (box27686_9_gram458_right.bind (run row27686Orientation.signs 13 0x9174978387a197419180984084a78173807387a1a47184717031)) = box27686_9_gram462_run0 := by decide +kernel

private theorem box27686_9_gram462_run : box27686_9_gram458_right.bind (run row27686Orientation.signs 13 0x9174978387a197419180984084a78173807387a1a47184717031) = box27686_9_gram462_run0 :=
  box27686_9_gram462_run0_eq

def box27686_9_gram462 : Tree 12 := .close 13 0x9174978387a197419180984084a78173807387a1a47184717031
private theorem box27686_9_gram462_checked : box27686_9_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram458_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram462_run (by decide +kernel)

def box27686_9_gram458 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram459 box27686_9_gram462
private theorem box27686_9_gram458_checked : box27686_9_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram457_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram458_run box27686_9_gram458_left_eq box27686_9_gram458_right_eq box27686_9_gram459_checked box27686_9_gram462_checked

private theorem box27686_9_gram463_run : box27686_9_gram457_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram457_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram457_right

private def box27686_9_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram457_right 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram463_left : Option (Grid 12) := box27686_9_gram463_leftRows.map Grid.ofRows
private theorem box27686_9_gram463_left_eq : splitChild? row27686Orientation.signs box27686_9_gram457_right 0 0 1 7 (-88640651402745) false = box27686_9_gram463_left := by decide +kernel

private def box27686_9_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram457_right 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram463_right : Option (Grid 12) := box27686_9_gram463_rightRows.map Grid.ofRows
private theorem box27686_9_gram463_right_eq : splitChild? row27686Orientation.signs box27686_9_gram457_right 0 0 1 7 (-88640651402745) true = box27686_9_gram463_right := by decide +kernel

private def box27686_9_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram463_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_9_gram464_run0 : Option (Grid 12) := box27686_9_gram464_run0Rows.map Grid.ofRows
private theorem box27686_9_gram464_run0_eq : (box27686_9_gram463_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_9_gram464_run0 := by decide +kernel

private theorem box27686_9_gram464_run : box27686_9_gram463_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_9_gram464_run0 :=
  box27686_9_gram464_run0_eq

private def box27686_9_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram464_run0 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram464_left : Option (Grid 12) := box27686_9_gram464_leftRows.map Grid.ofRows
private theorem box27686_9_gram464_left_eq : splitChild? row27686Orientation.signs box27686_9_gram464_run0 0 0 1 10 (41842886894570) false = box27686_9_gram464_left := by decide +kernel

private def box27686_9_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram464_run0 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram464_right : Option (Grid 12) := box27686_9_gram464_rightRows.map Grid.ofRows
private theorem box27686_9_gram464_right_eq : splitChild? row27686Orientation.signs box27686_9_gram464_run0 0 0 1 10 (41842886894570) true = box27686_9_gram464_right := by decide +kernel

private def box27686_9_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram464_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_9_gram465_run0 : Option (Grid 12) := box27686_9_gram465_run0Rows.map Grid.ofRows
private theorem box27686_9_gram465_run0_eq : (box27686_9_gram464_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_9_gram465_run0 := by decide +kernel

private theorem box27686_9_gram465_run : box27686_9_gram464_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_9_gram465_run0 :=
  box27686_9_gram465_run0_eq

def box27686_9_gram465 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_9_gram465_checked : box27686_9_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram464_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram465_run (by decide +kernel)

private def box27686_9_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram464_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_9_gram466_run0 : Option (Grid 12) := box27686_9_gram466_run0Rows.map Grid.ofRows
private theorem box27686_9_gram466_run0_eq : (box27686_9_gram464_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_9_gram466_run0 := by decide +kernel

private theorem box27686_9_gram466_run : box27686_9_gram464_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_9_gram466_run0 :=
  box27686_9_gram466_run0_eq

private def box27686_9_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram466_run0 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram466_left : Option (Grid 12) := box27686_9_gram466_leftRows.map Grid.ofRows
private theorem box27686_9_gram466_left_eq : splitChild? row27686Orientation.signs box27686_9_gram466_run0 0 0 3 7 (49173824121917) false = box27686_9_gram466_left := by decide +kernel

private def box27686_9_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram466_run0 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram466_right : Option (Grid 12) := box27686_9_gram466_rightRows.map Grid.ofRows
private theorem box27686_9_gram466_right_eq : splitChild? row27686Orientation.signs box27686_9_gram466_run0 0 0 3 7 (49173824121917) true = box27686_9_gram466_right := by decide +kernel

private def box27686_9_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram466_left.bind (run row27686Orientation.signs 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031))).map Grid.toRows)
private def box27686_9_gram467_run0 : Option (Grid 12) := box27686_9_gram467_run0Rows.map Grid.ofRows
private theorem box27686_9_gram467_run0_eq : (box27686_9_gram466_left.bind (run row27686Orientation.signs 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031)) = box27686_9_gram467_run0 := by decide +kernel

private theorem box27686_9_gram467_run : box27686_9_gram466_left.bind (run row27686Orientation.signs 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031) = box27686_9_gram467_run0 :=
  box27686_9_gram467_run0_eq

def box27686_9_gram467 : Tree 12 := .close 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031
private theorem box27686_9_gram467_checked : box27686_9_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram466_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram467_run (by decide +kernel)

private def box27686_9_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram466_right.bind (run row27686Orientation.signs 13 0x84908470981084a7807387a1403187a384939143a37143717031))).map Grid.toRows)
private def box27686_9_gram468_run0 : Option (Grid 12) := box27686_9_gram468_run0Rows.map Grid.ofRows
private theorem box27686_9_gram468_run0_eq : (box27686_9_gram466_right.bind (run row27686Orientation.signs 13 0x84908470981084a7807387a1403187a384939143a37143717031)) = box27686_9_gram468_run0 := by decide +kernel

private theorem box27686_9_gram468_run : box27686_9_gram466_right.bind (run row27686Orientation.signs 13 0x84908470981084a7807387a1403187a384939143a37143717031) = box27686_9_gram468_run0 :=
  box27686_9_gram468_run0_eq

def box27686_9_gram468 : Tree 12 := .close 13 0x84908470981084a7807387a1403187a384939143a37143717031
private theorem box27686_9_gram468_checked : box27686_9_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram466_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram468_run (by decide +kernel)

def box27686_9_gram466 : Tree 12 := .split 3 0x435154a1a471 3 7 (49173824121917) box27686_9_gram467 box27686_9_gram468
private theorem box27686_9_gram466_checked : box27686_9_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram464_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram466_run box27686_9_gram466_left_eq box27686_9_gram466_right_eq box27686_9_gram467_checked box27686_9_gram468_checked

def box27686_9_gram464 : Tree 12 := .split 1 0x7031 1 10 (41842886894570) box27686_9_gram465 box27686_9_gram466
private theorem box27686_9_gram464_checked : box27686_9_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram463_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram464_run box27686_9_gram464_left_eq box27686_9_gram464_right_eq box27686_9_gram465_checked box27686_9_gram466_checked

private def box27686_9_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram463_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_9_gram469_run0 : Option (Grid 12) := box27686_9_gram469_run0Rows.map Grid.ofRows
private theorem box27686_9_gram469_run0_eq : (box27686_9_gram463_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031)) = box27686_9_gram469_run0 := by decide +kernel

private theorem box27686_9_gram469_run : box27686_9_gram463_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031) = box27686_9_gram469_run0 :=
  box27686_9_gram469_run0_eq

def box27686_9_gram469 : Tree 12 := .close 9 0x81748490984084a7807387a1a47184717031
private theorem box27686_9_gram469_checked : box27686_9_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram463_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram469_run (by decide +kernel)

def box27686_9_gram463 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram464 box27686_9_gram469
private theorem box27686_9_gram463_checked : box27686_9_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram457_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram463_run box27686_9_gram463_left_eq box27686_9_gram463_right_eq box27686_9_gram464_checked box27686_9_gram469_checked

def box27686_9_gram457 : Tree 12 := .split 0 0x0 3 7 (37138344233359) box27686_9_gram458 box27686_9_gram463
private theorem box27686_9_gram457_checked : box27686_9_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram456_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram457_run box27686_9_gram457_left_eq box27686_9_gram457_right_eq box27686_9_gram458_checked box27686_9_gram463_checked

private def box27686_9_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram456_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_9_gram470_run0 : Option (Grid 12) := box27686_9_gram470_run0Rows.map Grid.ofRows
private theorem box27686_9_gram470_run0_eq : (box27686_9_gram456_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_9_gram470_run0 := by decide +kernel

private theorem box27686_9_gram470_run : box27686_9_gram456_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_9_gram470_run0 :=
  box27686_9_gram470_run0_eq

private def box27686_9_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram470_run0 0 0 3 7 (37138344233359) false).map Grid.toRows)
private def box27686_9_gram470_left : Option (Grid 12) := box27686_9_gram470_leftRows.map Grid.ofRows
private theorem box27686_9_gram470_left_eq : splitChild? row27686Orientation.signs box27686_9_gram470_run0 0 0 3 7 (37138344233359) false = box27686_9_gram470_left := by decide +kernel

private def box27686_9_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram470_run0 0 0 3 7 (37138344233359) true).map Grid.toRows)
private def box27686_9_gram470_right : Option (Grid 12) := box27686_9_gram470_rightRows.map Grid.ofRows
private theorem box27686_9_gram470_right_eq : splitChild? row27686Orientation.signs box27686_9_gram470_run0 0 0 3 7 (37138344233359) true = box27686_9_gram470_right := by decide +kernel

private theorem box27686_9_gram471_run : box27686_9_gram470_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram470_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram470_left

private def box27686_9_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram470_left 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram471_left : Option (Grid 12) := box27686_9_gram471_leftRows.map Grid.ofRows
private theorem box27686_9_gram471_left_eq : splitChild? row27686Orientation.signs box27686_9_gram470_left 0 0 1 7 (-88640651402745) false = box27686_9_gram471_left := by decide +kernel

private def box27686_9_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram470_left 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram471_right : Option (Grid 12) := box27686_9_gram471_rightRows.map Grid.ofRows
private theorem box27686_9_gram471_right_eq : splitChild? row27686Orientation.signs box27686_9_gram470_left 0 0 1 7 (-88640651402745) true = box27686_9_gram471_right := by decide +kernel

private def box27686_9_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram471_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031))).map Grid.toRows)
private def box27686_9_gram472_run0 : Option (Grid 12) := box27686_9_gram472_run0Rows.map Grid.ofRows
private theorem box27686_9_gram472_run0_eq : (box27686_9_gram471_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031)) = box27686_9_gram472_run0 := by decide +kernel

private theorem box27686_9_gram472_run : box27686_9_gram471_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031) = box27686_9_gram472_run0 :=
  box27686_9_gram472_run0_eq

private def box27686_9_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram472_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram472_left : Option (Grid 12) := box27686_9_gram472_leftRows.map Grid.ofRows
private theorem box27686_9_gram472_left_eq : splitChild? row27686Orientation.signs box27686_9_gram472_run0 0 0 1 10 (88640651402743) false = box27686_9_gram472_left := by decide +kernel

private def box27686_9_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram472_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram472_right : Option (Grid 12) := box27686_9_gram472_rightRows.map Grid.ofRows
private theorem box27686_9_gram472_right_eq : splitChild? row27686Orientation.signs box27686_9_gram472_run0 0 0 1 10 (88640651402743) true = box27686_9_gram472_right := by decide +kernel

private def box27686_9_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram472_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_9_gram473_run0 : Option (Grid 12) := box27686_9_gram473_run0Rows.map Grid.ofRows
private theorem box27686_9_gram473_run0_eq : (box27686_9_gram472_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371)) = box27686_9_gram473_run0 := by decide +kernel

private theorem box27686_9_gram473_run : box27686_9_gram472_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371) = box27686_9_gram473_run0 :=
  box27686_9_gram473_run0_eq

def box27686_9_gram473 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a471a371
private theorem box27686_9_gram473_checked : box27686_9_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram472_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram473_run (by decide +kernel)

private def box27686_9_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram472_right.bind (run row27686Orientation.signs 15 0x97317194917497839180984084a58573807387a187a3a34175a154a1a471))).map Grid.toRows)
private def box27686_9_gram474_run0 : Option (Grid 12) := box27686_9_gram474_run0Rows.map Grid.ofRows
private theorem box27686_9_gram474_run0_eq : (box27686_9_gram472_right.bind (run row27686Orientation.signs 15 0x97317194917497839180984084a58573807387a187a3a34175a154a1a471)) = box27686_9_gram474_run0 := by decide +kernel

private theorem box27686_9_gram474_run : box27686_9_gram472_right.bind (run row27686Orientation.signs 15 0x97317194917497839180984084a58573807387a187a3a34175a154a1a471) = box27686_9_gram474_run0 :=
  box27686_9_gram474_run0_eq

def box27686_9_gram474 : Tree 12 := .close 15 0x97317194917497839180984084a58573807387a187a3a34175a154a1a471
private theorem box27686_9_gram474_checked : box27686_9_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram472_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram474_run (by decide +kernel)

def box27686_9_gram472 : Tree 12 := .split 7 0x4031849343714351547175a17031 1 10 (88640651402743) box27686_9_gram473 box27686_9_gram474
private theorem box27686_9_gram472_checked : box27686_9_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram471_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram472_run box27686_9_gram472_left_eq box27686_9_gram472_right_eq box27686_9_gram473_checked box27686_9_gram474_checked

private def box27686_9_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram471_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031))).map Grid.toRows)
private def box27686_9_gram475_run0 : Option (Grid 12) := box27686_9_gram475_run0Rows.map Grid.ofRows
private theorem box27686_9_gram475_run0_eq : (box27686_9_gram471_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031)) = box27686_9_gram475_run0 := by decide +kernel

private theorem box27686_9_gram475_run : box27686_9_gram471_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031) = box27686_9_gram475_run0 :=
  box27686_9_gram475_run0_eq

private def box27686_9_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram475_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram475_left : Option (Grid 12) := box27686_9_gram475_leftRows.map Grid.ofRows
private theorem box27686_9_gram475_left_eq : splitChild? row27686Orientation.signs box27686_9_gram475_run0 0 0 1 10 (88640651402743) false = box27686_9_gram475_left := by decide +kernel

private def box27686_9_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram475_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram475_right : Option (Grid 12) := box27686_9_gram475_rightRows.map Grid.ofRows
private theorem box27686_9_gram475_right_eq : splitChild? row27686Orientation.signs box27686_9_gram475_run0 0 0 1 10 (88640651402743) true = box27686_9_gram475_right := by decide +kernel

private def box27686_9_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram475_left.bind (run row27686Orientation.signs 14 0x973171949174978387a1974191809840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_9_gram476_run0 : Option (Grid 12) := box27686_9_gram476_run0Rows.map Grid.ofRows
private theorem box27686_9_gram476_run0_eq : (box27686_9_gram475_left.bind (run row27686Orientation.signs 14 0x973171949174978387a1974191809840983084a78173807387a1a471)) = box27686_9_gram476_run0 := by decide +kernel

private theorem box27686_9_gram476_run : box27686_9_gram475_left.bind (run row27686Orientation.signs 14 0x973171949174978387a1974191809840983084a78173807387a1a471) = box27686_9_gram476_run0 :=
  box27686_9_gram476_run0_eq

def box27686_9_gram476 : Tree 12 := .close 14 0x973171949174978387a1974191809840983084a78173807387a1a471
private theorem box27686_9_gram476_checked : box27686_9_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram475_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram476_run (by decide +kernel)

private def box27686_9_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram475_right.bind (run row27686Orientation.signs 32 0x93a8a398987387a1a981a971a371a3419731813098107194917497839173807387a180918130917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091981091749783817387a19840914084a5849385738173807387a1403198409830849384738173807387a1547153714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_9_gram477_run0 : Option (Grid 12) := box27686_9_gram477_run0Rows.map Grid.ofRows
private theorem box27686_9_gram477_run0_eq : (box27686_9_gram475_right.bind (run row27686Orientation.signs 32 0x93a8a398987387a1a981a971a371a3419731813098107194917497839173807387a180918130917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091981091749783817387a19840914084a5849385738173807387a1403198409830849384738173807387a1547153714371437587a375a154a1a471a371)) = box27686_9_gram477_run0 := by decide +kernel

private def box27686_9_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram477_run0.bind (run row27686Orientation.signs 32 0x93a8a398987387a1a981a971a371a3419731813098107194917497839173807387a180918130917497839173807387a180918130917497839173807387a18091917481939783917387a198109174978381738073))).map Grid.toRows)
private def box27686_9_gram477_run32 : Option (Grid 12) := box27686_9_gram477_run32Rows.map Grid.ofRows
private theorem box27686_9_gram477_run32_eq : (box27686_9_gram477_run0.bind (run row27686Orientation.signs 32 0x93a8a398987387a1a981a971a371a3419731813098107194917497839173807387a180918130917497839173807387a180918130917497839173807387a18091917481939783917387a198109174978381738073)) = box27686_9_gram477_run32 := by decide +kernel

private def box27686_9_gram477_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram477_run32.bind (run row27686Orientation.signs 10 0x93a8a398987387a1a981a971a371a34197318130))).map Grid.toRows)
private def box27686_9_gram477_run64 : Option (Grid 12) := box27686_9_gram477_run64Rows.map Grid.ofRows
private theorem box27686_9_gram477_run64_eq : (box27686_9_gram477_run32.bind (run row27686Orientation.signs 10 0x93a8a398987387a1a981a971a371a34197318130)) = box27686_9_gram477_run64 := by decide +kernel

private theorem box27686_9_gram477_run : box27686_9_gram475_right.bind (run row27686Orientation.signs 74 0x93a8a398987387a1a981a971a371a3419731813098107194917497839173807387a180918130917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091981091749783817387a19840914084a5849385738173807387a1403198409830849384738173807387a1547153714371437587a375a154a1a471a371) = box27686_9_gram477_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x93a8a398987387a1a981a971a371a3419731813098107194917497839173807387a180918130917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091981091749783817387a19840914084a5849385738173807387a1403198409830849384738173807387a1547153714371437587a375a154a1a471a371 box27686_9_gram477_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x93a8a398987387a1a981a971a371a3419731813098107194917497839173807387a180918130917497839173807387a180918130917497839173807387a18091917481939783917387a198109174978381738073 box27686_9_gram477_run32_eq (box27686_9_gram477_run64_eq))

def box27686_9_gram477 : Tree 12 := .close 74 0x93a8a398987387a1a981a971a371a3419731813098107194917497839173807387a180918130917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091981091749783817387a19840914084a5849385738173807387a1403198409830849384738173807387a1547153714371437587a375a154a1a471a371
private theorem box27686_9_gram477_checked : box27686_9_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram475_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram477_run (by decide +kernel)

def box27686_9_gram475 : Tree 12 := .split 4 0x87a38471a3717031 1 10 (88640651402743) box27686_9_gram476 box27686_9_gram477
private theorem box27686_9_gram475_checked : box27686_9_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram471_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram475_run box27686_9_gram475_left_eq box27686_9_gram475_right_eq box27686_9_gram476_checked box27686_9_gram477_checked

def box27686_9_gram471 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram472 box27686_9_gram475
private theorem box27686_9_gram471_checked : box27686_9_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram470_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram471_run box27686_9_gram471_left_eq box27686_9_gram471_right_eq box27686_9_gram472_checked box27686_9_gram475_checked

private theorem box27686_9_gram478_run : box27686_9_gram470_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram470_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram470_right

private def box27686_9_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram470_right 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram478_left : Option (Grid 12) := box27686_9_gram478_leftRows.map Grid.ofRows
private theorem box27686_9_gram478_left_eq : splitChild? row27686Orientation.signs box27686_9_gram470_right 0 0 1 7 (-88640651402745) false = box27686_9_gram478_left := by decide +kernel

private def box27686_9_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram470_right 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram478_right : Option (Grid 12) := box27686_9_gram478_rightRows.map Grid.ofRows
private theorem box27686_9_gram478_right_eq : splitChild? row27686Orientation.signs box27686_9_gram470_right 0 0 1 7 (-88640651402745) true = box27686_9_gram478_right := by decide +kernel

private def box27686_9_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram478_left.bind (run row27686Orientation.signs 5 0x43714351a47154717031))).map Grid.toRows)
private def box27686_9_gram479_run0 : Option (Grid 12) := box27686_9_gram479_run0Rows.map Grid.ofRows
private theorem box27686_9_gram479_run0_eq : (box27686_9_gram478_left.bind (run row27686Orientation.signs 5 0x43714351a47154717031)) = box27686_9_gram479_run0 := by decide +kernel

private theorem box27686_9_gram479_run : box27686_9_gram478_left.bind (run row27686Orientation.signs 5 0x43714351a47154717031) = box27686_9_gram479_run0 :=
  box27686_9_gram479_run0_eq

private def box27686_9_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram479_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram479_left : Option (Grid 12) := box27686_9_gram479_leftRows.map Grid.ofRows
private theorem box27686_9_gram479_left_eq : splitChild? row27686Orientation.signs box27686_9_gram479_run0 0 0 1 10 (88640651402743) false = box27686_9_gram479_left := by decide +kernel

private def box27686_9_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram479_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram479_right : Option (Grid 12) := box27686_9_gram479_rightRows.map Grid.ofRows
private theorem box27686_9_gram479_right_eq : splitChild? row27686Orientation.signs box27686_9_gram479_run0 0 0 1 10 (88640651402743) true = box27686_9_gram479_right := by decide +kernel

private def box27686_9_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram479_left.bind (run row27686Orientation.signs 11 0x874184a08490984084938473a073807387a187a3a341))).map Grid.toRows)
private def box27686_9_gram480_run0 : Option (Grid 12) := box27686_9_gram480_run0Rows.map Grid.ofRows
private theorem box27686_9_gram480_run0_eq : (box27686_9_gram479_left.bind (run row27686Orientation.signs 11 0x874184a08490984084938473a073807387a187a3a341)) = box27686_9_gram480_run0 := by decide +kernel

private theorem box27686_9_gram480_run : box27686_9_gram479_left.bind (run row27686Orientation.signs 11 0x874184a08490984084938473a073807387a187a3a341) = box27686_9_gram480_run0 :=
  box27686_9_gram480_run0_eq

def box27686_9_gram480 : Tree 12 := .close 11 0x874184a08490984084938473a073807387a187a3a341
private theorem box27686_9_gram480_checked : box27686_9_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram479_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram480_run (by decide +kernel)

private def box27686_9_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram479_right.bind (run row27686Orientation.signs 9 0x81748490984084a78493807387a187a3a341))).map Grid.toRows)
private def box27686_9_gram481_run0 : Option (Grid 12) := box27686_9_gram481_run0Rows.map Grid.ofRows
private theorem box27686_9_gram481_run0_eq : (box27686_9_gram479_right.bind (run row27686Orientation.signs 9 0x81748490984084a78493807387a187a3a341)) = box27686_9_gram481_run0 := by decide +kernel

private theorem box27686_9_gram481_run : box27686_9_gram479_right.bind (run row27686Orientation.signs 9 0x81748490984084a78493807387a187a3a341) = box27686_9_gram481_run0 :=
  box27686_9_gram481_run0_eq

def box27686_9_gram481 : Tree 12 := .close 9 0x81748490984084a78493807387a187a3a341
private theorem box27686_9_gram481_checked : box27686_9_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram479_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram481_run (by decide +kernel)

def box27686_9_gram479 : Tree 12 := .split 5 0x43714351a47154717031 1 10 (88640651402743) box27686_9_gram480 box27686_9_gram481
private theorem box27686_9_gram479_checked : box27686_9_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram478_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram479_run box27686_9_gram479_left_eq box27686_9_gram479_right_eq box27686_9_gram480_checked box27686_9_gram481_checked

private def box27686_9_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram478_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_9_gram482_run0 : Option (Grid 12) := box27686_9_gram482_run0Rows.map Grid.ofRows
private theorem box27686_9_gram482_run0_eq : (box27686_9_gram478_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_9_gram482_run0 := by decide +kernel

private theorem box27686_9_gram482_run : box27686_9_gram478_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_9_gram482_run0 :=
  box27686_9_gram482_run0_eq

private def box27686_9_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram482_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram482_left : Option (Grid 12) := box27686_9_gram482_leftRows.map Grid.ofRows
private theorem box27686_9_gram482_left_eq : splitChild? row27686Orientation.signs box27686_9_gram482_run0 0 0 1 10 (88640651402743) false = box27686_9_gram482_left := by decide +kernel

private def box27686_9_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram482_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram482_right : Option (Grid 12) := box27686_9_gram482_rightRows.map Grid.ofRows
private theorem box27686_9_gram482_right_eq : splitChild? row27686Orientation.signs box27686_9_gram482_run0 0 0 1 10 (88640651402743) true = box27686_9_gram482_right := by decide +kernel

private def box27686_9_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram482_left.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_9_gram483_run0 : Option (Grid 12) := box27686_9_gram483_run0Rows.map Grid.ofRows
private theorem box27686_9_gram483_run0_eq : (box27686_9_gram482_left.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371)) = box27686_9_gram483_run0 := by decide +kernel

private theorem box27686_9_gram483_run : box27686_9_gram482_left.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371) = box27686_9_gram483_run0 :=
  box27686_9_gram483_run0_eq

def box27686_9_gram483 : Tree 12 := .close 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371
private theorem box27686_9_gram483_checked : box27686_9_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram482_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram483_run (by decide +kernel)

private def box27686_9_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram482_right.bind (run row27686Orientation.signs 32 0x981091a881a77194a97491748193978398739173807387a18091a481874197318490981091748193a98397839173809184718741849098109174978384a0984084a7807387a187a3a073a051a34150414031849354714371437575a154a1a471))).map Grid.toRows)
private def box27686_9_gram484_run0 : Option (Grid 12) := box27686_9_gram484_run0Rows.map Grid.ofRows
private theorem box27686_9_gram484_run0_eq : (box27686_9_gram482_right.bind (run row27686Orientation.signs 32 0x981091a881a77194a97491748193978398739173807387a18091a481874197318490981091748193a98397839173809184718741849098109174978384a0984084a7807387a187a3a073a051a34150414031849354714371437575a154a1a471)) = box27686_9_gram484_run0 := by decide +kernel

private def box27686_9_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram484_run0.bind (run row27686Orientation.signs 16 0x981091a881a77194a97491748193978398739173807387a18091a48187419731))).map Grid.toRows)
private def box27686_9_gram484_run32 : Option (Grid 12) := box27686_9_gram484_run32Rows.map Grid.ofRows
private theorem box27686_9_gram484_run32_eq : (box27686_9_gram484_run0.bind (run row27686Orientation.signs 16 0x981091a881a77194a97491748193978398739173807387a18091a48187419731)) = box27686_9_gram484_run32 := by decide +kernel

private theorem box27686_9_gram484_run : box27686_9_gram482_right.bind (run row27686Orientation.signs 48 0x981091a881a77194a97491748193978398739173807387a18091a481874197318490981091748193a98397839173809184718741849098109174978384a0984084a7807387a187a3a073a051a34150414031849354714371437575a154a1a471) = box27686_9_gram484_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x981091a881a77194a97491748193978398739173807387a18091a481874197318490981091748193a98397839173809184718741849098109174978384a0984084a7807387a187a3a073a051a34150414031849354714371437575a154a1a471 box27686_9_gram484_run0_eq (box27686_9_gram484_run32_eq)

def box27686_9_gram484 : Tree 12 := .close 48 0x981091a881a77194a97491748193978398739173807387a18091a481874197318490981091748193a98397839173809184718741849098109174978384a0984084a7807387a187a3a073a051a34150414031849354714371437575a154a1a471
private theorem box27686_9_gram484_checked : box27686_9_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram482_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram484_run (by decide +kernel)

def box27686_9_gram482 : Tree 12 := .split 1 0x7031 1 10 (88640651402743) box27686_9_gram483 box27686_9_gram484
private theorem box27686_9_gram482_checked : box27686_9_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram478_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram482_run box27686_9_gram482_left_eq box27686_9_gram482_right_eq box27686_9_gram483_checked box27686_9_gram484_checked

def box27686_9_gram478 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram479 box27686_9_gram482
private theorem box27686_9_gram478_checked : box27686_9_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram470_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram478_run box27686_9_gram478_left_eq box27686_9_gram478_right_eq box27686_9_gram479_checked box27686_9_gram482_checked

def box27686_9_gram470 : Tree 12 := .split 1 0x75a1 3 7 (37138344233359) box27686_9_gram471 box27686_9_gram478
private theorem box27686_9_gram470_checked : box27686_9_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram456_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram470_run box27686_9_gram470_left_eq box27686_9_gram470_right_eq box27686_9_gram471_checked box27686_9_gram478_checked

def box27686_9_gram456 : Tree 12 := .split 0 0x0 1 10 (65241769148657) box27686_9_gram457 box27686_9_gram470
theorem box27686_9_gram456_checked : box27686_9_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram455_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram456_run box27686_9_gram456_left_eq box27686_9_gram456_right_eq box27686_9_gram457_checked box27686_9_gram470_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
