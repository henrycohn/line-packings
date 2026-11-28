module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram214_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram244_run0 : Option (Grid 12) := box30328_28_gram244_run0Rows.map Grid.ofRows
private theorem box30328_28_gram244_run0_eq : (box30328_28_gram214_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_28_gram244_run0 := by decide +kernel

private theorem box30328_28_gram244_run : box30328_28_gram214_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_28_gram244_run0 :=
  box30328_28_gram244_run0_eq

private def box30328_28_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram244_run0 0 0 0 5 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram244_left : Option (Grid 12) := box30328_28_gram244_leftRows.map Grid.ofRows
private theorem box30328_28_gram244_left_eq : splitChild? row30328Orientation.signs box30328_28_gram244_run0 0 0 0 5 (141507325715165) false = box30328_28_gram244_left := by decide +kernel

private def box30328_28_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram244_run0 0 0 0 5 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram244_right : Option (Grid 12) := box30328_28_gram244_rightRows.map Grid.ofRows
private theorem box30328_28_gram244_right_eq : splitChild? row30328Orientation.signs box30328_28_gram244_run0 0 0 0 5 (141507325715165) true = box30328_28_gram244_right := by decide +kernel

private def box30328_28_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram244_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150))).map Grid.toRows)
private def box30328_28_gram245_run0 : Option (Grid 12) := box30328_28_gram245_run0Rows.map Grid.ofRows
private theorem box30328_28_gram245_run0_eq : (box30328_28_gram244_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150)) = box30328_28_gram245_run0 := by decide +kernel

private theorem box30328_28_gram245_run : box30328_28_gram244_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150) = box30328_28_gram245_run0 :=
  box30328_28_gram245_run0_eq

private def box30328_28_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram245_run0 0 0 0 7 (51324154950001) false).map Grid.toRows)
private def box30328_28_gram245_left : Option (Grid 12) := box30328_28_gram245_leftRows.map Grid.ofRows
private theorem box30328_28_gram245_left_eq : splitChild? row30328Orientation.signs box30328_28_gram245_run0 0 0 0 7 (51324154950001) false = box30328_28_gram245_left := by decide +kernel

private def box30328_28_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram245_run0 0 0 0 7 (51324154950001) true).map Grid.toRows)
private def box30328_28_gram245_right : Option (Grid 12) := box30328_28_gram245_rightRows.map Grid.ofRows
private theorem box30328_28_gram245_right_eq : splitChild? row30328Orientation.signs box30328_28_gram245_run0 0 0 0 7 (51324154950001) true = box30328_28_gram245_right := by decide +kernel

private def box30328_28_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram245_left.bind (run row30328Orientation.signs 9 0x20a772b5a075a051a120b210b0a7a0727210))).map Grid.toRows)
private def box30328_28_gram246_run0 : Option (Grid 12) := box30328_28_gram246_run0Rows.map Grid.ofRows
private theorem box30328_28_gram246_run0_eq : (box30328_28_gram245_left.bind (run row30328Orientation.signs 9 0x20a772b5a075a051a120b210b0a7a0727210)) = box30328_28_gram246_run0 := by decide +kernel

private theorem box30328_28_gram246_run : box30328_28_gram245_left.bind (run row30328Orientation.signs 9 0x20a772b5a075a051a120b210b0a7a0727210) = box30328_28_gram246_run0 :=
  box30328_28_gram246_run0_eq

def box30328_28_gram246 : Tree 12 := .close 9 0x20a772b5a075a051a120b210b0a7a0727210
private theorem box30328_28_gram246_checked : box30328_28_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram245_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram246_run (by decide +kernel)

private theorem box30328_28_gram247_run : box30328_28_gram245_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram245_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram245_right

private def box30328_28_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram245_right 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram247_left : Option (Grid 12) := box30328_28_gram247_leftRows.map Grid.ofRows
private theorem box30328_28_gram247_left_eq : splitChild? row30328Orientation.signs box30328_28_gram245_right 0 0 5 7 (-148820689048518) false = box30328_28_gram247_left := by decide +kernel

private def box30328_28_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram245_right 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram247_right : Option (Grid 12) := box30328_28_gram247_rightRows.map Grid.ofRows
private theorem box30328_28_gram247_right_eq : splitChild? row30328Orientation.signs box30328_28_gram245_right 0 0 5 7 (-148820689048518) true = box30328_28_gram247_right := by decide +kernel

private def box30328_28_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram247_left.bind (run row30328Orientation.signs 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram248_run0 : Option (Grid 12) := box30328_28_gram248_run0Rows.map Grid.ofRows
private theorem box30328_28_gram248_run0_eq : (box30328_28_gram247_left.bind (run row30328Orientation.signs 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75)) = box30328_28_gram248_run0 := by decide +kernel

private theorem box30328_28_gram248_run : box30328_28_gram247_left.bind (run row30328Orientation.signs 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75) = box30328_28_gram248_run0 :=
  box30328_28_gram248_run0_eq

def box30328_28_gram248 : Tree 12 := .close 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75
private theorem box30328_28_gram248_checked : box30328_28_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram247_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram248_run (by decide +kernel)

private def box30328_28_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram247_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_28_gram249_run0 : Option (Grid 12) := box30328_28_gram249_run0Rows.map Grid.ofRows
private theorem box30328_28_gram249_run0_eq : (box30328_28_gram247_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75)) = box30328_28_gram249_run0 := by decide +kernel

private theorem box30328_28_gram249_run : box30328_28_gram247_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75) = box30328_28_gram249_run0 :=
  box30328_28_gram249_run0_eq

def box30328_28_gram249 : Tree 12 := .close 7 0x50717150712072b5b2a571a5ba75
private theorem box30328_28_gram249_checked : box30328_28_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram247_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram249_run (by decide +kernel)

def box30328_28_gram247 : Tree 12 := .split 0 0x0 5 7 (-148820689048518) box30328_28_gram248 box30328_28_gram249
private theorem box30328_28_gram247_checked : box30328_28_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram245_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram247_run box30328_28_gram247_left_eq box30328_28_gram247_right_eq box30328_28_gram248_checked box30328_28_gram249_checked

def box30328_28_gram245 : Tree 12 := .split 6 0x72a0a0b57120b052a0512150 0 7 (51324154950001) box30328_28_gram246 box30328_28_gram247
private theorem box30328_28_gram245_checked : box30328_28_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram244_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram245_run box30328_28_gram245_left_eq box30328_28_gram245_right_eq box30328_28_gram246_checked box30328_28_gram247_checked

private def box30328_28_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram244_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_28_gram250_run0 : Option (Grid 12) := box30328_28_gram250_run0Rows.map Grid.ofRows
private theorem box30328_28_gram250_run0_eq : (box30328_28_gram244_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram250_run0 := by decide +kernel

private theorem box30328_28_gram250_run : box30328_28_gram244_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram250_run0 :=
  box30328_28_gram250_run0_eq

private def box30328_28_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram250_run0 0 0 0 7 (51324154950001) false).map Grid.toRows)
private def box30328_28_gram250_left : Option (Grid 12) := box30328_28_gram250_leftRows.map Grid.ofRows
private theorem box30328_28_gram250_left_eq : splitChild? row30328Orientation.signs box30328_28_gram250_run0 0 0 0 7 (51324154950001) false = box30328_28_gram250_left := by decide +kernel

private def box30328_28_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram250_run0 0 0 0 7 (51324154950001) true).map Grid.toRows)
private def box30328_28_gram250_right : Option (Grid 12) := box30328_28_gram250_rightRows.map Grid.ofRows
private theorem box30328_28_gram250_right_eq : splitChild? row30328Orientation.signs box30328_28_gram250_run0 0 0 0 7 (51324154950001) true = box30328_28_gram250_right := by decide +kernel

private theorem box30328_28_gram251_run : box30328_28_gram250_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram250_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram250_left

private def box30328_28_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram250_left 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram251_left : Option (Grid 12) := box30328_28_gram251_leftRows.map Grid.ofRows
private theorem box30328_28_gram251_left_eq : splitChild? row30328Orientation.signs box30328_28_gram250_left 0 0 5 7 (-148820689048518) false = box30328_28_gram251_left := by decide +kernel

private def box30328_28_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram250_left 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram251_right : Option (Grid 12) := box30328_28_gram251_rightRows.map Grid.ofRows
private theorem box30328_28_gram251_right_eq : splitChild? row30328Orientation.signs box30328_28_gram250_left 0 0 5 7 (-148820689048518) true = box30328_28_gram251_right := by decide +kernel

private def box30328_28_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram251_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram252_run0 : Option (Grid 12) := box30328_28_gram252_run0Rows.map Grid.ofRows
private theorem box30328_28_gram252_run0_eq : (box30328_28_gram251_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_28_gram252_run0 := by decide +kernel

private theorem box30328_28_gram252_run : box30328_28_gram251_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_28_gram252_run0 :=
  box30328_28_gram252_run0_eq

def box30328_28_gram252 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_28_gram252_checked : box30328_28_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram251_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram252_run (by decide +kernel)

private def box30328_28_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram251_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_28_gram253_run0 : Option (Grid 12) := box30328_28_gram253_run0Rows.map Grid.ofRows
private theorem box30328_28_gram253_run0_eq : (box30328_28_gram251_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_28_gram253_run0 := by decide +kernel

private theorem box30328_28_gram253_run : box30328_28_gram251_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_28_gram253_run0 :=
  box30328_28_gram253_run0_eq

def box30328_28_gram253 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_28_gram253_checked : box30328_28_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram253_run (by decide +kernel)

def box30328_28_gram251 : Tree 12 := .split 0 0x0 5 7 (-148820689048518) box30328_28_gram252 box30328_28_gram253
private theorem box30328_28_gram251_checked : box30328_28_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram250_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram251_run box30328_28_gram251_left_eq box30328_28_gram251_right_eq box30328_28_gram252_checked box30328_28_gram253_checked

private theorem box30328_28_gram254_run : box30328_28_gram250_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram250_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram250_right

private def box30328_28_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram250_right 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram254_left : Option (Grid 12) := box30328_28_gram254_leftRows.map Grid.ofRows
private theorem box30328_28_gram254_left_eq : splitChild? row30328Orientation.signs box30328_28_gram250_right 0 0 5 7 (-148820689048518) false = box30328_28_gram254_left := by decide +kernel

private def box30328_28_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram250_right 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram254_right : Option (Grid 12) := box30328_28_gram254_rightRows.map Grid.ofRows
private theorem box30328_28_gram254_right_eq : splitChild? row30328Orientation.signs box30328_28_gram250_right 0 0 5 7 (-148820689048518) true = box30328_28_gram254_right := by decide +kernel

private def box30328_28_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram254_left.bind (run row30328Orientation.signs 22 0xa075a0727052507171b072a0a270a0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram255_run0 : Option (Grid 12) := box30328_28_gram255_run0Rows.map Grid.ofRows
private theorem box30328_28_gram255_run0_eq : (box30328_28_gram254_left.bind (run row30328Orientation.signs 22 0xa075a0727052507171b072a0a270a0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_28_gram255_run0 := by decide +kernel

private theorem box30328_28_gram255_run : box30328_28_gram254_left.bind (run row30328Orientation.signs 22 0xa075a0727052507171b072a0a270a0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75) = box30328_28_gram255_run0 :=
  box30328_28_gram255_run0_eq

def box30328_28_gram255 : Tree 12 := .close 22 0xa075a0727052507171b072a0a270a0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_28_gram255_checked : box30328_28_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram254_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram255_run (by decide +kernel)

private def box30328_28_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram254_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75))).map Grid.toRows)
private def box30328_28_gram256_run0 : Option (Grid 12) := box30328_28_gram256_run0Rows.map Grid.ofRows
private theorem box30328_28_gram256_run0_eq : (box30328_28_gram254_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75)) = box30328_28_gram256_run0 := by decide +kernel

private theorem box30328_28_gram256_run : box30328_28_gram254_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75) = box30328_28_gram256_run0 :=
  box30328_28_gram256_run0_eq

def box30328_28_gram256 : Tree 12 := .close 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75
private theorem box30328_28_gram256_checked : box30328_28_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram254_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram256_run (by decide +kernel)

def box30328_28_gram254 : Tree 12 := .split 0 0x0 5 7 (-148820689048518) box30328_28_gram255 box30328_28_gram256
private theorem box30328_28_gram254_checked : box30328_28_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram250_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram254_run box30328_28_gram254_left_eq box30328_28_gram254_right_eq box30328_28_gram255_checked box30328_28_gram256_checked

def box30328_28_gram250 : Tree 12 := .split 1 0x2150 0 7 (51324154950001) box30328_28_gram251 box30328_28_gram254
private theorem box30328_28_gram250_checked : box30328_28_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram244_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram250_run box30328_28_gram250_left_eq box30328_28_gram250_right_eq box30328_28_gram251_checked box30328_28_gram254_checked

def box30328_28_gram244 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (141507325715165) box30328_28_gram245 box30328_28_gram250
theorem box30328_28_gram244_checked : box30328_28_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram214_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram244_run box30328_28_gram244_left_eq box30328_28_gram244_right_eq box30328_28_gram245_checked box30328_28_gram250_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
