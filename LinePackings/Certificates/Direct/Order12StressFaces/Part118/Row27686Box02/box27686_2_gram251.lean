module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_2_gram251_run : box27686_2_gram250_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram250_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram250_left

private def box27686_2_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram250_left 0 0 3 7 (58779072844155) false).map Grid.toRows)
private def box27686_2_gram251_left : Option (Grid 12) := box27686_2_gram251_leftRows.map Grid.ofRows
private theorem box27686_2_gram251_left_eq : splitChild? row27686Orientation.signs box27686_2_gram250_left 0 0 3 7 (58779072844155) false = box27686_2_gram251_left := by decide +kernel

private def box27686_2_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram250_left 0 0 3 7 (58779072844155) true).map Grid.toRows)
private def box27686_2_gram251_right : Option (Grid 12) := box27686_2_gram251_rightRows.map Grid.ofRows
private theorem box27686_2_gram251_right_eq : splitChild? row27686Orientation.signs box27686_2_gram250_left 0 0 3 7 (58779072844155) true = box27686_2_gram251_right := by decide +kernel

private theorem box27686_2_gram252_run : box27686_2_gram251_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram251_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram251_left

private def box27686_2_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram251_left 0 0 1 7 (-156926711306594) false).map Grid.toRows)
private def box27686_2_gram252_left : Option (Grid 12) := box27686_2_gram252_leftRows.map Grid.ofRows
private theorem box27686_2_gram252_left_eq : splitChild? row27686Orientation.signs box27686_2_gram251_left 0 0 1 7 (-156926711306594) false = box27686_2_gram252_left := by decide +kernel

private def box27686_2_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram251_left 0 0 1 7 (-156926711306594) true).map Grid.toRows)
private def box27686_2_gram252_right : Option (Grid 12) := box27686_2_gram252_rightRows.map Grid.ofRows
private theorem box27686_2_gram252_right_eq : splitChild? row27686Orientation.signs box27686_2_gram251_left 0 0 1 7 (-156926711306594) true = box27686_2_gram252_right := by decide +kernel

private def box27686_2_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram252_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_2_gram253_run0 : Option (Grid 12) := box27686_2_gram253_run0Rows.map Grid.ofRows
private theorem box27686_2_gram253_run0_eq : (box27686_2_gram252_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_2_gram253_run0 := by decide +kernel

private theorem box27686_2_gram253_run : box27686_2_gram252_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_2_gram253_run0 :=
  box27686_2_gram253_run0_eq

def box27686_2_gram253 : Tree 12 := .close 2 0x31203271
private theorem box27686_2_gram253_checked : box27686_2_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram252_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram253_run (by decide +kernel)

private theorem box27686_2_gram254_run : box27686_2_gram252_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram252_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram252_right

private def box27686_2_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram252_right 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram254_left : Option (Grid 12) := box27686_2_gram254_leftRows.map Grid.ofRows
private theorem box27686_2_gram254_left_eq : splitChild? row27686Orientation.signs box27686_2_gram252_right 0 0 1 10 (62096059921958) false = box27686_2_gram254_left := by decide +kernel

private def box27686_2_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram252_right 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram254_right : Option (Grid 12) := box27686_2_gram254_rightRows.map Grid.ofRows
private theorem box27686_2_gram254_right_eq : splitChild? row27686Orientation.signs box27686_2_gram252_right 0 0 1 10 (62096059921958) true = box27686_2_gram254_right := by decide +kernel

private theorem box27686_2_gram255_run : box27686_2_gram254_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram254_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram254_left

private def box27686_2_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram254_left 0 0 3 7 (34518578818362) false).map Grid.toRows)
private def box27686_2_gram255_left : Option (Grid 12) := box27686_2_gram255_leftRows.map Grid.ofRows
private theorem box27686_2_gram255_left_eq : splitChild? row27686Orientation.signs box27686_2_gram254_left 0 0 3 7 (34518578818362) false = box27686_2_gram255_left := by decide +kernel

private def box27686_2_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram254_left 0 0 3 7 (34518578818362) true).map Grid.toRows)
private def box27686_2_gram255_right : Option (Grid 12) := box27686_2_gram255_rightRows.map Grid.ofRows
private theorem box27686_2_gram255_right_eq : splitChild? row27686Orientation.signs box27686_2_gram254_left 0 0 3 7 (34518578818362) true = box27686_2_gram255_right := by decide +kernel

private theorem box27686_2_gram256_run : box27686_2_gram255_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram255_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram255_left

private def box27686_2_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram255_left 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram256_left : Option (Grid 12) := box27686_2_gram256_leftRows.map Grid.ofRows
private theorem box27686_2_gram256_left_eq : splitChild? row27686Orientation.signs box27686_2_gram255_left 0 0 1 7 (-133219048460435) false = box27686_2_gram256_left := by decide +kernel

private def box27686_2_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram255_left 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram256_right : Option (Grid 12) := box27686_2_gram256_rightRows.map Grid.ofRows
private theorem box27686_2_gram256_right_eq : splitChild? row27686Orientation.signs box27686_2_gram255_left 0 0 1 7 (-133219048460435) true = box27686_2_gram256_right := by decide +kernel

private def box27686_2_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram256_left.bind (run row27686Orientation.signs 9 0x907340319740849343714370a47154717031))).map Grid.toRows)
private def box27686_2_gram257_run0 : Option (Grid 12) := box27686_2_gram257_run0Rows.map Grid.ofRows
private theorem box27686_2_gram257_run0_eq : (box27686_2_gram256_left.bind (run row27686Orientation.signs 9 0x907340319740849343714370a47154717031)) = box27686_2_gram257_run0 := by decide +kernel

private theorem box27686_2_gram257_run : box27686_2_gram256_left.bind (run row27686Orientation.signs 9 0x907340319740849343714370a47154717031) = box27686_2_gram257_run0 :=
  box27686_2_gram257_run0_eq

private def box27686_2_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram257_run0 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram257_left : Option (Grid 12) := box27686_2_gram257_leftRows.map Grid.ofRows
private theorem box27686_2_gram257_left_eq : splitChild? row27686Orientation.signs box27686_2_gram257_run0 0 0 1 10 (38388397075799) false = box27686_2_gram257_left := by decide +kernel

private def box27686_2_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram257_run0 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram257_right : Option (Grid 12) := box27686_2_gram257_rightRows.map Grid.ofRows
private theorem box27686_2_gram257_right_eq : splitChild? row27686Orientation.signs box27686_2_gram257_run0 0 0 1 10 (38388397075799) true = box27686_2_gram257_right := by decide +kernel

private def box27686_2_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram257_left.bind (run row27686Orientation.signs 9 0x87a187418730809484a184a585a154a1a471))).map Grid.toRows)
private def box27686_2_gram258_run0 : Option (Grid 12) := box27686_2_gram258_run0Rows.map Grid.ofRows
private theorem box27686_2_gram258_run0_eq : (box27686_2_gram257_left.bind (run row27686Orientation.signs 9 0x87a187418730809484a184a585a154a1a471)) = box27686_2_gram258_run0 := by decide +kernel

private theorem box27686_2_gram258_run : box27686_2_gram257_left.bind (run row27686Orientation.signs 9 0x87a187418730809484a184a585a154a1a471) = box27686_2_gram258_run0 :=
  box27686_2_gram258_run0_eq

def box27686_2_gram258 : Tree 12 := .close 9 0x87a187418730809484a184a585a154a1a471
private theorem box27686_2_gram258_checked : box27686_2_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram257_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram258_run (by decide +kernel)

private def box27686_2_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram257_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_2_gram259_run0 : Option (Grid 12) := box27686_2_gram259_run0Rows.map Grid.ofRows
private theorem box27686_2_gram259_run0_eq : (box27686_2_gram257_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_2_gram259_run0 := by decide +kernel

private theorem box27686_2_gram259_run : box27686_2_gram257_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_2_gram259_run0 :=
  box27686_2_gram259_run0_eq

def box27686_2_gram259 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_2_gram259_checked : box27686_2_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram257_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram259_run (by decide +kernel)

def box27686_2_gram257 : Tree 12 := .split 9 0x907340319740849343714370a47154717031 1 10 (38388397075799) box27686_2_gram258 box27686_2_gram259
private theorem box27686_2_gram257_checked : box27686_2_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram256_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram257_run box27686_2_gram257_left_eq box27686_2_gram257_right_eq box27686_2_gram258_checked box27686_2_gram259_checked

private def box27686_2_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram256_right.bind (run row27686Orientation.signs 3 0xa47197417031))).map Grid.toRows)
private def box27686_2_gram260_run0 : Option (Grid 12) := box27686_2_gram260_run0Rows.map Grid.ofRows
private theorem box27686_2_gram260_run0_eq : (box27686_2_gram256_right.bind (run row27686Orientation.signs 3 0xa47197417031)) = box27686_2_gram260_run0 := by decide +kernel

private theorem box27686_2_gram260_run : box27686_2_gram256_right.bind (run row27686Orientation.signs 3 0xa47197417031) = box27686_2_gram260_run0 :=
  box27686_2_gram260_run0_eq

private def box27686_2_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram260_run0 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram260_left : Option (Grid 12) := box27686_2_gram260_leftRows.map Grid.ofRows
private theorem box27686_2_gram260_left_eq : splitChild? row27686Orientation.signs box27686_2_gram260_run0 0 0 1 10 (38388397075799) false = box27686_2_gram260_left := by decide +kernel

private def box27686_2_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram260_run0 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram260_right : Option (Grid 12) := box27686_2_gram260_rightRows.map Grid.ofRows
private theorem box27686_2_gram260_right_eq : splitChild? row27686Orientation.signs box27686_2_gram260_run0 0 0 1 10 (38388397075799) true = box27686_2_gram260_right := by decide +kernel

private def box27686_2_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram260_left.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_2_gram261_run0 : Option (Grid 12) := box27686_2_gram261_run0Rows.map Grid.ofRows
private theorem box27686_2_gram261_run0_eq : (box27686_2_gram260_left.bind (run row27686Orientation.signs 1 0xa341)) = box27686_2_gram261_run0 := by decide +kernel

private theorem box27686_2_gram261_run : box27686_2_gram260_left.bind (run row27686Orientation.signs 1 0xa341) = box27686_2_gram261_run0 :=
  box27686_2_gram261_run0_eq

private def box27686_2_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram261_run0 0 0 3 7 (22388331805466) false).map Grid.toRows)
private def box27686_2_gram261_left : Option (Grid 12) := box27686_2_gram261_leftRows.map Grid.ofRows
private theorem box27686_2_gram261_left_eq : splitChild? row27686Orientation.signs box27686_2_gram261_run0 0 0 3 7 (22388331805466) false = box27686_2_gram261_left := by decide +kernel

private def box27686_2_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram261_run0 0 0 3 7 (22388331805466) true).map Grid.toRows)
private def box27686_2_gram261_right : Option (Grid 12) := box27686_2_gram261_rightRows.map Grid.ofRows
private theorem box27686_2_gram261_right_eq : splitChild? row27686Orientation.signs box27686_2_gram261_run0 0 0 3 7 (22388331805466) true = box27686_2_gram261_right := by decide +kernel

private def box27686_2_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram261_left.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371))).map Grid.toRows)
private def box27686_2_gram262_run0 : Option (Grid 12) := box27686_2_gram262_run0Rows.map Grid.ofRows
private theorem box27686_2_gram262_run0_eq : (box27686_2_gram261_left.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371)) = box27686_2_gram262_run0 := by decide +kernel

private theorem box27686_2_gram262_run : box27686_2_gram261_left.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371) = box27686_2_gram262_run0 :=
  box27686_2_gram262_run0_eq

def box27686_2_gram262 : Tree 12 := .close 7 0x90839873807387a1974087a3a371
private theorem box27686_2_gram262_checked : box27686_2_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram262_run (by decide +kernel)

private def box27686_2_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram261_right.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371))).map Grid.toRows)
private def box27686_2_gram263_run0 : Option (Grid 12) := box27686_2_gram263_run0Rows.map Grid.ofRows
private theorem box27686_2_gram263_run0_eq : (box27686_2_gram261_right.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371)) = box27686_2_gram263_run0 := by decide +kernel

private theorem box27686_2_gram263_run : box27686_2_gram261_right.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371) = box27686_2_gram263_run0 :=
  box27686_2_gram263_run0_eq

def box27686_2_gram263 : Tree 12 := .close 7 0x90839873807387a1974087a3a371
private theorem box27686_2_gram263_checked : box27686_2_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram261_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram263_run (by decide +kernel)

def box27686_2_gram261 : Tree 12 := .split 1 0xa341 3 7 (22388331805466) box27686_2_gram262 box27686_2_gram263
private theorem box27686_2_gram261_checked : box27686_2_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram260_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram261_run box27686_2_gram261_left_eq box27686_2_gram261_right_eq box27686_2_gram262_checked box27686_2_gram263_checked

private def box27686_2_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram260_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a34140314371435154a1a471))).map Grid.toRows)
private def box27686_2_gram264_run0 : Option (Grid 12) := box27686_2_gram264_run0Rows.map Grid.ofRows
private theorem box27686_2_gram264_run0_eq : (box27686_2_gram260_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a34140314371435154a1a471)) = box27686_2_gram264_run0 := by decide +kernel

private theorem box27686_2_gram264_run : box27686_2_gram260_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a34140314371435154a1a471) = box27686_2_gram264_run0 :=
  box27686_2_gram264_run0_eq

def box27686_2_gram264 : Tree 12 := .close 11 0x987387a19871974087a3a34140314371435154a1a471
private theorem box27686_2_gram264_checked : box27686_2_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram260_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram264_run (by decide +kernel)

def box27686_2_gram260 : Tree 12 := .split 3 0xa47197417031 1 10 (38388397075799) box27686_2_gram261 box27686_2_gram264
private theorem box27686_2_gram260_checked : box27686_2_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram256_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram260_run box27686_2_gram260_left_eq box27686_2_gram260_right_eq box27686_2_gram261_checked box27686_2_gram264_checked

def box27686_2_gram256 : Tree 12 := .split 0 0x0 1 7 (-133219048460435) box27686_2_gram257 box27686_2_gram260
private theorem box27686_2_gram256_checked : box27686_2_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram255_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram256_run box27686_2_gram256_left_eq box27686_2_gram256_right_eq box27686_2_gram257_checked box27686_2_gram260_checked

private def box27686_2_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram255_right.bind (run row27686Orientation.signs 2 0x97419173))).map Grid.toRows)
private def box27686_2_gram265_run0 : Option (Grid 12) := box27686_2_gram265_run0Rows.map Grid.ofRows
private theorem box27686_2_gram265_run0_eq : (box27686_2_gram255_right.bind (run row27686Orientation.signs 2 0x97419173)) = box27686_2_gram265_run0 := by decide +kernel

private theorem box27686_2_gram265_run : box27686_2_gram255_right.bind (run row27686Orientation.signs 2 0x97419173) = box27686_2_gram265_run0 :=
  box27686_2_gram265_run0_eq

private def box27686_2_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram265_run0 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram265_left : Option (Grid 12) := box27686_2_gram265_leftRows.map Grid.ofRows
private theorem box27686_2_gram265_left_eq : splitChild? row27686Orientation.signs box27686_2_gram265_run0 0 0 1 7 (-133219048460435) false = box27686_2_gram265_left := by decide +kernel

private def box27686_2_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram265_run0 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram265_right : Option (Grid 12) := box27686_2_gram265_rightRows.map Grid.ofRows
private theorem box27686_2_gram265_right_eq : splitChild? row27686Orientation.signs box27686_2_gram265_run0 0 0 1 7 (-133219048460435) true = box27686_2_gram265_right := by decide +kernel

private def box27686_2_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram265_left.bind (run row27686Orientation.signs 11 0x73a88793a34187909870437097408073a47143717031))).map Grid.toRows)
private def box27686_2_gram266_run0 : Option (Grid 12) := box27686_2_gram266_run0Rows.map Grid.ofRows
private theorem box27686_2_gram266_run0_eq : (box27686_2_gram265_left.bind (run row27686Orientation.signs 11 0x73a88793a34187909870437097408073a47143717031)) = box27686_2_gram266_run0 := by decide +kernel

private theorem box27686_2_gram266_run : box27686_2_gram265_left.bind (run row27686Orientation.signs 11 0x73a88793a34187909870437097408073a47143717031) = box27686_2_gram266_run0 :=
  box27686_2_gram266_run0_eq

def box27686_2_gram266 : Tree 12 := .close 11 0x73a88793a34187909870437097408073a47143717031
private theorem box27686_2_gram266_checked : box27686_2_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram265_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram266_run (by decide +kernel)

private theorem box27686_2_gram267_run : box27686_2_gram265_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram265_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram265_right

private def box27686_2_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram265_right 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram267_left : Option (Grid 12) := box27686_2_gram267_leftRows.map Grid.ofRows
private theorem box27686_2_gram267_left_eq : splitChild? row27686Orientation.signs box27686_2_gram265_right 0 0 1 10 (38388397075799) false = box27686_2_gram267_left := by decide +kernel

private def box27686_2_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram265_right 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram267_right : Option (Grid 12) := box27686_2_gram267_rightRows.map Grid.ofRows
private theorem box27686_2_gram267_right_eq : splitChild? row27686Orientation.signs box27686_2_gram265_right 0 0 1 10 (38388397075799) true = box27686_2_gram267_right := by decide +kernel

private def box27686_2_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram267_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_2_gram268_run0 : Option (Grid 12) := box27686_2_gram268_run0Rows.map Grid.ofRows
private theorem box27686_2_gram268_run0_eq : (box27686_2_gram267_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_2_gram268_run0 := by decide +kernel

private theorem box27686_2_gram268_run : box27686_2_gram267_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_2_gram268_run0 :=
  box27686_2_gram268_run0_eq

private def box27686_2_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram268_run0 0 0 3 7 (46648825831258) false).map Grid.toRows)
private def box27686_2_gram268_left : Option (Grid 12) := box27686_2_gram268_leftRows.map Grid.ofRows
private theorem box27686_2_gram268_left_eq : splitChild? row27686Orientation.signs box27686_2_gram268_run0 0 0 3 7 (46648825831258) false = box27686_2_gram268_left := by decide +kernel

private def box27686_2_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram268_run0 0 0 3 7 (46648825831258) true).map Grid.toRows)
private def box27686_2_gram268_right : Option (Grid 12) := box27686_2_gram268_rightRows.map Grid.ofRows
private theorem box27686_2_gram268_right_eq : splitChild? row27686Orientation.signs box27686_2_gram268_run0 0 0 3 7 (46648825831258) true = box27686_2_gram268_right := by decide +kernel

private def box27686_2_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram268_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031))).map Grid.toRows)
private def box27686_2_gram269_run0 : Option (Grid 12) := box27686_2_gram269_run0Rows.map Grid.ofRows
private theorem box27686_2_gram269_run0_eq : (box27686_2_gram268_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031)) = box27686_2_gram269_run0 := by decide +kernel

private theorem box27686_2_gram269_run : box27686_2_gram268_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031) = box27686_2_gram269_run0 :=
  box27686_2_gram269_run0_eq

def box27686_2_gram269 : Tree 12 := .close 9 0x90839873807387a1974087a3a371a3417031
private theorem box27686_2_gram269_checked : box27686_2_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram268_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram269_run (by decide +kernel)

private def box27686_2_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram268_right.bind (run row27686Orientation.signs 11 0x90839873807387a187a3a371a3414370974043717031))).map Grid.toRows)
private def box27686_2_gram270_run0 : Option (Grid 12) := box27686_2_gram270_run0Rows.map Grid.ofRows
private theorem box27686_2_gram270_run0_eq : (box27686_2_gram268_right.bind (run row27686Orientation.signs 11 0x90839873807387a187a3a371a3414370974043717031)) = box27686_2_gram270_run0 := by decide +kernel

private theorem box27686_2_gram270_run : box27686_2_gram268_right.bind (run row27686Orientation.signs 11 0x90839873807387a187a3a371a3414370974043717031) = box27686_2_gram270_run0 :=
  box27686_2_gram270_run0_eq

def box27686_2_gram270 : Tree 12 := .close 11 0x90839873807387a187a3a371a3414370974043717031
private theorem box27686_2_gram270_checked : box27686_2_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram268_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram270_run (by decide +kernel)

def box27686_2_gram268 : Tree 12 := .split 1 0xa471 3 7 (46648825831258) box27686_2_gram269 box27686_2_gram270
private theorem box27686_2_gram268_checked : box27686_2_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram267_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram268_run box27686_2_gram268_left_eq box27686_2_gram268_right_eq box27686_2_gram269_checked box27686_2_gram270_checked

private def box27686_2_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram267_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_2_gram271_run0 : Option (Grid 12) := box27686_2_gram271_run0Rows.map Grid.ofRows
private theorem box27686_2_gram271_run0_eq : (box27686_2_gram267_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_2_gram271_run0 := by decide +kernel

private theorem box27686_2_gram271_run : box27686_2_gram267_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_2_gram271_run0 :=
  box27686_2_gram271_run0_eq

private def box27686_2_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram271_run0 0 0 3 7 (46648825831258) false).map Grid.toRows)
private def box27686_2_gram271_left : Option (Grid 12) := box27686_2_gram271_leftRows.map Grid.ofRows
private theorem box27686_2_gram271_left_eq : splitChild? row27686Orientation.signs box27686_2_gram271_run0 0 0 3 7 (46648825831258) false = box27686_2_gram271_left := by decide +kernel

private def box27686_2_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram271_run0 0 0 3 7 (46648825831258) true).map Grid.toRows)
private def box27686_2_gram271_right : Option (Grid 12) := box27686_2_gram271_rightRows.map Grid.ofRows
private theorem box27686_2_gram271_right_eq : splitChild? row27686Orientation.signs box27686_2_gram271_run0 0 0 3 7 (46648825831258) true = box27686_2_gram271_right := by decide +kernel

private def box27686_2_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram271_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_2_gram272_run0 : Option (Grid 12) := box27686_2_gram272_run0Rows.map Grid.ofRows
private theorem box27686_2_gram272_run0_eq : (box27686_2_gram271_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_2_gram272_run0 := by decide +kernel

private theorem box27686_2_gram272_run : box27686_2_gram271_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_2_gram272_run0 :=
  box27686_2_gram272_run0_eq

def box27686_2_gram272 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_2_gram272_checked : box27686_2_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram271_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram272_run (by decide +kernel)

private def box27686_2_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram271_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_2_gram273_run0 : Option (Grid 12) := box27686_2_gram273_run0Rows.map Grid.ofRows
private theorem box27686_2_gram273_run0_eq : (box27686_2_gram271_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_2_gram273_run0 := by decide +kernel

private theorem box27686_2_gram273_run : box27686_2_gram271_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_2_gram273_run0 :=
  box27686_2_gram273_run0_eq

def box27686_2_gram273 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_2_gram273_checked : box27686_2_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram271_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram273_run (by decide +kernel)

def box27686_2_gram271 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (46648825831258) box27686_2_gram272 box27686_2_gram273
private theorem box27686_2_gram271_checked : box27686_2_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram267_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram271_run box27686_2_gram271_left_eq box27686_2_gram271_right_eq box27686_2_gram272_checked box27686_2_gram273_checked

def box27686_2_gram267 : Tree 12 := .split 0 0x0 1 10 (38388397075799) box27686_2_gram268 box27686_2_gram271
private theorem box27686_2_gram267_checked : box27686_2_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram265_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram267_run box27686_2_gram267_left_eq box27686_2_gram267_right_eq box27686_2_gram268_checked box27686_2_gram271_checked

def box27686_2_gram265 : Tree 12 := .split 2 0x97419173 1 7 (-133219048460435) box27686_2_gram266 box27686_2_gram267
private theorem box27686_2_gram265_checked : box27686_2_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram255_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram265_run box27686_2_gram265_left_eq box27686_2_gram265_right_eq box27686_2_gram266_checked box27686_2_gram267_checked

def box27686_2_gram255 : Tree 12 := .split 0 0x0 3 7 (34518578818362) box27686_2_gram256 box27686_2_gram265
private theorem box27686_2_gram255_checked : box27686_2_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram254_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram255_run box27686_2_gram255_left_eq box27686_2_gram255_right_eq box27686_2_gram256_checked box27686_2_gram265_checked

private def box27686_2_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram254_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_2_gram274_run0 : Option (Grid 12) := box27686_2_gram274_run0Rows.map Grid.ofRows
private theorem box27686_2_gram274_run0_eq : (box27686_2_gram254_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_2_gram274_run0 := by decide +kernel

private theorem box27686_2_gram274_run : box27686_2_gram254_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_2_gram274_run0 :=
  box27686_2_gram274_run0_eq

private def box27686_2_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram274_run0 0 0 3 7 (34518578818362) false).map Grid.toRows)
private def box27686_2_gram274_left : Option (Grid 12) := box27686_2_gram274_leftRows.map Grid.ofRows
private theorem box27686_2_gram274_left_eq : splitChild? row27686Orientation.signs box27686_2_gram274_run0 0 0 3 7 (34518578818362) false = box27686_2_gram274_left := by decide +kernel

private def box27686_2_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram274_run0 0 0 3 7 (34518578818362) true).map Grid.toRows)
private def box27686_2_gram274_right : Option (Grid 12) := box27686_2_gram274_rightRows.map Grid.ofRows
private theorem box27686_2_gram274_right_eq : splitChild? row27686Orientation.signs box27686_2_gram274_run0 0 0 3 7 (34518578818362) true = box27686_2_gram274_right := by decide +kernel

private theorem box27686_2_gram275_run : box27686_2_gram274_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram274_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram274_left

private def box27686_2_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram274_left 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram275_left : Option (Grid 12) := box27686_2_gram275_leftRows.map Grid.ofRows
private theorem box27686_2_gram275_left_eq : splitChild? row27686Orientation.signs box27686_2_gram274_left 0 0 1 7 (-133219048460435) false = box27686_2_gram275_left := by decide +kernel

private def box27686_2_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram274_left 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram275_right : Option (Grid 12) := box27686_2_gram275_rightRows.map Grid.ofRows
private theorem box27686_2_gram275_right_eq : splitChild? row27686Orientation.signs box27686_2_gram274_left 0 0 1 7 (-133219048460435) true = box27686_2_gram275_right := by decide +kernel

private def box27686_2_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram275_left.bind (run row27686Orientation.signs 8 0x974090739740403143714370a4717031))).map Grid.toRows)
private def box27686_2_gram276_run0 : Option (Grid 12) := box27686_2_gram276_run0Rows.map Grid.ofRows
private theorem box27686_2_gram276_run0_eq : (box27686_2_gram275_left.bind (run row27686Orientation.signs 8 0x974090739740403143714370a4717031)) = box27686_2_gram276_run0 := by decide +kernel

private theorem box27686_2_gram276_run : box27686_2_gram275_left.bind (run row27686Orientation.signs 8 0x974090739740403143714370a4717031) = box27686_2_gram276_run0 :=
  box27686_2_gram276_run0_eq

private def box27686_2_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram276_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram276_left : Option (Grid 12) := box27686_2_gram276_leftRows.map Grid.ofRows
private theorem box27686_2_gram276_left_eq : splitChild? row27686Orientation.signs box27686_2_gram276_run0 0 0 1 10 (85803722768117) false = box27686_2_gram276_left := by decide +kernel

private def box27686_2_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram276_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram276_right : Option (Grid 12) := box27686_2_gram276_rightRows.map Grid.ofRows
private theorem box27686_2_gram276_right_eq : splitChild? row27686Orientation.signs box27686_2_gram276_run0 0 0 1 10 (85803722768117) true = box27686_2_gram276_right := by decide +kernel

private def box27686_2_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram276_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_2_gram277_run0 : Option (Grid 12) := box27686_2_gram277_run0Rows.map Grid.ofRows
private theorem box27686_2_gram277_run0_eq : (box27686_2_gram276_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_2_gram277_run0 := by decide +kernel

private theorem box27686_2_gram277_run : box27686_2_gram276_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_2_gram277_run0 :=
  box27686_2_gram277_run0_eq

def box27686_2_gram277 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_2_gram277_checked : box27686_2_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram276_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram277_run (by decide +kernel)

private def box27686_2_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram276_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a9839870a9408073a05187a3a073507375a1a471a341))).map Grid.toRows)
private def box27686_2_gram278_run0 : Option (Grid 12) := box27686_2_gram278_run0Rows.map Grid.ofRows
private theorem box27686_2_gram278_run0_eq : (box27686_2_gram276_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a9839870a9408073a05187a3a073507375a1a471a341)) = box27686_2_gram278_run0 := by decide +kernel

private theorem box27686_2_gram278_run : box27686_2_gram276_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a9839870a9408073a05187a3a073507375a1a471a341) = box27686_2_gram278_run0 :=
  box27686_2_gram278_run0_eq

def box27686_2_gram278 : Tree 12 := .close 14 0xa09790a4a094a9839870a9408073a05187a3a073507375a1a471a341
private theorem box27686_2_gram278_checked : box27686_2_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram276_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram278_run (by decide +kernel)

def box27686_2_gram276 : Tree 12 := .split 8 0x974090739740403143714370a4717031 1 10 (85803722768117) box27686_2_gram277 box27686_2_gram278
private theorem box27686_2_gram276_checked : box27686_2_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram275_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram276_run box27686_2_gram276_left_eq box27686_2_gram276_right_eq box27686_2_gram277_checked box27686_2_gram278_checked

private def box27686_2_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram275_right.bind (run row27686Orientation.signs 8 0x917397404371435154a1a47197417031))).map Grid.toRows)
private def box27686_2_gram279_run0 : Option (Grid 12) := box27686_2_gram279_run0Rows.map Grid.ofRows
private theorem box27686_2_gram279_run0_eq : (box27686_2_gram275_right.bind (run row27686Orientation.signs 8 0x917397404371435154a1a47197417031)) = box27686_2_gram279_run0 := by decide +kernel

private theorem box27686_2_gram279_run : box27686_2_gram275_right.bind (run row27686Orientation.signs 8 0x917397404371435154a1a47197417031) = box27686_2_gram279_run0 :=
  box27686_2_gram279_run0_eq

private def box27686_2_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram279_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram279_left : Option (Grid 12) := box27686_2_gram279_leftRows.map Grid.ofRows
private theorem box27686_2_gram279_left_eq : splitChild? row27686Orientation.signs box27686_2_gram279_run0 0 0 1 10 (85803722768117) false = box27686_2_gram279_left := by decide +kernel

private def box27686_2_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram279_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram279_right : Option (Grid 12) := box27686_2_gram279_rightRows.map Grid.ofRows
private theorem box27686_2_gram279_right_eq : splitChild? row27686Orientation.signs box27686_2_gram279_run0 0 0 1 10 (85803722768117) true = box27686_2_gram279_right := by decide +kernel

private def box27686_2_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram279_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_2_gram280_run0 : Option (Grid 12) := box27686_2_gram280_run0Rows.map Grid.ofRows
private theorem box27686_2_gram280_run0_eq : (box27686_2_gram279_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_2_gram280_run0 := by decide +kernel

private theorem box27686_2_gram280_run : box27686_2_gram279_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_2_gram280_run0 :=
  box27686_2_gram280_run0_eq

def box27686_2_gram280 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_2_gram280_checked : box27686_2_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram279_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram280_run (by decide +kernel)

private def box27686_2_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram279_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a19871a94087a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_2_gram281_run0 : Option (Grid 12) := box27686_2_gram281_run0Rows.map Grid.ofRows
private theorem box27686_2_gram281_run0_eq : (box27686_2_gram279_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a19871a94087a3a051a341a041507375a1a471)) = box27686_2_gram281_run0 := by decide +kernel

private theorem box27686_2_gram281_run : box27686_2_gram279_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a19871a94087a3a051a341a041507375a1a471) = box27686_2_gram281_run0 :=
  box27686_2_gram281_run0_eq

def box27686_2_gram281 : Tree 12 := .close 13 0x90a8a983807387a19871a94087a3a051a341a041507375a1a471
private theorem box27686_2_gram281_checked : box27686_2_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram279_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram281_run (by decide +kernel)

def box27686_2_gram279 : Tree 12 := .split 8 0x917397404371435154a1a47197417031 1 10 (85803722768117) box27686_2_gram280 box27686_2_gram281
private theorem box27686_2_gram279_checked : box27686_2_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram275_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram279_run box27686_2_gram279_left_eq box27686_2_gram279_right_eq box27686_2_gram280_checked box27686_2_gram281_checked

def box27686_2_gram275 : Tree 12 := .split 0 0x0 1 7 (-133219048460435) box27686_2_gram276 box27686_2_gram279
private theorem box27686_2_gram275_checked : box27686_2_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram274_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram275_run box27686_2_gram275_left_eq box27686_2_gram275_right_eq box27686_2_gram276_checked box27686_2_gram279_checked

private def box27686_2_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram274_right.bind (run row27686Orientation.signs 4 0x3210213097419173))).map Grid.toRows)
private def box27686_2_gram282_run0 : Option (Grid 12) := box27686_2_gram282_run0Rows.map Grid.ofRows
private theorem box27686_2_gram282_run0_eq : (box27686_2_gram274_right.bind (run row27686Orientation.signs 4 0x3210213097419173)) = box27686_2_gram282_run0 := by decide +kernel

private theorem box27686_2_gram282_run : box27686_2_gram274_right.bind (run row27686Orientation.signs 4 0x3210213097419173) = box27686_2_gram282_run0 :=
  box27686_2_gram282_run0_eq

private def box27686_2_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram282_run0 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram282_left : Option (Grid 12) := box27686_2_gram282_leftRows.map Grid.ofRows
private theorem box27686_2_gram282_left_eq : splitChild? row27686Orientation.signs box27686_2_gram282_run0 0 0 1 7 (-133219048460435) false = box27686_2_gram282_left := by decide +kernel

private def box27686_2_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram282_run0 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram282_right : Option (Grid 12) := box27686_2_gram282_rightRows.map Grid.ofRows
private theorem box27686_2_gram282_right_eq : splitChild? row27686Orientation.signs box27686_2_gram282_run0 0 0 1 7 (-133219048460435) true = box27686_2_gram282_right := by decide +kernel

private def box27686_2_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram282_left.bind (run row27686Orientation.signs 32 0x73a88793a32198709740213032108793a27390737032a271a32198709740213032108793a2739073a271a34187909870437097402130321021738073a471437132717031))).map Grid.toRows)
private def box27686_2_gram283_run0 : Option (Grid 12) := box27686_2_gram283_run0Rows.map Grid.ofRows
private theorem box27686_2_gram283_run0_eq : (box27686_2_gram282_left.bind (run row27686Orientation.signs 32 0x73a88793a32198709740213032108793a27390737032a271a32198709740213032108793a2739073a271a34187909870437097402130321021738073a471437132717031)) = box27686_2_gram283_run0 := by decide +kernel

private def box27686_2_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram283_run0.bind (run row27686Orientation.signs 2 0x73a88793))).map Grid.toRows)
private def box27686_2_gram283_run32 : Option (Grid 12) := box27686_2_gram283_run32Rows.map Grid.ofRows
private theorem box27686_2_gram283_run32_eq : (box27686_2_gram283_run0.bind (run row27686Orientation.signs 2 0x73a88793)) = box27686_2_gram283_run32 := by decide +kernel

private theorem box27686_2_gram283_run : box27686_2_gram282_left.bind (run row27686Orientation.signs 34 0x73a88793a32198709740213032108793a27390737032a271a32198709740213032108793a2739073a271a34187909870437097402130321021738073a471437132717031) = box27686_2_gram283_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x73a88793a32198709740213032108793a27390737032a271a32198709740213032108793a2739073a271a34187909870437097402130321021738073a471437132717031 box27686_2_gram283_run0_eq (box27686_2_gram283_run32_eq)

def box27686_2_gram283 : Tree 12 := .close 34 0x73a88793a32198709740213032108793a27390737032a271a32198709740213032108793a2739073a271a34187909870437097402130321021738073a471437132717031
private theorem box27686_2_gram283_checked : box27686_2_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram282_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram283_run (by decide +kernel)

private def box27686_2_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram282_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031))).map Grid.toRows)
private def box27686_2_gram284_run0 : Option (Grid 12) := box27686_2_gram284_run0Rows.map Grid.ofRows
private theorem box27686_2_gram284_run0_eq : (box27686_2_gram282_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031)) = box27686_2_gram284_run0 := by decide +kernel

private theorem box27686_2_gram284_run : box27686_2_gram282_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031) = box27686_2_gram284_run0 :=
  box27686_2_gram284_run0_eq

private def box27686_2_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram284_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram284_left : Option (Grid 12) := box27686_2_gram284_leftRows.map Grid.ofRows
private theorem box27686_2_gram284_left_eq : splitChild? row27686Orientation.signs box27686_2_gram284_run0 0 0 1 10 (85803722768117) false = box27686_2_gram284_left := by decide +kernel

private def box27686_2_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram284_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram284_right : Option (Grid 12) := box27686_2_gram284_rightRows.map Grid.ofRows
private theorem box27686_2_gram284_right_eq : splitChild? row27686Orientation.signs box27686_2_gram284_run0 0 0 1 10 (85803722768117) true = box27686_2_gram284_right := by decide +kernel

private def box27686_2_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram284_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_2_gram285_run0 : Option (Grid 12) := box27686_2_gram285_run0Rows.map Grid.ofRows
private theorem box27686_2_gram285_run0_eq : (box27686_2_gram284_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_2_gram285_run0 := by decide +kernel

private theorem box27686_2_gram285_run : box27686_2_gram284_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_2_gram285_run0 :=
  box27686_2_gram285_run0_eq

def box27686_2_gram285 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_2_gram285_checked : box27686_2_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram284_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram285_run (by decide +kernel)

private def box27686_2_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram284_right.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a940a983a0738073987187a3a051a3415073a471))).map Grid.toRows)
private def box27686_2_gram286_run0 : Option (Grid 12) := box27686_2_gram286_run0Rows.map Grid.ofRows
private theorem box27686_2_gram286_run0_eq : (box27686_2_gram284_right.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a940a983a0738073987187a3a051a3415073a471)) = box27686_2_gram286_run0 := by decide +kernel

private theorem box27686_2_gram286_run : box27686_2_gram284_right.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a940a983a0738073987187a3a051a3415073a471) = box27686_2_gram286_run0 :=
  box27686_2_gram286_run0_eq

def box27686_2_gram286 : Tree 12 := .close 14 0xa983a34198a0a490a940a983a0738073987187a3a051a3415073a471
private theorem box27686_2_gram286_checked : box27686_2_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram284_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram286_run (by decide +kernel)

def box27686_2_gram284 : Tree 12 := .split 8 0x9740403143714351547175a1a4717031 1 10 (85803722768117) box27686_2_gram285 box27686_2_gram286
private theorem box27686_2_gram284_checked : box27686_2_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram282_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram284_run box27686_2_gram284_left_eq box27686_2_gram284_right_eq box27686_2_gram285_checked box27686_2_gram286_checked

def box27686_2_gram282 : Tree 12 := .split 4 0x3210213097419173 1 7 (-133219048460435) box27686_2_gram283 box27686_2_gram284
private theorem box27686_2_gram282_checked : box27686_2_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram274_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram282_run box27686_2_gram282_left_eq box27686_2_gram282_right_eq box27686_2_gram283_checked box27686_2_gram284_checked

def box27686_2_gram274 : Tree 12 := .split 2 0xa941a471 3 7 (34518578818362) box27686_2_gram275 box27686_2_gram282
private theorem box27686_2_gram274_checked : box27686_2_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram254_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram274_run box27686_2_gram274_left_eq box27686_2_gram274_right_eq box27686_2_gram275_checked box27686_2_gram282_checked

def box27686_2_gram254 : Tree 12 := .split 0 0x0 1 10 (62096059921958) box27686_2_gram255 box27686_2_gram274
private theorem box27686_2_gram254_checked : box27686_2_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram252_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram254_run box27686_2_gram254_left_eq box27686_2_gram254_right_eq box27686_2_gram255_checked box27686_2_gram274_checked

def box27686_2_gram252 : Tree 12 := .split 0 0x0 1 7 (-156926711306594) box27686_2_gram253 box27686_2_gram254
private theorem box27686_2_gram252_checked : box27686_2_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram251_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram252_run box27686_2_gram252_left_eq box27686_2_gram252_right_eq box27686_2_gram253_checked box27686_2_gram254_checked

private def box27686_2_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram251_right.bind (run row27686Orientation.signs 25 0x2130321082738073713270328731923170317321213032107132213032109173213032102130321092308230213032719731))).map Grid.toRows)
private def box27686_2_gram287_run0 : Option (Grid 12) := box27686_2_gram287_run0Rows.map Grid.ofRows
private theorem box27686_2_gram287_run0_eq : (box27686_2_gram251_right.bind (run row27686Orientation.signs 25 0x2130321082738073713270328731923170317321213032107132213032109173213032102130321092308230213032719731)) = box27686_2_gram287_run0 := by decide +kernel

private theorem box27686_2_gram287_run : box27686_2_gram251_right.bind (run row27686Orientation.signs 25 0x2130321082738073713270328731923170317321213032107132213032109173213032102130321092308230213032719731) = box27686_2_gram287_run0 :=
  box27686_2_gram287_run0_eq

private def box27686_2_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram287_run0 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram287_left : Option (Grid 12) := box27686_2_gram287_leftRows.map Grid.ofRows
private theorem box27686_2_gram287_left_eq : splitChild? row27686Orientation.signs box27686_2_gram287_run0 0 0 1 10 (62096059921958) false = box27686_2_gram287_left := by decide +kernel

private def box27686_2_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram287_run0 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram287_right : Option (Grid 12) := box27686_2_gram287_rightRows.map Grid.ofRows
private theorem box27686_2_gram287_right_eq : splitChild? row27686Orientation.signs box27686_2_gram287_run0 0 0 1 10 (62096059921958) true = box27686_2_gram287_right := by decide +kernel

private def box27686_2_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram287_left.bind (run row27686Orientation.signs 13 0x80a7a083a073807387a2a37282a1a28182a7a28782a1a281a251))).map Grid.toRows)
private def box27686_2_gram288_run0 : Option (Grid 12) := box27686_2_gram288_run0Rows.map Grid.ofRows
private theorem box27686_2_gram288_run0_eq : (box27686_2_gram287_left.bind (run row27686Orientation.signs 13 0x80a7a083a073807387a2a37282a1a28182a7a28782a1a281a251)) = box27686_2_gram288_run0 := by decide +kernel

private theorem box27686_2_gram288_run : box27686_2_gram287_left.bind (run row27686Orientation.signs 13 0x80a7a083a073807387a2a37282a1a28182a7a28782a1a281a251) = box27686_2_gram288_run0 :=
  box27686_2_gram288_run0_eq

def box27686_2_gram288 : Tree 12 := .close 13 0x80a7a083a073807387a2a37282a1a28182a7a28782a1a281a251
private theorem box27686_2_gram288_checked : box27686_2_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram287_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram288_run (by decide +kernel)

private def box27686_2_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram287_right.bind (run row27686Orientation.signs 8 0xa2714351a27354a1a381a47143719830))).map Grid.toRows)
private def box27686_2_gram289_run0 : Option (Grid 12) := box27686_2_gram289_run0Rows.map Grid.ofRows
private theorem box27686_2_gram289_run0_eq : (box27686_2_gram287_right.bind (run row27686Orientation.signs 8 0xa2714351a27354a1a381a47143719830)) = box27686_2_gram289_run0 := by decide +kernel

private theorem box27686_2_gram289_run : box27686_2_gram287_right.bind (run row27686Orientation.signs 8 0xa2714351a27354a1a381a47143719830) = box27686_2_gram289_run0 :=
  box27686_2_gram289_run0_eq

private def box27686_2_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram289_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram289_left : Option (Grid 12) := box27686_2_gram289_leftRows.map Grid.ofRows
private theorem box27686_2_gram289_left_eq : splitChild? row27686Orientation.signs box27686_2_gram289_run0 0 0 1 10 (85803722768117) false = box27686_2_gram289_left := by decide +kernel

private def box27686_2_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram289_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram289_right : Option (Grid 12) := box27686_2_gram289_rightRows.map Grid.ofRows
private theorem box27686_2_gram289_right_eq : splitChild? row27686Orientation.signs box27686_2_gram289_run0 0 0 1 10 (85803722768117) true = box27686_2_gram289_right := by decide +kernel

private def box27686_2_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram289_left.bind (run row27686Orientation.signs 22 0x81748493847287a198218721983282a142a1a281a273827387a3a341a321a2734351a341a32154a1a281a471))).map Grid.toRows)
private def box27686_2_gram290_run0 : Option (Grid 12) := box27686_2_gram290_run0Rows.map Grid.ofRows
private theorem box27686_2_gram290_run0_eq : (box27686_2_gram289_left.bind (run row27686Orientation.signs 22 0x81748493847287a198218721983282a142a1a281a273827387a3a341a321a2734351a341a32154a1a281a471)) = box27686_2_gram290_run0 := by decide +kernel

private theorem box27686_2_gram290_run : box27686_2_gram289_left.bind (run row27686Orientation.signs 22 0x81748493847287a198218721983282a142a1a281a273827387a3a341a321a2734351a341a32154a1a281a471) = box27686_2_gram290_run0 :=
  box27686_2_gram290_run0_eq

def box27686_2_gram290 : Tree 12 := .close 22 0x81748493847287a198218721983282a142a1a281a273827387a3a341a321a2734351a341a32154a1a281a471
private theorem box27686_2_gram290_checked : box27686_2_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram289_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram290_run (by decide +kernel)

private def box27686_2_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram289_right.bind (run row27686Orientation.signs 32 0x809490848493807384a198a087a084a0a4909870974084a787a3a983a0738073a3414031a32187a0a490a983a273a0734351a051a341a321a273507375a154a1a471a941a341a321))).map Grid.toRows)
private def box27686_2_gram291_run0 : Option (Grid 12) := box27686_2_gram291_run0Rows.map Grid.ofRows
private theorem box27686_2_gram291_run0_eq : (box27686_2_gram289_right.bind (run row27686Orientation.signs 32 0x809490848493807384a198a087a084a0a4909870974084a787a3a983a0738073a3414031a32187a0a490a983a273a0734351a051a341a321a273507375a154a1a471a941a341a321)) = box27686_2_gram291_run0 := by decide +kernel

private def box27686_2_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram291_run0.bind (run row27686Orientation.signs 4 0x8094908484938073))).map Grid.toRows)
private def box27686_2_gram291_run32 : Option (Grid 12) := box27686_2_gram291_run32Rows.map Grid.ofRows
private theorem box27686_2_gram291_run32_eq : (box27686_2_gram291_run0.bind (run row27686Orientation.signs 4 0x8094908484938073)) = box27686_2_gram291_run32 := by decide +kernel

private theorem box27686_2_gram291_run : box27686_2_gram289_right.bind (run row27686Orientation.signs 36 0x809490848493807384a198a087a084a0a4909870974084a787a3a983a0738073a3414031a32187a0a490a983a273a0734351a051a341a321a273507375a154a1a471a941a341a321) = box27686_2_gram291_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x809490848493807384a198a087a084a0a4909870974084a787a3a983a0738073a3414031a32187a0a490a983a273a0734351a051a341a321a273507375a154a1a471a941a341a321 box27686_2_gram291_run0_eq (box27686_2_gram291_run32_eq)

def box27686_2_gram291 : Tree 12 := .close 36 0x809490848493807384a198a087a084a0a4909870974084a787a3a983a0738073a3414031a32187a0a490a983a273a0734351a051a341a321a273507375a154a1a471a941a341a321
private theorem box27686_2_gram291_checked : box27686_2_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram289_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram291_run (by decide +kernel)

def box27686_2_gram289 : Tree 12 := .split 8 0xa2714351a27354a1a381a47143719830 1 10 (85803722768117) box27686_2_gram290 box27686_2_gram291
private theorem box27686_2_gram289_checked : box27686_2_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram287_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram289_run box27686_2_gram289_left_eq box27686_2_gram289_right_eq box27686_2_gram290_checked box27686_2_gram291_checked

def box27686_2_gram287 : Tree 12 := .split 25 0x2130321082738073713270328731923170317321213032107132213032109173213032102130321092308230213032719731 1 10 (62096059921958) box27686_2_gram288 box27686_2_gram289
private theorem box27686_2_gram287_checked : box27686_2_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram251_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram287_run box27686_2_gram287_left_eq box27686_2_gram287_right_eq box27686_2_gram288_checked box27686_2_gram289_checked

def box27686_2_gram251 : Tree 12 := .split 0 0x0 3 7 (58779072844155) box27686_2_gram252 box27686_2_gram287
theorem box27686_2_gram251_checked : box27686_2_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram250_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram251_run box27686_2_gram251_left_eq box27686_2_gram251_right_eq box27686_2_gram252_checked box27686_2_gram287_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
