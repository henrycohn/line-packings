module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram241_run : box27686_0_gram240_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram240_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram240_left

private def box27686_0_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram240_left 0 0 3 7 (58091849134409) false).map Grid.toRows)
private def box27686_0_gram241_left : Option (Grid 12) := box27686_0_gram241_leftRows.map Grid.ofRows
private theorem box27686_0_gram241_left_eq : splitChild? row27686Orientation.signs box27686_0_gram240_left 0 0 3 7 (58091849134409) false = box27686_0_gram241_left := by decide +kernel

private def box27686_0_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram240_left 0 0 3 7 (58091849134409) true).map Grid.toRows)
private def box27686_0_gram241_right : Option (Grid 12) := box27686_0_gram241_rightRows.map Grid.ofRows
private theorem box27686_0_gram241_right_eq : splitChild? row27686Orientation.signs box27686_0_gram240_left 0 0 3 7 (58091849134409) true = box27686_0_gram241_right := by decide +kernel

private theorem box27686_0_gram242_run : box27686_0_gram241_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram241_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram241_left

private def box27686_0_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram241_left 0 0 1 7 (-156381920337463) false).map Grid.toRows)
private def box27686_0_gram242_left : Option (Grid 12) := box27686_0_gram242_leftRows.map Grid.ofRows
private theorem box27686_0_gram242_left_eq : splitChild? row27686Orientation.signs box27686_0_gram241_left 0 0 1 7 (-156381920337463) false = box27686_0_gram242_left := by decide +kernel

private def box27686_0_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram241_left 0 0 1 7 (-156381920337463) true).map Grid.toRows)
private def box27686_0_gram242_right : Option (Grid 12) := box27686_0_gram242_rightRows.map Grid.ofRows
private theorem box27686_0_gram242_right_eq : splitChild? row27686Orientation.signs box27686_0_gram241_left 0 0 1 7 (-156381920337463) true = box27686_0_gram242_right := by decide +kernel

private def box27686_0_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram242_left.bind (run row27686Orientation.signs 21 0x73a88793a372a27198217321713021303210917492739173732197402130321021738271327170319230))).map Grid.toRows)
private def box27686_0_gram243_run0 : Option (Grid 12) := box27686_0_gram243_run0Rows.map Grid.ofRows
private theorem box27686_0_gram243_run0_eq : (box27686_0_gram242_left.bind (run row27686Orientation.signs 21 0x73a88793a372a27198217321713021303210917492739173732197402130321021738271327170319230)) = box27686_0_gram243_run0 := by decide +kernel

private theorem box27686_0_gram243_run : box27686_0_gram242_left.bind (run row27686Orientation.signs 21 0x73a88793a372a27198217321713021303210917492739173732197402130321021738271327170319230) = box27686_0_gram243_run0 :=
  box27686_0_gram243_run0_eq

def box27686_0_gram243 : Tree 12 := .close 21 0x73a88793a372a27198217321713021303210917492739173732197402130321021738271327170319230
private theorem box27686_0_gram243_checked : box27686_0_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram242_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram243_run (by decide +kernel)

private theorem box27686_0_gram244_run : box27686_0_gram242_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram242_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram242_right

private def box27686_0_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram242_right 0 0 1 10 (61200558828427) false).map Grid.toRows)
private def box27686_0_gram244_left : Option (Grid 12) := box27686_0_gram244_leftRows.map Grid.ofRows
private theorem box27686_0_gram244_left_eq : splitChild? row27686Orientation.signs box27686_0_gram242_right 0 0 1 10 (61200558828427) false = box27686_0_gram244_left := by decide +kernel

private def box27686_0_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram242_right 0 0 1 10 (61200558828427) true).map Grid.toRows)
private def box27686_0_gram244_right : Option (Grid 12) := box27686_0_gram244_rightRows.map Grid.ofRows
private theorem box27686_0_gram244_right_eq : splitChild? row27686Orientation.signs box27686_0_gram242_right 0 0 1 10 (61200558828427) true = box27686_0_gram244_right := by decide +kernel

private theorem box27686_0_gram245_run : box27686_0_gram244_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram244_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram244_left

private def box27686_0_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram244_left 0 0 3 7 (33778390474814) false).map Grid.toRows)
private def box27686_0_gram245_left : Option (Grid 12) := box27686_0_gram245_leftRows.map Grid.ofRows
private theorem box27686_0_gram245_left_eq : splitChild? row27686Orientation.signs box27686_0_gram244_left 0 0 3 7 (33778390474814) false = box27686_0_gram245_left := by decide +kernel

private def box27686_0_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram244_left 0 0 3 7 (33778390474814) true).map Grid.toRows)
private def box27686_0_gram245_right : Option (Grid 12) := box27686_0_gram245_rightRows.map Grid.ofRows
private theorem box27686_0_gram245_right_eq : splitChild? row27686Orientation.signs box27686_0_gram244_left 0 0 3 7 (33778390474814) true = box27686_0_gram245_right := by decide +kernel

private def box27686_0_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram245_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_0_gram246_run0 : Option (Grid 12) := box27686_0_gram246_run0Rows.map Grid.ofRows
private theorem box27686_0_gram246_run0_eq : (box27686_0_gram245_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_0_gram246_run0 := by decide +kernel

private theorem box27686_0_gram246_run : box27686_0_gram245_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_0_gram246_run0 :=
  box27686_0_gram246_run0_eq

private def box27686_0_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram246_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram246_left : Option (Grid 12) := box27686_0_gram246_leftRows.map Grid.ofRows
private theorem box27686_0_gram246_left_eq : splitChild? row27686Orientation.signs box27686_0_gram246_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram246_left := by decide +kernel

private def box27686_0_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram246_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram246_right : Option (Grid 12) := box27686_0_gram246_rightRows.map Grid.ofRows
private theorem box27686_0_gram246_right_eq : splitChild? row27686Orientation.signs box27686_0_gram246_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram246_right := by decide +kernel

private def box27686_0_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram246_left.bind (run row27686Orientation.signs 8 0x90739740849343714370a47154717031))).map Grid.toRows)
private def box27686_0_gram247_run0 : Option (Grid 12) := box27686_0_gram247_run0Rows.map Grid.ofRows
private theorem box27686_0_gram247_run0_eq : (box27686_0_gram246_left.bind (run row27686Orientation.signs 8 0x90739740849343714370a47154717031)) = box27686_0_gram247_run0 := by decide +kernel

private theorem box27686_0_gram247_run : box27686_0_gram246_left.bind (run row27686Orientation.signs 8 0x90739740849343714370a47154717031) = box27686_0_gram247_run0 :=
  box27686_0_gram247_run0_eq

private def box27686_0_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram247_run0 0 0 1 10 (37405218451168) false).map Grid.toRows)
private def box27686_0_gram247_left : Option (Grid 12) := box27686_0_gram247_leftRows.map Grid.ofRows
private theorem box27686_0_gram247_left_eq : splitChild? row27686Orientation.signs box27686_0_gram247_run0 0 0 1 10 (37405218451168) false = box27686_0_gram247_left := by decide +kernel

private def box27686_0_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram247_run0 0 0 1 10 (37405218451168) true).map Grid.toRows)
private def box27686_0_gram247_right : Option (Grid 12) := box27686_0_gram247_rightRows.map Grid.ofRows
private theorem box27686_0_gram247_right_eq : splitChild? row27686Orientation.signs box27686_0_gram247_run0 0 0 1 10 (37405218451168) true = box27686_0_gram247_right := by decide +kernel

private def box27686_0_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram247_left.bind (run row27686Orientation.signs 9 0x87a187418730809484a184a585a154a1a471))).map Grid.toRows)
private def box27686_0_gram248_run0 : Option (Grid 12) := box27686_0_gram248_run0Rows.map Grid.ofRows
private theorem box27686_0_gram248_run0_eq : (box27686_0_gram247_left.bind (run row27686Orientation.signs 9 0x87a187418730809484a184a585a154a1a471)) = box27686_0_gram248_run0 := by decide +kernel

private theorem box27686_0_gram248_run : box27686_0_gram247_left.bind (run row27686Orientation.signs 9 0x87a187418730809484a184a585a154a1a471) = box27686_0_gram248_run0 :=
  box27686_0_gram248_run0_eq

def box27686_0_gram248 : Tree 12 := .close 9 0x87a187418730809484a184a585a154a1a471
private theorem box27686_0_gram248_checked : box27686_0_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram247_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram248_run (by decide +kernel)

private def box27686_0_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram247_right.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_0_gram249_run0 : Option (Grid 12) := box27686_0_gram249_run0Rows.map Grid.ofRows
private theorem box27686_0_gram249_run0_eq : (box27686_0_gram247_right.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_0_gram249_run0 := by decide +kernel

private theorem box27686_0_gram249_run : box27686_0_gram247_right.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_0_gram249_run0 :=
  box27686_0_gram249_run0_eq

def box27686_0_gram249 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_0_gram249_checked : box27686_0_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram247_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram249_run (by decide +kernel)

def box27686_0_gram247 : Tree 12 := .split 8 0x90739740849343714370a47154717031 1 10 (37405218451168) box27686_0_gram248 box27686_0_gram249
private theorem box27686_0_gram247_checked : box27686_0_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram246_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram247_run box27686_0_gram247_left_eq box27686_0_gram247_right_eq box27686_0_gram248_checked box27686_0_gram249_checked

private def box27686_0_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram246_right.bind (run row27686Orientation.signs 5 0x91739740547197417031))).map Grid.toRows)
private def box27686_0_gram250_run0 : Option (Grid 12) := box27686_0_gram250_run0Rows.map Grid.ofRows
private theorem box27686_0_gram250_run0_eq : (box27686_0_gram246_right.bind (run row27686Orientation.signs 5 0x91739740547197417031)) = box27686_0_gram250_run0 := by decide +kernel

private theorem box27686_0_gram250_run : box27686_0_gram246_right.bind (run row27686Orientation.signs 5 0x91739740547197417031) = box27686_0_gram250_run0 :=
  box27686_0_gram250_run0_eq

private def box27686_0_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram250_run0 0 0 1 10 (37405218451168) false).map Grid.toRows)
private def box27686_0_gram250_left : Option (Grid 12) := box27686_0_gram250_leftRows.map Grid.ofRows
private theorem box27686_0_gram250_left_eq : splitChild? row27686Orientation.signs box27686_0_gram250_run0 0 0 1 10 (37405218451168) false = box27686_0_gram250_left := by decide +kernel

private def box27686_0_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram250_run0 0 0 1 10 (37405218451168) true).map Grid.toRows)
private def box27686_0_gram250_right : Option (Grid 12) := box27686_0_gram250_rightRows.map Grid.ofRows
private theorem box27686_0_gram250_right_eq : splitChild? row27686Orientation.signs box27686_0_gram250_run0 0 0 1 10 (37405218451168) true = box27686_0_gram250_right := by decide +kernel

private def box27686_0_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram250_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471))).map Grid.toRows)
private def box27686_0_gram251_run0 : Option (Grid 12) := box27686_0_gram251_run0Rows.map Grid.ofRows
private theorem box27686_0_gram251_run0_eq : (box27686_0_gram250_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471)) = box27686_0_gram251_run0 := by decide +kernel

private theorem box27686_0_gram251_run : box27686_0_gram250_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471) = box27686_0_gram251_run0 :=
  box27686_0_gram251_run0_eq

def box27686_0_gram251 : Tree 12 := .close 9 0x987387a19871874184a184a585a154a1a471
private theorem box27686_0_gram251_checked : box27686_0_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram250_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram251_run (by decide +kernel)

private def box27686_0_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram250_right.bind (run row27686Orientation.signs 9 0x987387a1987187a3a3414371435154a1a471))).map Grid.toRows)
private def box27686_0_gram252_run0 : Option (Grid 12) := box27686_0_gram252_run0Rows.map Grid.ofRows
private theorem box27686_0_gram252_run0_eq : (box27686_0_gram250_right.bind (run row27686Orientation.signs 9 0x987387a1987187a3a3414371435154a1a471)) = box27686_0_gram252_run0 := by decide +kernel

private theorem box27686_0_gram252_run : box27686_0_gram250_right.bind (run row27686Orientation.signs 9 0x987387a1987187a3a3414371435154a1a471) = box27686_0_gram252_run0 :=
  box27686_0_gram252_run0_eq

def box27686_0_gram252 : Tree 12 := .close 9 0x987387a1987187a3a3414371435154a1a471
private theorem box27686_0_gram252_checked : box27686_0_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram250_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram252_run (by decide +kernel)

def box27686_0_gram250 : Tree 12 := .split 5 0x91739740547197417031 1 10 (37405218451168) box27686_0_gram251 box27686_0_gram252
private theorem box27686_0_gram250_checked : box27686_0_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram246_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram250_run box27686_0_gram250_left_eq box27686_0_gram250_right_eq box27686_0_gram251_checked box27686_0_gram252_checked

def box27686_0_gram246 : Tree 12 := .split 1 0x9173 1 7 (-132586579960204) box27686_0_gram247 box27686_0_gram250
private theorem box27686_0_gram246_checked : box27686_0_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram245_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram246_run box27686_0_gram246_left_eq box27686_0_gram246_right_eq box27686_0_gram247_checked box27686_0_gram250_checked

private def box27686_0_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram245_right.bind (run row27686Orientation.signs 2 0x97419173))).map Grid.toRows)
private def box27686_0_gram253_run0 : Option (Grid 12) := box27686_0_gram253_run0Rows.map Grid.ofRows
private theorem box27686_0_gram253_run0_eq : (box27686_0_gram245_right.bind (run row27686Orientation.signs 2 0x97419173)) = box27686_0_gram253_run0 := by decide +kernel

private theorem box27686_0_gram253_run : box27686_0_gram245_right.bind (run row27686Orientation.signs 2 0x97419173) = box27686_0_gram253_run0 :=
  box27686_0_gram253_run0_eq

private def box27686_0_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram253_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram253_left : Option (Grid 12) := box27686_0_gram253_leftRows.map Grid.ofRows
private theorem box27686_0_gram253_left_eq : splitChild? row27686Orientation.signs box27686_0_gram253_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram253_left := by decide +kernel

private def box27686_0_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram253_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram253_right : Option (Grid 12) := box27686_0_gram253_rightRows.map Grid.ofRows
private theorem box27686_0_gram253_right_eq : splitChild? row27686Orientation.signs box27686_0_gram253_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram253_right := by decide +kernel

private def box27686_0_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram253_left.bind (run row27686Orientation.signs 10 0x73a88793a34187909870437097408073a4717031))).map Grid.toRows)
private def box27686_0_gram254_run0 : Option (Grid 12) := box27686_0_gram254_run0Rows.map Grid.ofRows
private theorem box27686_0_gram254_run0_eq : (box27686_0_gram253_left.bind (run row27686Orientation.signs 10 0x73a88793a34187909870437097408073a4717031)) = box27686_0_gram254_run0 := by decide +kernel

private theorem box27686_0_gram254_run : box27686_0_gram253_left.bind (run row27686Orientation.signs 10 0x73a88793a34187909870437097408073a4717031) = box27686_0_gram254_run0 :=
  box27686_0_gram254_run0_eq

def box27686_0_gram254 : Tree 12 := .close 10 0x73a88793a34187909870437097408073a4717031
private theorem box27686_0_gram254_checked : box27686_0_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram253_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram254_run (by decide +kernel)

private def box27686_0_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram253_right.bind (run row27686Orientation.signs 3 0x974054717031))).map Grid.toRows)
private def box27686_0_gram255_run0 : Option (Grid 12) := box27686_0_gram255_run0Rows.map Grid.ofRows
private theorem box27686_0_gram255_run0_eq : (box27686_0_gram253_right.bind (run row27686Orientation.signs 3 0x974054717031)) = box27686_0_gram255_run0 := by decide +kernel

private theorem box27686_0_gram255_run : box27686_0_gram253_right.bind (run row27686Orientation.signs 3 0x974054717031) = box27686_0_gram255_run0 :=
  box27686_0_gram255_run0_eq

private def box27686_0_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram255_run0 0 0 1 10 (37405218451168) false).map Grid.toRows)
private def box27686_0_gram255_left : Option (Grid 12) := box27686_0_gram255_leftRows.map Grid.ofRows
private theorem box27686_0_gram255_left_eq : splitChild? row27686Orientation.signs box27686_0_gram255_run0 0 0 1 10 (37405218451168) false = box27686_0_gram255_left := by decide +kernel

private def box27686_0_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram255_run0 0 0 1 10 (37405218451168) true).map Grid.toRows)
private def box27686_0_gram255_right : Option (Grid 12) := box27686_0_gram255_rightRows.map Grid.ofRows
private theorem box27686_0_gram255_right_eq : splitChild? row27686Orientation.signs box27686_0_gram255_run0 0 0 1 10 (37405218451168) true = box27686_0_gram255_right := by decide +kernel

private def box27686_0_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram255_left.bind (run row27686Orientation.signs 10 0x90839873807387a187a484a184a585a154a1a471))).map Grid.toRows)
private def box27686_0_gram256_run0 : Option (Grid 12) := box27686_0_gram256_run0Rows.map Grid.ofRows
private theorem box27686_0_gram256_run0_eq : (box27686_0_gram255_left.bind (run row27686Orientation.signs 10 0x90839873807387a187a484a184a585a154a1a471)) = box27686_0_gram256_run0 := by decide +kernel

private theorem box27686_0_gram256_run : box27686_0_gram255_left.bind (run row27686Orientation.signs 10 0x90839873807387a187a484a184a585a154a1a471) = box27686_0_gram256_run0 :=
  box27686_0_gram256_run0_eq

def box27686_0_gram256 : Tree 12 := .close 10 0x90839873807387a187a484a184a585a154a1a471
private theorem box27686_0_gram256_checked : box27686_0_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram255_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram256_run (by decide +kernel)

private def box27686_0_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram255_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_0_gram257_run0 : Option (Grid 12) := box27686_0_gram257_run0Rows.map Grid.ofRows
private theorem box27686_0_gram257_run0_eq : (box27686_0_gram255_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_0_gram257_run0 := by decide +kernel

private theorem box27686_0_gram257_run : box27686_0_gram255_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_0_gram257_run0 :=
  box27686_0_gram257_run0_eq

private def box27686_0_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram257_run0 0 0 3 7 (45935119804611) false).map Grid.toRows)
private def box27686_0_gram257_left : Option (Grid 12) := box27686_0_gram257_leftRows.map Grid.ofRows
private theorem box27686_0_gram257_left_eq : splitChild? row27686Orientation.signs box27686_0_gram257_run0 0 0 3 7 (45935119804611) false = box27686_0_gram257_left := by decide +kernel

private def box27686_0_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram257_run0 0 0 3 7 (45935119804611) true).map Grid.toRows)
private def box27686_0_gram257_right : Option (Grid 12) := box27686_0_gram257_rightRows.map Grid.ofRows
private theorem box27686_0_gram257_right_eq : splitChild? row27686Orientation.signs box27686_0_gram257_run0 0 0 3 7 (45935119804611) true = box27686_0_gram257_right := by decide +kernel

private def box27686_0_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram257_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371))).map Grid.toRows)
private def box27686_0_gram258_run0 : Option (Grid 12) := box27686_0_gram258_run0Rows.map Grid.ofRows
private theorem box27686_0_gram258_run0_eq : (box27686_0_gram257_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371)) = box27686_0_gram258_run0 := by decide +kernel

private theorem box27686_0_gram258_run : box27686_0_gram257_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371) = box27686_0_gram258_run0 :=
  box27686_0_gram258_run0_eq

def box27686_0_gram258 : Tree 12 := .close 6 0x90839873807387a187a3a371
private theorem box27686_0_gram258_checked : box27686_0_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram257_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram258_run (by decide +kernel)

private def box27686_0_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram257_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371))).map Grid.toRows)
private def box27686_0_gram259_run0 : Option (Grid 12) := box27686_0_gram259_run0Rows.map Grid.ofRows
private theorem box27686_0_gram259_run0_eq : (box27686_0_gram257_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371)) = box27686_0_gram259_run0 := by decide +kernel

private theorem box27686_0_gram259_run : box27686_0_gram257_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371) = box27686_0_gram259_run0 :=
  box27686_0_gram259_run0_eq

def box27686_0_gram259 : Tree 12 := .close 6 0x90839873807387a187a3a371
private theorem box27686_0_gram259_checked : box27686_0_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram257_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram259_run (by decide +kernel)

def box27686_0_gram257 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (45935119804611) box27686_0_gram258 box27686_0_gram259
private theorem box27686_0_gram257_checked : box27686_0_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram255_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram257_run box27686_0_gram257_left_eq box27686_0_gram257_right_eq box27686_0_gram258_checked box27686_0_gram259_checked

def box27686_0_gram255 : Tree 12 := .split 3 0x974054717031 1 10 (37405218451168) box27686_0_gram256 box27686_0_gram257
private theorem box27686_0_gram255_checked : box27686_0_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram253_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram255_run box27686_0_gram255_left_eq box27686_0_gram255_right_eq box27686_0_gram256_checked box27686_0_gram257_checked

def box27686_0_gram253 : Tree 12 := .split 2 0x97419173 1 7 (-132586579960204) box27686_0_gram254 box27686_0_gram255
private theorem box27686_0_gram253_checked : box27686_0_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram245_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram253_run box27686_0_gram253_left_eq box27686_0_gram253_right_eq box27686_0_gram254_checked box27686_0_gram255_checked

def box27686_0_gram245 : Tree 12 := .split 0 0x0 3 7 (33778390474814) box27686_0_gram246 box27686_0_gram253
private theorem box27686_0_gram245_checked : box27686_0_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram244_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram245_run box27686_0_gram245_left_eq box27686_0_gram245_right_eq box27686_0_gram246_checked box27686_0_gram253_checked

private def box27686_0_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram244_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_0_gram260_run0 : Option (Grid 12) := box27686_0_gram260_run0Rows.map Grid.ofRows
private theorem box27686_0_gram260_run0_eq : (box27686_0_gram244_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_0_gram260_run0 := by decide +kernel

private theorem box27686_0_gram260_run : box27686_0_gram244_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_0_gram260_run0 :=
  box27686_0_gram260_run0_eq

private def box27686_0_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram260_run0 0 0 3 7 (33778390474814) false).map Grid.toRows)
private def box27686_0_gram260_left : Option (Grid 12) := box27686_0_gram260_leftRows.map Grid.ofRows
private theorem box27686_0_gram260_left_eq : splitChild? row27686Orientation.signs box27686_0_gram260_run0 0 0 3 7 (33778390474814) false = box27686_0_gram260_left := by decide +kernel

private def box27686_0_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram260_run0 0 0 3 7 (33778390474814) true).map Grid.toRows)
private def box27686_0_gram260_right : Option (Grid 12) := box27686_0_gram260_rightRows.map Grid.ofRows
private theorem box27686_0_gram260_right_eq : splitChild? row27686Orientation.signs box27686_0_gram260_run0 0 0 3 7 (33778390474814) true = box27686_0_gram260_right := by decide +kernel

private def box27686_0_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram260_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_0_gram261_run0 : Option (Grid 12) := box27686_0_gram261_run0Rows.map Grid.ofRows
private theorem box27686_0_gram261_run0_eq : (box27686_0_gram260_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_0_gram261_run0 := by decide +kernel

private theorem box27686_0_gram261_run : box27686_0_gram260_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_0_gram261_run0 :=
  box27686_0_gram261_run0_eq

private def box27686_0_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram261_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram261_left : Option (Grid 12) := box27686_0_gram261_leftRows.map Grid.ofRows
private theorem box27686_0_gram261_left_eq : splitChild? row27686Orientation.signs box27686_0_gram261_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram261_left := by decide +kernel

private def box27686_0_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram261_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram261_right : Option (Grid 12) := box27686_0_gram261_rightRows.map Grid.ofRows
private theorem box27686_0_gram261_right_eq : splitChild? row27686Orientation.signs box27686_0_gram261_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram261_right := by decide +kernel

private def box27686_0_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram261_left.bind (run row27686Orientation.signs 8 0x974090734031974043714370a4717031))).map Grid.toRows)
private def box27686_0_gram262_run0 : Option (Grid 12) := box27686_0_gram262_run0Rows.map Grid.ofRows
private theorem box27686_0_gram262_run0_eq : (box27686_0_gram261_left.bind (run row27686Orientation.signs 8 0x974090734031974043714370a4717031)) = box27686_0_gram262_run0 := by decide +kernel

private theorem box27686_0_gram262_run : box27686_0_gram261_left.bind (run row27686Orientation.signs 8 0x974090734031974043714370a4717031) = box27686_0_gram262_run0 :=
  box27686_0_gram262_run0_eq

private def box27686_0_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram262_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram262_left : Option (Grid 12) := box27686_0_gram262_leftRows.map Grid.ofRows
private theorem box27686_0_gram262_left_eq : splitChild? row27686Orientation.signs box27686_0_gram262_run0 0 0 1 10 (84995899205686) false = box27686_0_gram262_left := by decide +kernel

private def box27686_0_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram262_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram262_right : Option (Grid 12) := box27686_0_gram262_rightRows.map Grid.ofRows
private theorem box27686_0_gram262_right_eq : splitChild? row27686Orientation.signs box27686_0_gram262_run0 0 0 1 10 (84995899205686) true = box27686_0_gram262_right := by decide +kernel

private def box27686_0_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram262_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_0_gram263_run0 : Option (Grid 12) := box27686_0_gram263_run0Rows.map Grid.ofRows
private theorem box27686_0_gram263_run0_eq : (box27686_0_gram262_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_0_gram263_run0 := by decide +kernel

private theorem box27686_0_gram263_run : box27686_0_gram262_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_0_gram263_run0 :=
  box27686_0_gram263_run0_eq

def box27686_0_gram263 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_0_gram263_checked : box27686_0_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram262_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram263_run (by decide +kernel)

private def box27686_0_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram262_right.bind (run row27686Orientation.signs 14 0x90a790a4a094a9839870a9408073a05187a3a073507375a1a471a341))).map Grid.toRows)
private def box27686_0_gram264_run0 : Option (Grid 12) := box27686_0_gram264_run0Rows.map Grid.ofRows
private theorem box27686_0_gram264_run0_eq : (box27686_0_gram262_right.bind (run row27686Orientation.signs 14 0x90a790a4a094a9839870a9408073a05187a3a073507375a1a471a341)) = box27686_0_gram264_run0 := by decide +kernel

private theorem box27686_0_gram264_run : box27686_0_gram262_right.bind (run row27686Orientation.signs 14 0x90a790a4a094a9839870a9408073a05187a3a073507375a1a471a341) = box27686_0_gram264_run0 :=
  box27686_0_gram264_run0_eq

def box27686_0_gram264 : Tree 12 := .close 14 0x90a790a4a094a9839870a9408073a05187a3a073507375a1a471a341
private theorem box27686_0_gram264_checked : box27686_0_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram262_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram264_run (by decide +kernel)

def box27686_0_gram262 : Tree 12 := .split 8 0x974090734031974043714370a4717031 1 10 (84995899205686) box27686_0_gram263 box27686_0_gram264
private theorem box27686_0_gram262_checked : box27686_0_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram261_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram262_run box27686_0_gram262_left_eq box27686_0_gram262_right_eq box27686_0_gram263_checked box27686_0_gram264_checked

private def box27686_0_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram261_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031))).map Grid.toRows)
private def box27686_0_gram265_run0 : Option (Grid 12) := box27686_0_gram265_run0Rows.map Grid.ofRows
private theorem box27686_0_gram265_run0_eq : (box27686_0_gram261_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031)) = box27686_0_gram265_run0 := by decide +kernel

private theorem box27686_0_gram265_run : box27686_0_gram261_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031) = box27686_0_gram265_run0 :=
  box27686_0_gram265_run0_eq

private def box27686_0_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram265_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram265_left : Option (Grid 12) := box27686_0_gram265_leftRows.map Grid.ofRows
private theorem box27686_0_gram265_left_eq : splitChild? row27686Orientation.signs box27686_0_gram265_run0 0 0 1 10 (84995899205686) false = box27686_0_gram265_left := by decide +kernel

private def box27686_0_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram265_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram265_right : Option (Grid 12) := box27686_0_gram265_rightRows.map Grid.ofRows
private theorem box27686_0_gram265_right_eq : splitChild? row27686Orientation.signs box27686_0_gram265_run0 0 0 1 10 (84995899205686) true = box27686_0_gram265_right := by decide +kernel

private def box27686_0_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram265_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_0_gram266_run0 : Option (Grid 12) := box27686_0_gram266_run0Rows.map Grid.ofRows
private theorem box27686_0_gram266_run0_eq : (box27686_0_gram265_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_0_gram266_run0 := by decide +kernel

private theorem box27686_0_gram266_run : box27686_0_gram265_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_0_gram266_run0 :=
  box27686_0_gram266_run0_eq

def box27686_0_gram266 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_0_gram266_checked : box27686_0_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram265_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram266_run (by decide +kernel)

private def box27686_0_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram265_right.bind (run row27686Orientation.signs 15 0xa087a09470948793a9839783807387a1987187a3a051a341507375a1a471))).map Grid.toRows)
private def box27686_0_gram267_run0 : Option (Grid 12) := box27686_0_gram267_run0Rows.map Grid.ofRows
private theorem box27686_0_gram267_run0_eq : (box27686_0_gram265_right.bind (run row27686Orientation.signs 15 0xa087a09470948793a9839783807387a1987187a3a051a341507375a1a471)) = box27686_0_gram267_run0 := by decide +kernel

private theorem box27686_0_gram267_run : box27686_0_gram265_right.bind (run row27686Orientation.signs 15 0xa087a09470948793a9839783807387a1987187a3a051a341507375a1a471) = box27686_0_gram267_run0 :=
  box27686_0_gram267_run0_eq

def box27686_0_gram267 : Tree 12 := .close 15 0xa087a09470948793a9839783807387a1987187a3a051a341507375a1a471
private theorem box27686_0_gram267_checked : box27686_0_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram265_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram267_run (by decide +kernel)

def box27686_0_gram265 : Tree 12 := .split 9 0x9173974040314371435154a1a47197417031 1 10 (84995899205686) box27686_0_gram266 box27686_0_gram267
private theorem box27686_0_gram265_checked : box27686_0_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram265_run box27686_0_gram265_left_eq box27686_0_gram265_right_eq box27686_0_gram266_checked box27686_0_gram267_checked

def box27686_0_gram261 : Tree 12 := .split 1 0x9173 1 7 (-132586579960204) box27686_0_gram262 box27686_0_gram265
private theorem box27686_0_gram261_checked : box27686_0_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram260_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram261_run box27686_0_gram261_left_eq box27686_0_gram261_right_eq box27686_0_gram262_checked box27686_0_gram265_checked

private def box27686_0_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram260_right.bind (run row27686Orientation.signs 2 0x97419173))).map Grid.toRows)
private def box27686_0_gram268_run0 : Option (Grid 12) := box27686_0_gram268_run0Rows.map Grid.ofRows
private theorem box27686_0_gram268_run0_eq : (box27686_0_gram260_right.bind (run row27686Orientation.signs 2 0x97419173)) = box27686_0_gram268_run0 := by decide +kernel

private theorem box27686_0_gram268_run : box27686_0_gram260_right.bind (run row27686Orientation.signs 2 0x97419173) = box27686_0_gram268_run0 :=
  box27686_0_gram268_run0_eq

private def box27686_0_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram268_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram268_left : Option (Grid 12) := box27686_0_gram268_leftRows.map Grid.ofRows
private theorem box27686_0_gram268_left_eq : splitChild? row27686Orientation.signs box27686_0_gram268_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram268_left := by decide +kernel

private def box27686_0_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram268_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram268_right : Option (Grid 12) := box27686_0_gram268_rightRows.map Grid.ofRows
private theorem box27686_0_gram268_right_eq : splitChild? row27686Orientation.signs box27686_0_gram268_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram268_right := by decide +kernel

private def box27686_0_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram268_left.bind (run row27686Orientation.signs 32 0x3271321073a88793a32198709740213032108793a27390737032a271a3219870974021303210a2739073a341437097402130321021738073a4714371327187317031))).map Grid.toRows)
private def box27686_0_gram269_run0 : Option (Grid 12) := box27686_0_gram269_run0Rows.map Grid.ofRows
private theorem box27686_0_gram269_run0_eq : (box27686_0_gram268_left.bind (run row27686Orientation.signs 32 0x3271321073a88793a32198709740213032108793a27390737032a271a3219870974021303210a2739073a341437097402130321021738073a4714371327187317031)) = box27686_0_gram269_run0 := by decide +kernel

private def box27686_0_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram269_run0.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_0_gram269_run32 : Option (Grid 12) := box27686_0_gram269_run32Rows.map Grid.ofRows
private theorem box27686_0_gram269_run32_eq : (box27686_0_gram269_run0.bind (run row27686Orientation.signs 1 0x3271)) = box27686_0_gram269_run32 := by decide +kernel

private theorem box27686_0_gram269_run : box27686_0_gram268_left.bind (run row27686Orientation.signs 33 0x3271321073a88793a32198709740213032108793a27390737032a271a3219870974021303210a2739073a341437097402130321021738073a4714371327187317031) = box27686_0_gram269_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x3271321073a88793a32198709740213032108793a27390737032a271a3219870974021303210a2739073a341437097402130321021738073a4714371327187317031 box27686_0_gram269_run0_eq (box27686_0_gram269_run32_eq)

def box27686_0_gram269 : Tree 12 := .close 33 0x3271321073a88793a32198709740213032108793a27390737032a271a3219870974021303210a2739073a341437097402130321021738073a4714371327187317031
private theorem box27686_0_gram269_checked : box27686_0_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram268_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram269_run (by decide +kernel)

private def box27686_0_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram268_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031))).map Grid.toRows)
private def box27686_0_gram270_run0 : Option (Grid 12) := box27686_0_gram270_run0Rows.map Grid.ofRows
private theorem box27686_0_gram270_run0_eq : (box27686_0_gram268_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031)) = box27686_0_gram270_run0 := by decide +kernel

private theorem box27686_0_gram270_run : box27686_0_gram268_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031) = box27686_0_gram270_run0 :=
  box27686_0_gram270_run0_eq

private def box27686_0_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram270_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram270_left : Option (Grid 12) := box27686_0_gram270_leftRows.map Grid.ofRows
private theorem box27686_0_gram270_left_eq : splitChild? row27686Orientation.signs box27686_0_gram270_run0 0 0 1 10 (84995899205686) false = box27686_0_gram270_left := by decide +kernel

private def box27686_0_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram270_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram270_right : Option (Grid 12) := box27686_0_gram270_rightRows.map Grid.ofRows
private theorem box27686_0_gram270_right_eq : splitChild? row27686Orientation.signs box27686_0_gram270_run0 0 0 1 10 (84995899205686) true = box27686_0_gram270_right := by decide +kernel

private def box27686_0_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram270_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_0_gram271_run0 : Option (Grid 12) := box27686_0_gram271_run0Rows.map Grid.ofRows
private theorem box27686_0_gram271_run0_eq : (box27686_0_gram270_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_0_gram271_run0 := by decide +kernel

private theorem box27686_0_gram271_run : box27686_0_gram270_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_0_gram271_run0 :=
  box27686_0_gram271_run0_eq

def box27686_0_gram271 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_0_gram271_checked : box27686_0_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram270_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram271_run (by decide +kernel)

private def box27686_0_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram270_right.bind (run row27686Orientation.signs 10 0x987387a18790987087a38073a34187a3a471a341))).map Grid.toRows)
private def box27686_0_gram272_run0 : Option (Grid 12) := box27686_0_gram272_run0Rows.map Grid.ofRows
private theorem box27686_0_gram272_run0_eq : (box27686_0_gram270_right.bind (run row27686Orientation.signs 10 0x987387a18790987087a38073a34187a3a471a341)) = box27686_0_gram272_run0 := by decide +kernel

private theorem box27686_0_gram272_run : box27686_0_gram270_right.bind (run row27686Orientation.signs 10 0x987387a18790987087a38073a34187a3a471a341) = box27686_0_gram272_run0 :=
  box27686_0_gram272_run0_eq

def box27686_0_gram272 : Tree 12 := .close 10 0x987387a18790987087a38073a34187a3a471a341
private theorem box27686_0_gram272_checked : box27686_0_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram270_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram272_run (by decide +kernel)

def box27686_0_gram270 : Tree 12 := .split 8 0x9740403143714351547175a1a4717031 1 10 (84995899205686) box27686_0_gram271 box27686_0_gram272
private theorem box27686_0_gram270_checked : box27686_0_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram268_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram270_run box27686_0_gram270_left_eq box27686_0_gram270_right_eq box27686_0_gram271_checked box27686_0_gram272_checked

def box27686_0_gram268 : Tree 12 := .split 2 0x97419173 1 7 (-132586579960204) box27686_0_gram269 box27686_0_gram270
private theorem box27686_0_gram268_checked : box27686_0_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram260_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram268_run box27686_0_gram268_left_eq box27686_0_gram268_right_eq box27686_0_gram269_checked box27686_0_gram270_checked

def box27686_0_gram260 : Tree 12 := .split 2 0xa941a471 3 7 (33778390474814) box27686_0_gram261 box27686_0_gram268
private theorem box27686_0_gram260_checked : box27686_0_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram244_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram260_run box27686_0_gram260_left_eq box27686_0_gram260_right_eq box27686_0_gram261_checked box27686_0_gram268_checked

def box27686_0_gram244 : Tree 12 := .split 0 0x0 1 10 (61200558828427) box27686_0_gram245 box27686_0_gram260
private theorem box27686_0_gram244_checked : box27686_0_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram242_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram244_run box27686_0_gram244_left_eq box27686_0_gram244_right_eq box27686_0_gram245_checked box27686_0_gram260_checked

def box27686_0_gram242 : Tree 12 := .split 0 0x0 1 7 (-156381920337463) box27686_0_gram243 box27686_0_gram244
private theorem box27686_0_gram242_checked : box27686_0_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram241_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram242_run box27686_0_gram242_left_eq box27686_0_gram242_right_eq box27686_0_gram243_checked box27686_0_gram244_checked

private def box27686_0_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram241_right.bind (run row27686Orientation.signs 23 0x73215021213032108273873171327032732121303210713221303210213032109731823071302130327170317130))).map Grid.toRows)
private def box27686_0_gram273_run0 : Option (Grid 12) := box27686_0_gram273_run0Rows.map Grid.ofRows
private theorem box27686_0_gram273_run0_eq : (box27686_0_gram241_right.bind (run row27686Orientation.signs 23 0x73215021213032108273873171327032732121303210713221303210213032109731823071302130327170317130)) = box27686_0_gram273_run0 := by decide +kernel

private theorem box27686_0_gram273_run : box27686_0_gram241_right.bind (run row27686Orientation.signs 23 0x73215021213032108273873171327032732121303210713221303210213032109731823071302130327170317130) = box27686_0_gram273_run0 :=
  box27686_0_gram273_run0_eq

private def box27686_0_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram273_run0 0 0 1 10 (61200558828427) false).map Grid.toRows)
private def box27686_0_gram273_left : Option (Grid 12) := box27686_0_gram273_leftRows.map Grid.ofRows
private theorem box27686_0_gram273_left_eq : splitChild? row27686Orientation.signs box27686_0_gram273_run0 0 0 1 10 (61200558828427) false = box27686_0_gram273_left := by decide +kernel

private def box27686_0_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram273_run0 0 0 1 10 (61200558828427) true).map Grid.toRows)
private def box27686_0_gram273_right : Option (Grid 12) := box27686_0_gram273_rightRows.map Grid.ofRows
private theorem box27686_0_gram273_right_eq : splitChild? row27686Orientation.signs box27686_0_gram273_run0 0 0 1 10 (61200558828427) true = box27686_0_gram273_right := by decide +kernel

private def box27686_0_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram273_left.bind (run row27686Orientation.signs 17 0xa27373a2a382a37282a1a28173a882a7a28787a3a37282a1a28182a7a273a372a281))).map Grid.toRows)
private def box27686_0_gram274_run0 : Option (Grid 12) := box27686_0_gram274_run0Rows.map Grid.ofRows
private theorem box27686_0_gram274_run0_eq : (box27686_0_gram273_left.bind (run row27686Orientation.signs 17 0xa27373a2a382a37282a1a28173a882a7a28787a3a37282a1a28182a7a273a372a281)) = box27686_0_gram274_run0 := by decide +kernel

private theorem box27686_0_gram274_run : box27686_0_gram273_left.bind (run row27686Orientation.signs 17 0xa27373a2a382a37282a1a28173a882a7a28787a3a37282a1a28182a7a273a372a281) = box27686_0_gram274_run0 :=
  box27686_0_gram274_run0_eq

def box27686_0_gram274 : Tree 12 := .close 17 0xa27373a2a382a37282a1a28173a882a7a28787a3a37282a1a28182a7a273a372a281
private theorem box27686_0_gram274_checked : box27686_0_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram273_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram274_run (by decide +kernel)

private def box27686_0_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram273_right.bind (run row27686Orientation.signs 4 0x435154a1a4714371))).map Grid.toRows)
private def box27686_0_gram275_run0 : Option (Grid 12) := box27686_0_gram275_run0Rows.map Grid.ofRows
private theorem box27686_0_gram275_run0_eq : (box27686_0_gram273_right.bind (run row27686Orientation.signs 4 0x435154a1a4714371)) = box27686_0_gram275_run0 := by decide +kernel

private theorem box27686_0_gram275_run : box27686_0_gram273_right.bind (run row27686Orientation.signs 4 0x435154a1a4714371) = box27686_0_gram275_run0 :=
  box27686_0_gram275_run0_eq

private def box27686_0_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram275_run0 0 0 3 7 (82019214657119) false).map Grid.toRows)
private def box27686_0_gram275_left : Option (Grid 12) := box27686_0_gram275_leftRows.map Grid.ofRows
private theorem box27686_0_gram275_left_eq : splitChild? row27686Orientation.signs box27686_0_gram275_run0 0 0 3 7 (82019214657119) false = box27686_0_gram275_left := by decide +kernel

private def box27686_0_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram275_run0 0 0 3 7 (82019214657119) true).map Grid.toRows)
private def box27686_0_gram275_right : Option (Grid 12) := box27686_0_gram275_rightRows.map Grid.ofRows
private theorem box27686_0_gram275_right_eq : splitChild? row27686Orientation.signs box27686_0_gram275_run0 0 0 3 7 (82019214657119) true = box27686_0_gram275_right := by decide +kernel

private def box27686_0_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram275_left.bind (run row27686Orientation.signs 4 0x9740827380737031))).map Grid.toRows)
private def box27686_0_gram276_run0 : Option (Grid 12) := box27686_0_gram276_run0Rows.map Grid.ofRows
private theorem box27686_0_gram276_run0_eq : (box27686_0_gram275_left.bind (run row27686Orientation.signs 4 0x9740827380737031)) = box27686_0_gram276_run0 := by decide +kernel

private theorem box27686_0_gram276_run : box27686_0_gram275_left.bind (run row27686Orientation.signs 4 0x9740827380737031) = box27686_0_gram276_run0 :=
  box27686_0_gram276_run0_eq

private def box27686_0_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram276_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram276_left : Option (Grid 12) := box27686_0_gram276_leftRows.map Grid.ofRows
private theorem box27686_0_gram276_left_eq : splitChild? row27686Orientation.signs box27686_0_gram276_run0 0 0 1 10 (84995899205686) false = box27686_0_gram276_left := by decide +kernel

private def box27686_0_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram276_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram276_right : Option (Grid 12) := box27686_0_gram276_rightRows.map Grid.ofRows
private theorem box27686_0_gram276_right_eq : splitChild? row27686Orientation.signs box27686_0_gram276_run0 0 0 1 10 (84995899205686) true = box27686_0_gram276_right := by decide +kernel

private def box27686_0_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram276_left.bind (run row27686Orientation.signs 11 0x9087807387a1872182a1a273a341a321a273a281a471))).map Grid.toRows)
private def box27686_0_gram277_run0 : Option (Grid 12) := box27686_0_gram277_run0Rows.map Grid.ofRows
private theorem box27686_0_gram277_run0_eq : (box27686_0_gram276_left.bind (run row27686Orientation.signs 11 0x9087807387a1872182a1a273a341a321a273a281a471)) = box27686_0_gram277_run0 := by decide +kernel

private theorem box27686_0_gram277_run : box27686_0_gram276_left.bind (run row27686Orientation.signs 11 0x9087807387a1872182a1a273a341a321a273a281a471) = box27686_0_gram277_run0 :=
  box27686_0_gram277_run0_eq

def box27686_0_gram277 : Tree 12 := .close 11 0x9087807387a1872182a1a273a341a321a273a281a471
private theorem box27686_0_gram277_checked : box27686_0_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram276_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram277_run (by decide +kernel)

private def box27686_0_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram276_right.bind (run row27686Orientation.signs 25 0x9074978387a1403198a087a09830a983a07380734351a051a341a32187a0a940a273a073507375a154a1a471a051a941a341))).map Grid.toRows)
private def box27686_0_gram278_run0 : Option (Grid 12) := box27686_0_gram278_run0Rows.map Grid.ofRows
private theorem box27686_0_gram278_run0_eq : (box27686_0_gram276_right.bind (run row27686Orientation.signs 25 0x9074978387a1403198a087a09830a983a07380734351a051a341a32187a0a940a273a073507375a154a1a471a051a941a341)) = box27686_0_gram278_run0 := by decide +kernel

private theorem box27686_0_gram278_run : box27686_0_gram276_right.bind (run row27686Orientation.signs 25 0x9074978387a1403198a087a09830a983a07380734351a051a341a32187a0a940a273a073507375a154a1a471a051a941a341) = box27686_0_gram278_run0 :=
  box27686_0_gram278_run0_eq

def box27686_0_gram278 : Tree 12 := .close 25 0x9074978387a1403198a087a09830a983a07380734351a051a341a32187a0a940a273a073507375a154a1a471a051a941a341
private theorem box27686_0_gram278_checked : box27686_0_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram276_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram278_run (by decide +kernel)

def box27686_0_gram276 : Tree 12 := .split 4 0x9740827380737031 1 10 (84995899205686) box27686_0_gram277 box27686_0_gram278
private theorem box27686_0_gram276_checked : box27686_0_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram275_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram276_run box27686_0_gram276_left_eq box27686_0_gram276_right_eq box27686_0_gram277_checked box27686_0_gram278_checked

private def box27686_0_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram275_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_0_gram279_run0 : Option (Grid 12) := box27686_0_gram279_run0Rows.map Grid.ofRows
private theorem box27686_0_gram279_run0_eq : (box27686_0_gram275_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_0_gram279_run0 := by decide +kernel

private theorem box27686_0_gram279_run : box27686_0_gram275_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_0_gram279_run0 :=
  box27686_0_gram279_run0_eq

def box27686_0_gram279 : Tree 12 := .close 3 0x321021733271
private theorem box27686_0_gram279_checked : box27686_0_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram275_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram279_run (by decide +kernel)

def box27686_0_gram275 : Tree 12 := .split 4 0x435154a1a4714371 3 7 (82019214657119) box27686_0_gram276 box27686_0_gram279
private theorem box27686_0_gram275_checked : box27686_0_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram273_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram275_run box27686_0_gram275_left_eq box27686_0_gram275_right_eq box27686_0_gram276_checked box27686_0_gram279_checked

def box27686_0_gram273 : Tree 12 := .split 23 0x73215021213032108273873171327032732121303210713221303210213032109731823071302130327170317130 1 10 (61200558828427) box27686_0_gram274 box27686_0_gram275
private theorem box27686_0_gram273_checked : box27686_0_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram241_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram273_run box27686_0_gram273_left_eq box27686_0_gram273_right_eq box27686_0_gram274_checked box27686_0_gram275_checked

def box27686_0_gram241 : Tree 12 := .split 0 0x0 3 7 (58091849134409) box27686_0_gram242 box27686_0_gram273
theorem box27686_0_gram241_checked : box27686_0_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram240_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram241_run box27686_0_gram241_left_eq box27686_0_gram241_right_eq box27686_0_gram242_checked box27686_0_gram273_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
