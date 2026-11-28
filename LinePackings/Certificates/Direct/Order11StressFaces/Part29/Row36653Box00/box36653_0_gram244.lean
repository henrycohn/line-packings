module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.Bounds

/-! # Gram checks for row 36653 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_0_gram244_run : box36653_0_gram198_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram198_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram198_right

private def box36653_0_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram198_right 0 0 0 5 (142622073275567) false).map Grid.toRows)
private def box36653_0_gram244_left : Option (Grid 11) := box36653_0_gram244_leftRows.map Grid.ofRows
private theorem box36653_0_gram244_left_eq : splitChild? row36653Orientation.signs box36653_0_gram198_right 0 0 0 5 (142622073275567) false = box36653_0_gram244_left := by decide +kernel

private def box36653_0_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram198_right 0 0 0 5 (142622073275567) true).map Grid.toRows)
private def box36653_0_gram244_right : Option (Grid 11) := box36653_0_gram244_rightRows.map Grid.ofRows
private theorem box36653_0_gram244_right_eq : splitChild? row36653Orientation.signs box36653_0_gram198_right 0 0 0 5 (142622073275567) true = box36653_0_gram244_right := by decide +kernel

private def box36653_0_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram244_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_0_gram245_run0 : Option (Grid 11) := box36653_0_gram245_run0Rows.map Grid.ofRows
private theorem box36653_0_gram245_run0_eq : (box36653_0_gram244_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_0_gram245_run0 := by decide +kernel

private theorem box36653_0_gram245_run : box36653_0_gram244_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_0_gram245_run0 :=
  box36653_0_gram245_run0_eq

private def box36653_0_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram245_run0 0 0 0 8 (142622073275567) false).map Grid.toRows)
private def box36653_0_gram245_left : Option (Grid 11) := box36653_0_gram245_leftRows.map Grid.ofRows
private theorem box36653_0_gram245_left_eq : splitChild? row36653Orientation.signs box36653_0_gram245_run0 0 0 0 8 (142622073275567) false = box36653_0_gram245_left := by decide +kernel

private def box36653_0_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram245_run0 0 0 0 8 (142622073275567) true).map Grid.toRows)
private def box36653_0_gram245_right : Option (Grid 11) := box36653_0_gram245_rightRows.map Grid.ofRows
private theorem box36653_0_gram245_right_eq : splitChild? row36653Orientation.signs box36653_0_gram245_run0 0 0 0 8 (142622073275567) true = box36653_0_gram245_right := by decide +kernel

private theorem box36653_0_gram246_run : box36653_0_gram245_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram245_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram245_left

private def box36653_0_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram245_left 0 0 5 8 (-38571021834008) false).map Grid.toRows)
private def box36653_0_gram246_left : Option (Grid 11) := box36653_0_gram246_leftRows.map Grid.ofRows
private theorem box36653_0_gram246_left_eq : splitChild? row36653Orientation.signs box36653_0_gram245_left 0 0 5 8 (-38571021834008) false = box36653_0_gram246_left := by decide +kernel

private def box36653_0_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram245_left 0 0 5 8 (-38571021834008) true).map Grid.toRows)
private def box36653_0_gram246_right : Option (Grid 11) := box36653_0_gram246_rightRows.map Grid.ofRows
private theorem box36653_0_gram246_right_eq : splitChild? row36653Orientation.signs box36653_0_gram245_left 0 0 5 8 (-38571021834008) true = box36653_0_gram246_right := by decide +kernel

private theorem box36653_0_gram247_run : box36653_0_gram246_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram246_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram246_left

private def box36653_0_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram246_left 0 0 0 5 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram247_left : Option (Grid 11) := box36653_0_gram247_leftRows.map Grid.ofRows
private theorem box36653_0_gram247_left_eq : splitChild? row36653Orientation.signs box36653_0_gram246_left 0 0 0 5 (116609310415177) false = box36653_0_gram247_left := by decide +kernel

private def box36653_0_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram246_left 0 0 0 5 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram247_right : Option (Grid 11) := box36653_0_gram247_rightRows.map Grid.ofRows
private theorem box36653_0_gram247_right_eq : splitChild? row36653Orientation.signs box36653_0_gram246_left 0 0 0 5 (116609310415177) true = box36653_0_gram247_right := by decide +kernel

private theorem box36653_0_gram248_run : box36653_0_gram247_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram247_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram247_left

private def box36653_0_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram247_left 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram248_left : Option (Grid 11) := box36653_0_gram248_leftRows.map Grid.ofRows
private theorem box36653_0_gram248_left_eq : splitChild? row36653Orientation.signs box36653_0_gram247_left 0 0 0 8 (116609310415177) false = box36653_0_gram248_left := by decide +kernel

private def box36653_0_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram247_left 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram248_right : Option (Grid 11) := box36653_0_gram248_rightRows.map Grid.ofRows
private theorem box36653_0_gram248_right_eq : splitChild? row36653Orientation.signs box36653_0_gram247_left 0 0 0 8 (116609310415177) true = box36653_0_gram248_right := by decide +kernel

private def box36653_0_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram248_left.bind (run row36653Orientation.signs 8 0x853053a8a384538043805310405154803180))).map Grid.toRows)
private def box36653_0_gram249_run0 : Option (Grid 11) := box36653_0_gram249_run0Rows.map Grid.ofRows
private theorem box36653_0_gram249_run0_eq : (box36653_0_gram248_left.bind (run row36653Orientation.signs 8 0x853053a8a384538043805310405154803180)) = box36653_0_gram249_run0 := by decide +kernel

private def box36653_0_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram249_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_0_gram249_run8 : Option (Grid 11) := box36653_0_gram249_run8Rows.map Grid.ofRows
private theorem box36653_0_gram249_run8_eq : (box36653_0_gram249_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_0_gram249_run8 := by decide +kernel

private theorem box36653_0_gram249_run : box36653_0_gram248_left.bind (run row36653Orientation.signs 9 0x853053a8a384538043805310405154803180) = box36653_0_gram249_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a384538043805310405154803180 box36653_0_gram249_run0_eq (box36653_0_gram249_run8_eq)

def box36653_0_gram249 : Tree 11 := .close 9 0x853053a8a384538043805310405154803180
private theorem box36653_0_gram249_checked : box36653_0_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram248_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram249_run (by decide +kernel)

private def box36653_0_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram248_right.bind (run row36653Orientation.signs 8 0x853053a8a3845380438053104083408131808150))).map Grid.toRows)
private def box36653_0_gram250_run0 : Option (Grid 11) := box36653_0_gram250_run0Rows.map Grid.ofRows
private theorem box36653_0_gram250_run0_eq : (box36653_0_gram248_right.bind (run row36653Orientation.signs 8 0x853053a8a3845380438053104083408131808150)) = box36653_0_gram250_run0 := by decide +kernel

private def box36653_0_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram250_run0.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_0_gram250_run8 : Option (Grid 11) := box36653_0_gram250_run8Rows.map Grid.ofRows
private theorem box36653_0_gram250_run8_eq : (box36653_0_gram250_run0.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_0_gram250_run8 := by decide +kernel

private theorem box36653_0_gram250_run : box36653_0_gram248_right.bind (run row36653Orientation.signs 10 0x853053a8a3845380438053104083408131808150) = box36653_0_gram250_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x853053a8a3845380438053104083408131808150 box36653_0_gram250_run0_eq (box36653_0_gram250_run8_eq)

def box36653_0_gram250 : Tree 11 := .close 10 0x853053a8a3845380438053104083408131808150
private theorem box36653_0_gram250_checked : box36653_0_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram248_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram250_run (by decide +kernel)

def box36653_0_gram248 : Tree 11 := .split 0 0x0 0 8 (116609310415177) box36653_0_gram249 box36653_0_gram250
private theorem box36653_0_gram248_checked : box36653_0_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram247_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram248_run box36653_0_gram248_left_eq box36653_0_gram248_right_eq box36653_0_gram249_checked box36653_0_gram250_checked

private def box36653_0_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram247_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_0_gram251_run0 : Option (Grid 11) := box36653_0_gram251_run0Rows.map Grid.ofRows
private theorem box36653_0_gram251_run0_eq : (box36653_0_gram247_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_0_gram251_run0 := by decide +kernel

private theorem box36653_0_gram251_run : box36653_0_gram247_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_0_gram251_run0 :=
  box36653_0_gram251_run0_eq

private def box36653_0_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram251_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram251_left : Option (Grid 11) := box36653_0_gram251_leftRows.map Grid.ofRows
private theorem box36653_0_gram251_left_eq : splitChild? row36653Orientation.signs box36653_0_gram251_run0 0 0 0 8 (116609310415177) false = box36653_0_gram251_left := by decide +kernel

private def box36653_0_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram251_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram251_right : Option (Grid 11) := box36653_0_gram251_rightRows.map Grid.ofRows
private theorem box36653_0_gram251_right_eq : splitChild? row36653Orientation.signs box36653_0_gram251_run0 0 0 0 8 (116609310415177) true = box36653_0_gram251_right := by decide +kernel

private def box36653_0_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram251_left.bind (run row36653Orientation.signs 8 0x53a8a340a0524380a285408182508150a083508353a8a384438040818150508353a8a384438040818150508353a8a384538043805310408131808150))).map Grid.toRows)
private def box36653_0_gram252_run0 : Option (Grid 11) := box36653_0_gram252_run0Rows.map Grid.ofRows
private theorem box36653_0_gram252_run0_eq : (box36653_0_gram251_left.bind (run row36653Orientation.signs 8 0x53a8a340a0524380a285408182508150a083508353a8a384438040818150508353a8a384438040818150508353a8a384538043805310408131808150)) = box36653_0_gram252_run0 := by decide +kernel

private def box36653_0_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram252_run0.bind (run row36653Orientation.signs 8 0x53a8a340a0524380a285408182508150a083508353a8a384438040818150508353a8a3844380408181505083))).map Grid.toRows)
private def box36653_0_gram252_run8 : Option (Grid 11) := box36653_0_gram252_run8Rows.map Grid.ofRows
private theorem box36653_0_gram252_run8_eq : (box36653_0_gram252_run0.bind (run row36653Orientation.signs 8 0x53a8a340a0524380a285408182508150a083508353a8a384438040818150508353a8a3844380408181505083)) = box36653_0_gram252_run8 := by decide +kernel

private def box36653_0_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram252_run8.bind (run row36653Orientation.signs 8 0x53a8a340a0524380a285408182508150a083508353a8a38443804081))).map Grid.toRows)
private def box36653_0_gram252_run16 : Option (Grid 11) := box36653_0_gram252_run16Rows.map Grid.ofRows
private theorem box36653_0_gram252_run16_eq : (box36653_0_gram252_run8.bind (run row36653Orientation.signs 8 0x53a8a340a0524380a285408182508150a083508353a8a38443804081)) = box36653_0_gram252_run16 := by decide +kernel

private def box36653_0_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram252_run16.bind (run row36653Orientation.signs 6 0x53a8a340a0524380a2854081))).map Grid.toRows)
private def box36653_0_gram252_run24 : Option (Grid 11) := box36653_0_gram252_run24Rows.map Grid.ofRows
private theorem box36653_0_gram252_run24_eq : (box36653_0_gram252_run16.bind (run row36653Orientation.signs 6 0x53a8a340a0524380a2854081)) = box36653_0_gram252_run24 := by decide +kernel

private theorem box36653_0_gram252_run : box36653_0_gram251_left.bind (run row36653Orientation.signs 30 0x53a8a340a0524380a285408182508150a083508353a8a384438040818150508353a8a384438040818150508353a8a384538043805310408131808150) = box36653_0_gram252_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x53a8a340a0524380a285408182508150a083508353a8a384438040818150508353a8a384438040818150508353a8a384538043805310408131808150 box36653_0_gram252_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x53a8a340a0524380a285408182508150a083508353a8a384438040818150508353a8a3844380408181505083 box36653_0_gram252_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x53a8a340a0524380a285408182508150a083508353a8a38443804081 box36653_0_gram252_run16_eq (box36653_0_gram252_run24_eq)))

private def box36653_0_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram252_run24 0 0 5 8 (-64583784694398) false).map Grid.toRows)
private def box36653_0_gram252_left : Option (Grid 11) := box36653_0_gram252_leftRows.map Grid.ofRows
private theorem box36653_0_gram252_left_eq : splitChild? row36653Orientation.signs box36653_0_gram252_run24 0 0 5 8 (-64583784694398) false = box36653_0_gram252_left := by decide +kernel

private def box36653_0_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram252_run24 0 0 5 8 (-64583784694398) true).map Grid.toRows)
private def box36653_0_gram252_right : Option (Grid 11) := box36653_0_gram252_rightRows.map Grid.ofRows
private theorem box36653_0_gram252_right_eq : splitChild? row36653Orientation.signs box36653_0_gram252_run24 0 0 5 8 (-64583784694398) true = box36653_0_gram252_right := by decide +kernel

private def box36653_0_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram252_left.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_0_gram253_run0 : Option (Grid 11) := box36653_0_gram253_run0Rows.map Grid.ofRows
private theorem box36653_0_gram253_run0_eq : (box36653_0_gram252_left.bind (run row36653Orientation.signs 1 0x8530)) = box36653_0_gram253_run0 := by decide +kernel

private theorem box36653_0_gram253_run : box36653_0_gram252_left.bind (run row36653Orientation.signs 1 0x8530) = box36653_0_gram253_run0 :=
  box36653_0_gram253_run0_eq

def box36653_0_gram253 : Tree 11 := .close 1 0x8530
private theorem box36653_0_gram253_checked : box36653_0_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram252_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram253_run (by decide +kernel)

private def box36653_0_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram252_right.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_0_gram254_run0 : Option (Grid 11) := box36653_0_gram254_run0Rows.map Grid.ofRows
private theorem box36653_0_gram254_run0_eq : (box36653_0_gram252_right.bind (run row36653Orientation.signs 1 0x8530)) = box36653_0_gram254_run0 := by decide +kernel

private theorem box36653_0_gram254_run : box36653_0_gram252_right.bind (run row36653Orientation.signs 1 0x8530) = box36653_0_gram254_run0 :=
  box36653_0_gram254_run0_eq

def box36653_0_gram254 : Tree 11 := .close 1 0x8530
private theorem box36653_0_gram254_checked : box36653_0_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram252_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram254_run (by decide +kernel)

def box36653_0_gram252 : Tree 11 := .split 30 0x53a8a340a0524380a285408182508150a083508353a8a384438040818150508353a8a384438040818150508353a8a384538043805310408131808150 5 8 (-64583784694398) box36653_0_gram253 box36653_0_gram254
private theorem box36653_0_gram252_checked : box36653_0_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram251_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram252_run box36653_0_gram252_left_eq box36653_0_gram252_right_eq box36653_0_gram253_checked box36653_0_gram254_checked

private def box36653_0_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram251_right.bind (run row36653Orientation.signs 7 0xa08353a8a3844380531040833180))).map Grid.toRows)
private def box36653_0_gram255_run0 : Option (Grid 11) := box36653_0_gram255_run0Rows.map Grid.ofRows
private theorem box36653_0_gram255_run0_eq : (box36653_0_gram251_right.bind (run row36653Orientation.signs 7 0xa08353a8a3844380531040833180)) = box36653_0_gram255_run0 := by decide +kernel

private theorem box36653_0_gram255_run : box36653_0_gram251_right.bind (run row36653Orientation.signs 7 0xa08353a8a3844380531040833180) = box36653_0_gram255_run0 :=
  box36653_0_gram255_run0_eq

private def box36653_0_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram255_run0 0 0 5 8 (-64583784694398) false).map Grid.toRows)
private def box36653_0_gram255_left : Option (Grid 11) := box36653_0_gram255_leftRows.map Grid.ofRows
private theorem box36653_0_gram255_left_eq : splitChild? row36653Orientation.signs box36653_0_gram255_run0 0 0 5 8 (-64583784694398) false = box36653_0_gram255_left := by decide +kernel

private def box36653_0_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram255_run0 0 0 5 8 (-64583784694398) true).map Grid.toRows)
private def box36653_0_gram255_right : Option (Grid 11) := box36653_0_gram255_rightRows.map Grid.ofRows
private theorem box36653_0_gram255_right_eq : splitChild? row36653Orientation.signs box36653_0_gram255_run0 0 0 5 8 (-64583784694398) true = box36653_0_gram255_right := by decide +kernel

private def box36653_0_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram255_left.bind (run row36653Orientation.signs 8 0x30a880a5a085a354a054a0515431315053a8a1858150))).map Grid.toRows)
private def box36653_0_gram256_run0 : Option (Grid 11) := box36653_0_gram256_run0Rows.map Grid.ofRows
private theorem box36653_0_gram256_run0_eq : (box36653_0_gram255_left.bind (run row36653Orientation.signs 8 0x30a880a5a085a354a054a0515431315053a8a1858150)) = box36653_0_gram256_run0 := by decide +kernel

private def box36653_0_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram256_run0.bind (run row36653Orientation.signs 3 0x30a880a5a085))).map Grid.toRows)
private def box36653_0_gram256_run8 : Option (Grid 11) := box36653_0_gram256_run8Rows.map Grid.ofRows
private theorem box36653_0_gram256_run8_eq : (box36653_0_gram256_run0.bind (run row36653Orientation.signs 3 0x30a880a5a085)) = box36653_0_gram256_run8 := by decide +kernel

private theorem box36653_0_gram256_run : box36653_0_gram255_left.bind (run row36653Orientation.signs 11 0x30a880a5a085a354a054a0515431315053a8a1858150) = box36653_0_gram256_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x30a880a5a085a354a054a0515431315053a8a1858150 box36653_0_gram256_run0_eq (box36653_0_gram256_run8_eq)

def box36653_0_gram256 : Tree 11 := .close 11 0x30a880a5a085a354a054a0515431315053a8a1858150
private theorem box36653_0_gram256_checked : box36653_0_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram255_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram256_run (by decide +kernel)

private def box36653_0_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram255_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_0_gram257_run0 : Option (Grid 11) := box36653_0_gram257_run0Rows.map Grid.ofRows
private theorem box36653_0_gram257_run0_eq : (box36653_0_gram255_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_0_gram257_run0 := by decide +kernel

private theorem box36653_0_gram257_run : box36653_0_gram255_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_0_gram257_run0 :=
  box36653_0_gram257_run0_eq

def box36653_0_gram257 : Tree 11 := .close 2 0x80535380
private theorem box36653_0_gram257_checked : box36653_0_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram255_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram257_run (by decide +kernel)

def box36653_0_gram255 : Tree 11 := .split 7 0xa08353a8a3844380531040833180 5 8 (-64583784694398) box36653_0_gram256 box36653_0_gram257
private theorem box36653_0_gram255_checked : box36653_0_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram251_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram255_run box36653_0_gram255_left_eq box36653_0_gram255_right_eq box36653_0_gram256_checked box36653_0_gram257_checked

def box36653_0_gram251 : Tree 11 := .split 1 0x4051 0 8 (116609310415177) box36653_0_gram252 box36653_0_gram255
private theorem box36653_0_gram251_checked : box36653_0_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram247_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram251_run box36653_0_gram251_left_eq box36653_0_gram251_right_eq box36653_0_gram252_checked box36653_0_gram255_checked

def box36653_0_gram247 : Tree 11 := .split 0 0x0 0 5 (116609310415177) box36653_0_gram248 box36653_0_gram251
private theorem box36653_0_gram247_checked : box36653_0_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram246_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram247_run box36653_0_gram247_left_eq box36653_0_gram247_right_eq box36653_0_gram248_checked box36653_0_gram251_checked

private def box36653_0_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram246_right.bind (run row36653Orientation.signs 6 0xa083a3844380405154a8a285))).map Grid.toRows)
private def box36653_0_gram258_run0 : Option (Grid 11) := box36653_0_gram258_run0Rows.map Grid.ofRows
private theorem box36653_0_gram258_run0_eq : (box36653_0_gram246_right.bind (run row36653Orientation.signs 6 0xa083a3844380405154a8a285)) = box36653_0_gram258_run0 := by decide +kernel

private theorem box36653_0_gram258_run : box36653_0_gram246_right.bind (run row36653Orientation.signs 6 0xa083a3844380405154a8a285) = box36653_0_gram258_run0 :=
  box36653_0_gram258_run0_eq

private def box36653_0_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram258_run0 0 0 0 5 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram258_left : Option (Grid 11) := box36653_0_gram258_leftRows.map Grid.ofRows
private theorem box36653_0_gram258_left_eq : splitChild? row36653Orientation.signs box36653_0_gram258_run0 0 0 0 5 (116609310415177) false = box36653_0_gram258_left := by decide +kernel

private def box36653_0_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram258_run0 0 0 0 5 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram258_right : Option (Grid 11) := box36653_0_gram258_rightRows.map Grid.ofRows
private theorem box36653_0_gram258_right_eq : splitChild? row36653Orientation.signs box36653_0_gram258_run0 0 0 0 5 (116609310415177) true = box36653_0_gram258_right := by decide +kernel

private def box36653_0_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram258_left.bind (run row36653Orientation.signs 8 0x43a0a4804380a34080a4a083a052405154a0a250a340a24042866483a0834380a340a0524251405154808250))).map Grid.toRows)
private def box36653_0_gram259_run0 : Option (Grid 11) := box36653_0_gram259_run0Rows.map Grid.ofRows
private theorem box36653_0_gram259_run0_eq : (box36653_0_gram258_left.bind (run row36653Orientation.signs 8 0x43a0a4804380a34080a4a083a052405154a0a250a340a24042866483a0834380a340a0524251405154808250)) = box36653_0_gram259_run0 := by decide +kernel

private def box36653_0_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram259_run0.bind (run row36653Orientation.signs 8 0x43a0a4804380a34080a4a083a052405154a0a250a340a24042866483))).map Grid.toRows)
private def box36653_0_gram259_run8 : Option (Grid 11) := box36653_0_gram259_run8Rows.map Grid.ofRows
private theorem box36653_0_gram259_run8_eq : (box36653_0_gram259_run0.bind (run row36653Orientation.signs 8 0x43a0a4804380a34080a4a083a052405154a0a250a340a24042866483)) = box36653_0_gram259_run8 := by decide +kernel

private def box36653_0_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram259_run8.bind (run row36653Orientation.signs 6 0x43a0a4804380a34080a4a083))).map Grid.toRows)
private def box36653_0_gram259_run16 : Option (Grid 11) := box36653_0_gram259_run16Rows.map Grid.ofRows
private theorem box36653_0_gram259_run16_eq : (box36653_0_gram259_run8.bind (run row36653Orientation.signs 6 0x43a0a4804380a34080a4a083)) = box36653_0_gram259_run16 := by decide +kernel

private theorem box36653_0_gram259_run : box36653_0_gram258_left.bind (run row36653Orientation.signs 22 0x43a0a4804380a34080a4a083a052405154a0a250a340a24042866483a0834380a340a0524251405154808250) = box36653_0_gram259_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x43a0a4804380a34080a4a083a052405154a0a250a340a24042866483a0834380a340a0524251405154808250 box36653_0_gram259_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x43a0a4804380a34080a4a083a052405154a0a250a340a24042866483 box36653_0_gram259_run8_eq (box36653_0_gram259_run16_eq))

def box36653_0_gram259 : Tree 11 := .close 22 0x43a0a4804380a34080a4a083a052405154a0a250a340a24042866483a0834380a340a0524251405154808250
private theorem box36653_0_gram259_checked : box36653_0_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram258_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram259_run (by decide +kernel)

private def box36653_0_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram258_right.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a0a4804380428680a4a08354a1405164a054a0a340a185a083a0528150a3408140a285a0526052405182502150))).map Grid.toRows)
private def box36653_0_gram260_run0 : Option (Grid 11) := box36653_0_gram260_run0Rows.map Grid.ofRows
private theorem box36653_0_gram260_run0_eq : (box36653_0_gram258_right.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a0a4804380428680a4a08354a1405164a054a0a340a185a083a0528150a3408140a285a0526052405182502150)) = box36653_0_gram260_run0 := by decide +kernel

private def box36653_0_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram260_run0.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a0a4804380428680a4a08354a1405164a054a0a340a185a083a0528150))).map Grid.toRows)
private def box36653_0_gram260_run8 : Option (Grid 11) := box36653_0_gram260_run8Rows.map Grid.ofRows
private theorem box36653_0_gram260_run8_eq : (box36653_0_gram260_run0.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a0a4804380428680a4a08354a1405164a054a0a340a185a083a0528150)) = box36653_0_gram260_run8 := by decide +kernel

private def box36653_0_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram260_run8.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a0a4804380428680a4a08354a1))).map Grid.toRows)
private def box36653_0_gram260_run16 : Option (Grid 11) := box36653_0_gram260_run16Rows.map Grid.ofRows
private theorem box36653_0_gram260_run16_eq : (box36653_0_gram260_run8.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a0a4804380428680a4a08354a1)) = box36653_0_gram260_run16 := by decide +kernel

private def box36653_0_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram260_run16.bind (run row36653Orientation.signs 5 0x63203264604342514051))).map Grid.toRows)
private def box36653_0_gram260_run24 : Option (Grid 11) := box36653_0_gram260_run24Rows.map Grid.ofRows
private theorem box36653_0_gram260_run24_eq : (box36653_0_gram260_run16.bind (run row36653Orientation.signs 5 0x63203264604342514051)) = box36653_0_gram260_run24 := by decide +kernel

private theorem box36653_0_gram260_run : box36653_0_gram258_right.bind (run row36653Orientation.signs 29 0x6320326460434251405164a054a0a4804380428680a4a08354a1405164a054a0a340a185a083a0528150a3408140a285a0526052405182502150) = box36653_0_gram260_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x6320326460434251405164a054a0a4804380428680a4a08354a1405164a054a0a340a185a083a0528150a3408140a285a0526052405182502150 box36653_0_gram260_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x6320326460434251405164a054a0a4804380428680a4a08354a1405164a054a0a340a185a083a0528150 box36653_0_gram260_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x6320326460434251405164a054a0a4804380428680a4a08354a1 box36653_0_gram260_run16_eq (box36653_0_gram260_run24_eq)))

def box36653_0_gram260 : Tree 11 := .close 29 0x6320326460434251405164a054a0a4804380428680a4a08354a1405164a054a0a340a185a083a0528150a3408140a285a0526052405182502150
private theorem box36653_0_gram260_checked : box36653_0_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram258_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram260_run (by decide +kernel)

def box36653_0_gram258 : Tree 11 := .split 6 0xa083a3844380405154a8a285 0 5 (116609310415177) box36653_0_gram259 box36653_0_gram260
private theorem box36653_0_gram258_checked : box36653_0_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram246_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram258_run box36653_0_gram258_left_eq box36653_0_gram258_right_eq box36653_0_gram259_checked box36653_0_gram260_checked

def box36653_0_gram246 : Tree 11 := .split 0 0x0 5 8 (-38571021834008) box36653_0_gram247 box36653_0_gram258
private theorem box36653_0_gram246_checked : box36653_0_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram245_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram246_run box36653_0_gram246_left_eq box36653_0_gram246_right_eq box36653_0_gram247_checked box36653_0_gram258_checked

private def box36653_0_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram245_right.bind (run row36653Orientation.signs 7 0x4083438053104083318081308210))).map Grid.toRows)
private def box36653_0_gram261_run0 : Option (Grid 11) := box36653_0_gram261_run0Rows.map Grid.ofRows
private theorem box36653_0_gram261_run0_eq : (box36653_0_gram245_right.bind (run row36653Orientation.signs 7 0x4083438053104083318081308210)) = box36653_0_gram261_run0 := by decide +kernel

private theorem box36653_0_gram261_run : box36653_0_gram245_right.bind (run row36653Orientation.signs 7 0x4083438053104083318081308210) = box36653_0_gram261_run0 :=
  box36653_0_gram261_run0_eq

private def box36653_0_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram261_run0 0 0 5 8 (-38571021834008) false).map Grid.toRows)
private def box36653_0_gram261_left : Option (Grid 11) := box36653_0_gram261_leftRows.map Grid.ofRows
private theorem box36653_0_gram261_left_eq : splitChild? row36653Orientation.signs box36653_0_gram261_run0 0 0 5 8 (-38571021834008) false = box36653_0_gram261_left := by decide +kernel

private def box36653_0_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram261_run0 0 0 5 8 (-38571021834008) true).map Grid.toRows)
private def box36653_0_gram261_right : Option (Grid 11) := box36653_0_gram261_rightRows.map Grid.ofRows
private theorem box36653_0_gram261_right_eq : splitChild? row36653Orientation.signs box36653_0_gram261_run0 0 0 5 8 (-38571021834008) true = box36653_0_gram261_right := by decide +kernel

private theorem box36653_0_gram262_run : box36653_0_gram261_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram261_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram261_left

private def box36653_0_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram261_left 0 0 0 5 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram262_left : Option (Grid 11) := box36653_0_gram262_leftRows.map Grid.ofRows
private theorem box36653_0_gram262_left_eq : splitChild? row36653Orientation.signs box36653_0_gram261_left 0 0 0 5 (116609310415177) false = box36653_0_gram262_left := by decide +kernel

private def box36653_0_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram261_left 0 0 0 5 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram262_right : Option (Grid 11) := box36653_0_gram262_rightRows.map Grid.ofRows
private theorem box36653_0_gram262_right_eq : splitChild? row36653Orientation.signs box36653_0_gram261_left 0 0 0 5 (116609310415177) true = box36653_0_gram262_right := by decide +kernel

private def box36653_0_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram262_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_0_gram263_run0 : Option (Grid 11) := box36653_0_gram263_run0Rows.map Grid.ofRows
private theorem box36653_0_gram263_run0_eq : (box36653_0_gram262_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_0_gram263_run0 := by decide +kernel

private theorem box36653_0_gram263_run : box36653_0_gram262_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_0_gram263_run0 :=
  box36653_0_gram263_run0_eq

private def box36653_0_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram263_run0 0 0 0 8 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram263_left : Option (Grid 11) := box36653_0_gram263_leftRows.map Grid.ofRows
private theorem box36653_0_gram263_left_eq : splitChild? row36653Orientation.signs box36653_0_gram263_run0 0 0 0 8 (168634836135957) false = box36653_0_gram263_left := by decide +kernel

private def box36653_0_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram263_run0 0 0 0 8 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram263_right : Option (Grid 11) := box36653_0_gram263_rightRows.map Grid.ofRows
private theorem box36653_0_gram263_right_eq : splitChild? row36653Orientation.signs box36653_0_gram263_run0 0 0 0 8 (168634836135957) true = box36653_0_gram263_right := by decide +kernel

private def box36653_0_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram263_left.bind (run row36653Orientation.signs 7 0x50835380531053a8a38443803180))).map Grid.toRows)
private def box36653_0_gram264_run0 : Option (Grid 11) := box36653_0_gram264_run0Rows.map Grid.ofRows
private theorem box36653_0_gram264_run0_eq : (box36653_0_gram263_left.bind (run row36653Orientation.signs 7 0x50835380531053a8a38443803180)) = box36653_0_gram264_run0 := by decide +kernel

private theorem box36653_0_gram264_run : box36653_0_gram263_left.bind (run row36653Orientation.signs 7 0x50835380531053a8a38443803180) = box36653_0_gram264_run0 :=
  box36653_0_gram264_run0_eq

def box36653_0_gram264 : Tree 11 := .close 7 0x50835380531053a8a38443803180
private theorem box36653_0_gram264_checked : box36653_0_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram263_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram264_run (by decide +kernel)

private def box36653_0_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram263_right.bind (run row36653Orientation.signs 8 0x83508530532053a832a8a3545410531053a8a285a38440834380318081308210))).map Grid.toRows)
private def box36653_0_gram265_run0 : Option (Grid 11) := box36653_0_gram265_run0Rows.map Grid.ofRows
private theorem box36653_0_gram265_run0_eq : (box36653_0_gram263_right.bind (run row36653Orientation.signs 8 0x83508530532053a832a8a3545410531053a8a285a38440834380318081308210)) = box36653_0_gram265_run0 := by decide +kernel

private def box36653_0_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram265_run0.bind (run row36653Orientation.signs 8 0x83508530532053a832a8a35454105310))).map Grid.toRows)
private def box36653_0_gram265_run8 : Option (Grid 11) := box36653_0_gram265_run8Rows.map Grid.ofRows
private theorem box36653_0_gram265_run8_eq : (box36653_0_gram265_run0.bind (run row36653Orientation.signs 8 0x83508530532053a832a8a35454105310)) = box36653_0_gram265_run8 := by decide +kernel

private theorem box36653_0_gram265_run : box36653_0_gram263_right.bind (run row36653Orientation.signs 16 0x83508530532053a832a8a3545410531053a8a285a38440834380318081308210) = box36653_0_gram265_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x83508530532053a832a8a3545410531053a8a285a38440834380318081308210 box36653_0_gram265_run0_eq (box36653_0_gram265_run8_eq)

def box36653_0_gram265 : Tree 11 := .close 16 0x83508530532053a832a8a3545410531053a8a285a38440834380318081308210
private theorem box36653_0_gram265_checked : box36653_0_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram263_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram265_run (by decide +kernel)

def box36653_0_gram263 : Tree 11 := .split 1 0x2150 0 8 (168634836135957) box36653_0_gram264 box36653_0_gram265
private theorem box36653_0_gram263_checked : box36653_0_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram262_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram263_run box36653_0_gram263_left_eq box36653_0_gram263_right_eq box36653_0_gram264_checked box36653_0_gram265_checked

private def box36653_0_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram262_right.bind (run row36653Orientation.signs 8 0x5340541053a8a3844083438040512150))).map Grid.toRows)
private def box36653_0_gram266_run0 : Option (Grid 11) := box36653_0_gram266_run0Rows.map Grid.ofRows
private theorem box36653_0_gram266_run0_eq : (box36653_0_gram262_right.bind (run row36653Orientation.signs 8 0x5340541053a8a3844083438040512150)) = box36653_0_gram266_run0 := by decide +kernel

private theorem box36653_0_gram266_run : box36653_0_gram262_right.bind (run row36653Orientation.signs 8 0x5340541053a8a3844083438040512150) = box36653_0_gram266_run0 :=
  box36653_0_gram266_run0_eq

private def box36653_0_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram266_run0 0 0 0 8 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram266_left : Option (Grid 11) := box36653_0_gram266_leftRows.map Grid.ofRows
private theorem box36653_0_gram266_left_eq : splitChild? row36653Orientation.signs box36653_0_gram266_run0 0 0 0 8 (168634836135957) false = box36653_0_gram266_left := by decide +kernel

private def box36653_0_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram266_run0 0 0 0 8 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram266_right : Option (Grid 11) := box36653_0_gram266_rightRows.map Grid.ofRows
private theorem box36653_0_gram266_right_eq : splitChild? row36653Orientation.signs box36653_0_gram266_run0 0 0 0 8 (168634836135957) true = box36653_0_gram266_right := by decide +kernel

private def box36653_0_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram266_left.bind (run row36653Orientation.signs 8 0x8350853053203251315053a8a35443803180))).map Grid.toRows)
private def box36653_0_gram267_run0 : Option (Grid 11) := box36653_0_gram267_run0Rows.map Grid.ofRows
private theorem box36653_0_gram267_run0_eq : (box36653_0_gram266_left.bind (run row36653Orientation.signs 8 0x8350853053203251315053a8a35443803180)) = box36653_0_gram267_run0 := by decide +kernel

private def box36653_0_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram267_run0.bind (run row36653Orientation.signs 1 0x8350))).map Grid.toRows)
private def box36653_0_gram267_run8 : Option (Grid 11) := box36653_0_gram267_run8Rows.map Grid.ofRows
private theorem box36653_0_gram267_run8_eq : (box36653_0_gram267_run0.bind (run row36653Orientation.signs 1 0x8350)) = box36653_0_gram267_run8 := by decide +kernel

private theorem box36653_0_gram267_run : box36653_0_gram266_left.bind (run row36653Orientation.signs 9 0x8350853053203251315053a8a35443803180) = box36653_0_gram267_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x8350853053203251315053a8a35443803180 box36653_0_gram267_run0_eq (box36653_0_gram267_run8_eq)

def box36653_0_gram267 : Tree 11 := .close 9 0x8350853053203251315053a8a35443803180
private theorem box36653_0_gram267_checked : box36653_0_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram266_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram267_run (by decide +kernel)

private def box36653_0_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram266_right.bind (run row36653Orientation.signs 8 0x429692864285986482544263645354314350315053205410421053a832a84286a285a3544083438031808210))).map Grid.toRows)
private def box36653_0_gram268_run0 : Option (Grid 11) := box36653_0_gram268_run0Rows.map Grid.ofRows
private theorem box36653_0_gram268_run0_eq : (box36653_0_gram266_right.bind (run row36653Orientation.signs 8 0x429692864285986482544263645354314350315053205410421053a832a84286a285a3544083438031808210)) = box36653_0_gram268_run0 := by decide +kernel

private def box36653_0_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram268_run0.bind (run row36653Orientation.signs 8 0x429692864285986482544263645354314350315053205410421053a8))).map Grid.toRows)
private def box36653_0_gram268_run8 : Option (Grid 11) := box36653_0_gram268_run8Rows.map Grid.ofRows
private theorem box36653_0_gram268_run8_eq : (box36653_0_gram268_run0.bind (run row36653Orientation.signs 8 0x429692864285986482544263645354314350315053205410421053a8)) = box36653_0_gram268_run8 := by decide +kernel

private def box36653_0_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram268_run8.bind (run row36653Orientation.signs 6 0x429692864285986482544263))).map Grid.toRows)
private def box36653_0_gram268_run16 : Option (Grid 11) := box36653_0_gram268_run16Rows.map Grid.ofRows
private theorem box36653_0_gram268_run16_eq : (box36653_0_gram268_run8.bind (run row36653Orientation.signs 6 0x429692864285986482544263)) = box36653_0_gram268_run16 := by decide +kernel

private theorem box36653_0_gram268_run : box36653_0_gram266_right.bind (run row36653Orientation.signs 22 0x429692864285986482544263645354314350315053205410421053a832a84286a285a3544083438031808210) = box36653_0_gram268_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x429692864285986482544263645354314350315053205410421053a832a84286a285a3544083438031808210 box36653_0_gram268_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x429692864285986482544263645354314350315053205410421053a8 box36653_0_gram268_run8_eq (box36653_0_gram268_run16_eq))

def box36653_0_gram268 : Tree 11 := .close 22 0x429692864285986482544263645354314350315053205410421053a832a84286a285a3544083438031808210
private theorem box36653_0_gram268_checked : box36653_0_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram266_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram268_run (by decide +kernel)

def box36653_0_gram266 : Tree 11 := .split 8 0x5340541053a8a3844083438040512150 0 8 (168634836135957) box36653_0_gram267 box36653_0_gram268
private theorem box36653_0_gram266_checked : box36653_0_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram262_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram266_run box36653_0_gram266_left_eq box36653_0_gram266_right_eq box36653_0_gram267_checked box36653_0_gram268_checked

def box36653_0_gram262 : Tree 11 := .split 0 0x0 0 5 (116609310415177) box36653_0_gram263 box36653_0_gram266
private theorem box36653_0_gram262_checked : box36653_0_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram261_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram262_run box36653_0_gram262_left_eq box36653_0_gram262_right_eq box36653_0_gram263_checked box36653_0_gram266_checked

private def box36653_0_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram261_right.bind (run row36653Orientation.signs 8 0x541040a5a05450835463a04354313140438553a4a354a083534054104385a38440835380438053405410405154a853a86582))).map Grid.toRows)
private def box36653_0_gram269_run0 : Option (Grid 11) := box36653_0_gram269_run0Rows.map Grid.ofRows
private theorem box36653_0_gram269_run0_eq : (box36653_0_gram261_right.bind (run row36653Orientation.signs 8 0x541040a5a05450835463a04354313140438553a4a354a083534054104385a38440835380438053405410405154a853a86582)) = box36653_0_gram269_run0 := by decide +kernel

private def box36653_0_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram269_run0.bind (run row36653Orientation.signs 8 0x541040a5a05450835463a04354313140438553a4a354a083534054104385a3844083))).map Grid.toRows)
private def box36653_0_gram269_run8 : Option (Grid 11) := box36653_0_gram269_run8Rows.map Grid.ofRows
private theorem box36653_0_gram269_run8_eq : (box36653_0_gram269_run0.bind (run row36653Orientation.signs 8 0x541040a5a05450835463a04354313140438553a4a354a083534054104385a3844083)) = box36653_0_gram269_run8 := by decide +kernel

private def box36653_0_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram269_run8.bind (run row36653Orientation.signs 8 0x541040a5a05450835463a043543131404385))).map Grid.toRows)
private def box36653_0_gram269_run16 : Option (Grid 11) := box36653_0_gram269_run16Rows.map Grid.ofRows
private theorem box36653_0_gram269_run16_eq : (box36653_0_gram269_run8.bind (run row36653Orientation.signs 8 0x541040a5a05450835463a043543131404385)) = box36653_0_gram269_run16 := by decide +kernel

private def box36653_0_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram269_run16.bind (run row36653Orientation.signs 1 0x5410))).map Grid.toRows)
private def box36653_0_gram269_run24 : Option (Grid 11) := box36653_0_gram269_run24Rows.map Grid.ofRows
private theorem box36653_0_gram269_run24_eq : (box36653_0_gram269_run16.bind (run row36653Orientation.signs 1 0x5410)) = box36653_0_gram269_run24 := by decide +kernel

private theorem box36653_0_gram269_run : box36653_0_gram261_right.bind (run row36653Orientation.signs 25 0x541040a5a05450835463a04354313140438553a4a354a083534054104385a38440835380438053405410405154a853a86582) = box36653_0_gram269_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x541040a5a05450835463a04354313140438553a4a354a083534054104385a38440835380438053405410405154a853a86582 box36653_0_gram269_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x541040a5a05450835463a04354313140438553a4a354a083534054104385a3844083 box36653_0_gram269_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x541040a5a05450835463a043543131404385 box36653_0_gram269_run16_eq (box36653_0_gram269_run24_eq)))

def box36653_0_gram269 : Tree 11 := .close 25 0x541040a5a05450835463a04354313140438553a4a354a083534054104385a38440835380438053405410405154a853a86582
private theorem box36653_0_gram269_checked : box36653_0_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram261_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram269_run (by decide +kernel)

def box36653_0_gram261 : Tree 11 := .split 7 0x4083438053104083318081308210 5 8 (-38571021834008) box36653_0_gram262 box36653_0_gram269
private theorem box36653_0_gram261_checked : box36653_0_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram245_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram261_run box36653_0_gram261_left_eq box36653_0_gram261_right_eq box36653_0_gram262_checked box36653_0_gram269_checked

def box36653_0_gram245 : Tree 11 := .split 1 0x2150 0 8 (142622073275567) box36653_0_gram246 box36653_0_gram261
private theorem box36653_0_gram245_checked : box36653_0_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram244_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram245_run box36653_0_gram245_left_eq box36653_0_gram245_right_eq box36653_0_gram246_checked box36653_0_gram261_checked

private def box36653_0_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram244_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_0_gram270_run0 : Option (Grid 11) := box36653_0_gram270_run0Rows.map Grid.ofRows
private theorem box36653_0_gram270_run0_eq : (box36653_0_gram244_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_0_gram270_run0 := by decide +kernel

private theorem box36653_0_gram270_run : box36653_0_gram244_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_0_gram270_run0 :=
  box36653_0_gram270_run0_eq

private def box36653_0_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram270_run0 0 0 0 8 (142622073275567) false).map Grid.toRows)
private def box36653_0_gram270_left : Option (Grid 11) := box36653_0_gram270_leftRows.map Grid.ofRows
private theorem box36653_0_gram270_left_eq : splitChild? row36653Orientation.signs box36653_0_gram270_run0 0 0 0 8 (142622073275567) false = box36653_0_gram270_left := by decide +kernel

private def box36653_0_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram270_run0 0 0 0 8 (142622073275567) true).map Grid.toRows)
private def box36653_0_gram270_right : Option (Grid 11) := box36653_0_gram270_rightRows.map Grid.ofRows
private theorem box36653_0_gram270_right_eq : splitChild? row36653Orientation.signs box36653_0_gram270_run0 0 0 0 8 (142622073275567) true = box36653_0_gram270_right := by decide +kernel

private def box36653_0_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram270_left.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_0_gram271_run0 : Option (Grid 11) := box36653_0_gram271_run0Rows.map Grid.ofRows
private theorem box36653_0_gram271_run0_eq : (box36653_0_gram270_left.bind (run row36653Orientation.signs 1 0x3180)) = box36653_0_gram271_run0 := by decide +kernel

private theorem box36653_0_gram271_run : box36653_0_gram270_left.bind (run row36653Orientation.signs 1 0x3180) = box36653_0_gram271_run0 :=
  box36653_0_gram271_run0_eq

private def box36653_0_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram271_run0 0 0 5 8 (-38571021834008) false).map Grid.toRows)
private def box36653_0_gram271_left : Option (Grid 11) := box36653_0_gram271_leftRows.map Grid.ofRows
private theorem box36653_0_gram271_left_eq : splitChild? row36653Orientation.signs box36653_0_gram271_run0 0 0 5 8 (-38571021834008) false = box36653_0_gram271_left := by decide +kernel

private def box36653_0_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram271_run0 0 0 5 8 (-38571021834008) true).map Grid.toRows)
private def box36653_0_gram271_right : Option (Grid 11) := box36653_0_gram271_rightRows.map Grid.ofRows
private theorem box36653_0_gram271_right_eq : splitChild? row36653Orientation.signs box36653_0_gram271_run0 0 0 5 8 (-38571021834008) true = box36653_0_gram271_right := by decide +kernel

private theorem box36653_0_gram272_run : box36653_0_gram271_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram271_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram271_left

private def box36653_0_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram271_left 0 0 0 5 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram272_left : Option (Grid 11) := box36653_0_gram272_leftRows.map Grid.ofRows
private theorem box36653_0_gram272_left_eq : splitChild? row36653Orientation.signs box36653_0_gram271_left 0 0 0 5 (168634836135957) false = box36653_0_gram272_left := by decide +kernel

private def box36653_0_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram271_left 0 0 0 5 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram272_right : Option (Grid 11) := box36653_0_gram272_rightRows.map Grid.ofRows
private theorem box36653_0_gram272_right_eq : splitChild? row36653Orientation.signs box36653_0_gram271_left 0 0 0 5 (168634836135957) true = box36653_0_gram272_right := by decide +kernel

private def box36653_0_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram272_left.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_0_gram273_run0 : Option (Grid 11) := box36653_0_gram273_run0Rows.map Grid.ofRows
private theorem box36653_0_gram273_run0_eq : (box36653_0_gram272_left.bind (run row36653Orientation.signs 1 0x4051)) = box36653_0_gram273_run0 := by decide +kernel

private theorem box36653_0_gram273_run : box36653_0_gram272_left.bind (run row36653Orientation.signs 1 0x4051) = box36653_0_gram273_run0 :=
  box36653_0_gram273_run0_eq

private def box36653_0_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram273_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram273_left : Option (Grid 11) := box36653_0_gram273_leftRows.map Grid.ofRows
private theorem box36653_0_gram273_left_eq : splitChild? row36653Orientation.signs box36653_0_gram273_run0 0 0 0 8 (116609310415177) false = box36653_0_gram273_left := by decide +kernel

private def box36653_0_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram273_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram273_right : Option (Grid 11) := box36653_0_gram273_rightRows.map Grid.ofRows
private theorem box36653_0_gram273_right_eq : splitChild? row36653Orientation.signs box36653_0_gram273_run0 0 0 0 8 (116609310415177) true = box36653_0_gram273_right := by decide +kernel

private def box36653_0_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram273_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_0_gram274_run0 : Option (Grid 11) := box36653_0_gram274_run0Rows.map Grid.ofRows
private theorem box36653_0_gram274_run0_eq : (box36653_0_gram273_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_0_gram274_run0 := by decide +kernel

private theorem box36653_0_gram274_run : box36653_0_gram273_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_0_gram274_run0 :=
  box36653_0_gram274_run0_eq

private def box36653_0_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram274_run0 0 0 5 8 (-64583784694398) false).map Grid.toRows)
private def box36653_0_gram274_left : Option (Grid 11) := box36653_0_gram274_leftRows.map Grid.ofRows
private theorem box36653_0_gram274_left_eq : splitChild? row36653Orientation.signs box36653_0_gram274_run0 0 0 5 8 (-64583784694398) false = box36653_0_gram274_left := by decide +kernel

private def box36653_0_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram274_run0 0 0 5 8 (-64583784694398) true).map Grid.toRows)
private def box36653_0_gram274_right : Option (Grid 11) := box36653_0_gram274_rightRows.map Grid.ofRows
private theorem box36653_0_gram274_right_eq : splitChild? row36653Orientation.signs box36653_0_gram274_run0 0 0 5 8 (-64583784694398) true = box36653_0_gram274_right := by decide +kernel

private def box36653_0_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram274_left.bind (run row36653Orientation.signs 8 0xa08353a8a3844380405154a1a285a1858250))).map Grid.toRows)
private def box36653_0_gram275_run0 : Option (Grid 11) := box36653_0_gram275_run0Rows.map Grid.ofRows
private theorem box36653_0_gram275_run0_eq : (box36653_0_gram274_left.bind (run row36653Orientation.signs 8 0xa08353a8a3844380405154a1a285a1858250)) = box36653_0_gram275_run0 := by decide +kernel

private def box36653_0_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram275_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_0_gram275_run8 : Option (Grid 11) := box36653_0_gram275_run8Rows.map Grid.ofRows
private theorem box36653_0_gram275_run8_eq : (box36653_0_gram275_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_0_gram275_run8 := by decide +kernel

private theorem box36653_0_gram275_run : box36653_0_gram274_left.bind (run row36653Orientation.signs 9 0xa08353a8a3844380405154a1a285a1858250) = box36653_0_gram275_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa08353a8a3844380405154a1a285a1858250 box36653_0_gram275_run0_eq (box36653_0_gram275_run8_eq)

private def box36653_0_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram275_run8 0 0 0 5 (155628454705762) false).map Grid.toRows)
private def box36653_0_gram275_left : Option (Grid 11) := box36653_0_gram275_leftRows.map Grid.ofRows
private theorem box36653_0_gram275_left_eq : splitChild? row36653Orientation.signs box36653_0_gram275_run8 0 0 0 5 (155628454705762) false = box36653_0_gram275_left := by decide +kernel

private def box36653_0_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram275_run8 0 0 0 5 (155628454705762) true).map Grid.toRows)
private def box36653_0_gram275_right : Option (Grid 11) := box36653_0_gram275_rightRows.map Grid.ofRows
private theorem box36653_0_gram275_right_eq : splitChild? row36653Orientation.signs box36653_0_gram275_run8 0 0 0 5 (155628454705762) true = box36653_0_gram275_right := by decide +kernel

private def box36653_0_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram275_left.bind (run row36653Orientation.signs 8 0xa083a342a04240514380421032104286a285546364536582a052408153803180825081502150))).map Grid.toRows)
private def box36653_0_gram276_run0 : Option (Grid 11) := box36653_0_gram276_run0Rows.map Grid.ofRows
private theorem box36653_0_gram276_run0_eq : (box36653_0_gram275_left.bind (run row36653Orientation.signs 8 0xa083a342a04240514380421032104286a285546364536582a052408153803180825081502150)) = box36653_0_gram276_run0 := by decide +kernel

private def box36653_0_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram276_run0.bind (run row36653Orientation.signs 8 0xa083a342a04240514380421032104286a28554636453))).map Grid.toRows)
private def box36653_0_gram276_run8 : Option (Grid 11) := box36653_0_gram276_run8Rows.map Grid.ofRows
private theorem box36653_0_gram276_run8_eq : (box36653_0_gram276_run0.bind (run row36653Orientation.signs 8 0xa083a342a04240514380421032104286a28554636453)) = box36653_0_gram276_run8 := by decide +kernel

private def box36653_0_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram276_run8.bind (run row36653Orientation.signs 3 0xa083a342a042))).map Grid.toRows)
private def box36653_0_gram276_run16 : Option (Grid 11) := box36653_0_gram276_run16Rows.map Grid.ofRows
private theorem box36653_0_gram276_run16_eq : (box36653_0_gram276_run8.bind (run row36653Orientation.signs 3 0xa083a342a042)) = box36653_0_gram276_run16 := by decide +kernel

private theorem box36653_0_gram276_run : box36653_0_gram275_left.bind (run row36653Orientation.signs 19 0xa083a342a04240514380421032104286a285546364536582a052408153803180825081502150) = box36653_0_gram276_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa083a342a04240514380421032104286a285546364536582a052408153803180825081502150 box36653_0_gram276_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa083a342a04240514380421032104286a28554636453 box36653_0_gram276_run8_eq (box36653_0_gram276_run16_eq))

def box36653_0_gram276 : Tree 11 := .close 19 0xa083a342a04240514380421032104286a285546364536582a052408153803180825081502150
private theorem box36653_0_gram276_checked : box36653_0_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram275_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram276_run (by decide +kernel)

private def box36653_0_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram275_right.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250))).map Grid.toRows)
private def box36653_0_gram277_run0 : Option (Grid 11) := box36653_0_gram277_run0Rows.map Grid.ofRows
private theorem box36653_0_gram277_run0_eq : (box36653_0_gram275_right.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250)) = box36653_0_gram277_run0 := by decide +kernel

private theorem box36653_0_gram277_run : box36653_0_gram275_right.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250) = box36653_0_gram277_run0 :=
  box36653_0_gram277_run0_eq

def box36653_0_gram277 : Tree 11 := .close 6 0xa083a340a085a052a2858250
private theorem box36653_0_gram277_checked : box36653_0_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram275_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram277_run (by decide +kernel)

def box36653_0_gram275 : Tree 11 := .split 9 0xa08353a8a3844380405154a1a285a1858250 0 5 (155628454705762) box36653_0_gram276 box36653_0_gram277
private theorem box36653_0_gram275_checked : box36653_0_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram274_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram275_run box36653_0_gram275_left_eq box36653_0_gram275_right_eq box36653_0_gram276_checked box36653_0_gram277_checked

private def box36653_0_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram274_right.bind (run row36653Orientation.signs 8 0x853053a8a340a384a0524380a2854081538082508150))).map Grid.toRows)
private def box36653_0_gram278_run0 : Option (Grid 11) := box36653_0_gram278_run0Rows.map Grid.ofRows
private theorem box36653_0_gram278_run0_eq : (box36653_0_gram274_right.bind (run row36653Orientation.signs 8 0x853053a8a340a384a0524380a2854081538082508150)) = box36653_0_gram278_run0 := by decide +kernel

private def box36653_0_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram278_run0.bind (run row36653Orientation.signs 3 0x853053a8a340))).map Grid.toRows)
private def box36653_0_gram278_run8 : Option (Grid 11) := box36653_0_gram278_run8Rows.map Grid.ofRows
private theorem box36653_0_gram278_run8_eq : (box36653_0_gram278_run0.bind (run row36653Orientation.signs 3 0x853053a8a340)) = box36653_0_gram278_run8 := by decide +kernel

private theorem box36653_0_gram278_run : box36653_0_gram274_right.bind (run row36653Orientation.signs 11 0x853053a8a340a384a0524380a2854081538082508150) = box36653_0_gram278_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a340a384a0524380a2854081538082508150 box36653_0_gram278_run0_eq (box36653_0_gram278_run8_eq)

def box36653_0_gram278 : Tree 11 := .close 11 0x853053a8a340a384a0524380a2854081538082508150
private theorem box36653_0_gram278_checked : box36653_0_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram274_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram278_run (by decide +kernel)

def box36653_0_gram274 : Tree 11 := .split 3 0x531031808150 5 8 (-64583784694398) box36653_0_gram275 box36653_0_gram278
private theorem box36653_0_gram274_checked : box36653_0_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram273_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram274_run box36653_0_gram274_left_eq box36653_0_gram274_right_eq box36653_0_gram275_checked box36653_0_gram278_checked

private def box36653_0_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram273_right.bind (run row36653Orientation.signs 8 0x105454634063605254a0436053406520541040a5a054a083406365436052543153a8a35465435431438053405320541053a8a38440514380541040833180))).map Grid.toRows)
private def box36653_0_gram279_run0 : Option (Grid 11) := box36653_0_gram279_run0Rows.map Grid.ofRows
private theorem box36653_0_gram279_run0_eq : (box36653_0_gram273_right.bind (run row36653Orientation.signs 8 0x105454634063605254a0436053406520541040a5a054a083406365436052543153a8a35465435431438053405320541053a8a38440514380541040833180)) = box36653_0_gram279_run0 := by decide +kernel

private def box36653_0_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram279_run0.bind (run row36653Orientation.signs 8 0x105454634063605254a0436053406520541040a5a054a083406365436052543153a8a35465435431438053405320))).map Grid.toRows)
private def box36653_0_gram279_run8 : Option (Grid 11) := box36653_0_gram279_run8Rows.map Grid.ofRows
private theorem box36653_0_gram279_run8_eq : (box36653_0_gram279_run0.bind (run row36653Orientation.signs 8 0x105454634063605254a0436053406520541040a5a054a083406365436052543153a8a35465435431438053405320)) = box36653_0_gram279_run8 := by decide +kernel

private def box36653_0_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram279_run8.bind (run row36653Orientation.signs 8 0x105454634063605254a0436053406520541040a5a054a083406365436052))).map Grid.toRows)
private def box36653_0_gram279_run16 : Option (Grid 11) := box36653_0_gram279_run16Rows.map Grid.ofRows
private theorem box36653_0_gram279_run16_eq : (box36653_0_gram279_run8.bind (run row36653Orientation.signs 8 0x105454634063605254a0436053406520541040a5a054a083406365436052)) = box36653_0_gram279_run16 := by decide +kernel

private def box36653_0_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram279_run16.bind (run row36653Orientation.signs 7 0x105454634063605254a043605340))).map Grid.toRows)
private def box36653_0_gram279_run24 : Option (Grid 11) := box36653_0_gram279_run24Rows.map Grid.ofRows
private theorem box36653_0_gram279_run24_eq : (box36653_0_gram279_run16.bind (run row36653Orientation.signs 7 0x105454634063605254a043605340)) = box36653_0_gram279_run24 := by decide +kernel

private theorem box36653_0_gram279_run : box36653_0_gram273_right.bind (run row36653Orientation.signs 31 0x105454634063605254a0436053406520541040a5a054a083406365436052543153a8a35465435431438053405320541053a8a38440514380541040833180) = box36653_0_gram279_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x105454634063605254a0436053406520541040a5a054a083406365436052543153a8a35465435431438053405320541053a8a38440514380541040833180 box36653_0_gram279_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x105454634063605254a0436053406520541040a5a054a083406365436052543153a8a35465435431438053405320 box36653_0_gram279_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x105454634063605254a0436053406520541040a5a054a083406365436052 box36653_0_gram279_run16_eq (box36653_0_gram279_run24_eq)))

def box36653_0_gram279 : Tree 11 := .close 31 0x105454634063605254a0436053406520541040a5a054a083406365436052543153a8a35465435431438053405320541053a8a38440514380541040833180
private theorem box36653_0_gram279_checked : box36653_0_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram273_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram279_run (by decide +kernel)

def box36653_0_gram273 : Tree 11 := .split 1 0x4051 0 8 (116609310415177) box36653_0_gram274 box36653_0_gram279
private theorem box36653_0_gram273_checked : box36653_0_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram272_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram273_run box36653_0_gram273_left_eq box36653_0_gram273_right_eq box36653_0_gram274_checked box36653_0_gram279_checked

private def box36653_0_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram272_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_0_gram280_run0 : Option (Grid 11) := box36653_0_gram280_run0Rows.map Grid.ofRows
private theorem box36653_0_gram280_run0_eq : (box36653_0_gram272_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_0_gram280_run0 := by decide +kernel

private theorem box36653_0_gram280_run : box36653_0_gram272_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_0_gram280_run0 :=
  box36653_0_gram280_run0_eq

private def box36653_0_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram280_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram280_left : Option (Grid 11) := box36653_0_gram280_leftRows.map Grid.ofRows
private theorem box36653_0_gram280_left_eq : splitChild? row36653Orientation.signs box36653_0_gram280_run0 0 0 0 8 (116609310415177) false = box36653_0_gram280_left := by decide +kernel

private def box36653_0_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram280_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram280_right : Option (Grid 11) := box36653_0_gram280_rightRows.map Grid.ofRows
private theorem box36653_0_gram280_right_eq : splitChild? row36653Orientation.signs box36653_0_gram280_run0 0 0 0 8 (116609310415177) true = box36653_0_gram280_right := by decide +kernel

private theorem box36653_0_gram281_run : box36653_0_gram280_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram280_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram280_left

private def box36653_0_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram280_left 0 0 5 8 (-64583784694398) false).map Grid.toRows)
private def box36653_0_gram281_left : Option (Grid 11) := box36653_0_gram281_leftRows.map Grid.ofRows
private theorem box36653_0_gram281_left_eq : splitChild? row36653Orientation.signs box36653_0_gram280_left 0 0 5 8 (-64583784694398) false = box36653_0_gram281_left := by decide +kernel

private def box36653_0_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram280_left 0 0 5 8 (-64583784694398) true).map Grid.toRows)
private def box36653_0_gram281_right : Option (Grid 11) := box36653_0_gram281_rightRows.map Grid.ofRows
private theorem box36653_0_gram281_right_eq : splitChild? row36653Orientation.signs box36653_0_gram280_left 0 0 5 8 (-64583784694398) true = box36653_0_gram281_right := by decide +kernel

private theorem box36653_0_gram282_run : box36653_0_gram281_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram281_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram281_left

private def box36653_0_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram281_left 0 0 0 5 (181641217566152) false).map Grid.toRows)
private def box36653_0_gram282_left : Option (Grid 11) := box36653_0_gram282_leftRows.map Grid.ofRows
private theorem box36653_0_gram282_left_eq : splitChild? row36653Orientation.signs box36653_0_gram281_left 0 0 0 5 (181641217566152) false = box36653_0_gram282_left := by decide +kernel

private def box36653_0_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram281_left 0 0 0 5 (181641217566152) true).map Grid.toRows)
private def box36653_0_gram282_right : Option (Grid 11) := box36653_0_gram282_rightRows.map Grid.ofRows
private theorem box36653_0_gram282_right_eq : splitChild? row36653Orientation.signs box36653_0_gram281_left 0 0 0 5 (181641217566152) true = box36653_0_gram282_right := by decide +kernel

private def box36653_0_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram282_left.bind (run row36653Orientation.signs 8 0x53a8a3844380531042104051318081502150))).map Grid.toRows)
private def box36653_0_gram283_run0 : Option (Grid 11) := box36653_0_gram283_run0Rows.map Grid.ofRows
private theorem box36653_0_gram283_run0_eq : (box36653_0_gram282_left.bind (run row36653Orientation.signs 8 0x53a8a3844380531042104051318081502150)) = box36653_0_gram283_run0 := by decide +kernel

private def box36653_0_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram283_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_0_gram283_run8 : Option (Grid 11) := box36653_0_gram283_run8Rows.map Grid.ofRows
private theorem box36653_0_gram283_run8_eq : (box36653_0_gram283_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_0_gram283_run8 := by decide +kernel

private theorem box36653_0_gram283_run : box36653_0_gram282_left.bind (run row36653Orientation.signs 9 0x53a8a3844380531042104051318081502150) = box36653_0_gram283_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3844380531042104051318081502150 box36653_0_gram283_run0_eq (box36653_0_gram283_run8_eq)

private def box36653_0_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram283_run8 0 0 0 8 (103602928984982) false).map Grid.toRows)
private def box36653_0_gram283_left : Option (Grid 11) := box36653_0_gram283_leftRows.map Grid.ofRows
private theorem box36653_0_gram283_left_eq : splitChild? row36653Orientation.signs box36653_0_gram283_run8 0 0 0 8 (103602928984982) false = box36653_0_gram283_left := by decide +kernel

private def box36653_0_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram283_run8 0 0 0 8 (103602928984982) true).map Grid.toRows)
private def box36653_0_gram283_right : Option (Grid 11) := box36653_0_gram283_rightRows.map Grid.ofRows
private theorem box36653_0_gram283_right_eq : splitChild? row36653Orientation.signs box36653_0_gram283_run8 0 0 0 8 (103602928984982) true = box36653_0_gram283_right := by decide +kernel

private def box36653_0_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram283_left.bind (run row36653Orientation.signs 8 0x425154314321548053a843a64286a6853285a384546364536582408153804380318082508150))).map Grid.toRows)
private def box36653_0_gram284_run0 : Option (Grid 11) := box36653_0_gram284_run0Rows.map Grid.ofRows
private theorem box36653_0_gram284_run0_eq : (box36653_0_gram283_left.bind (run row36653Orientation.signs 8 0x425154314321548053a843a64286a6853285a384546364536582408153804380318082508150)) = box36653_0_gram284_run0 := by decide +kernel

private def box36653_0_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram284_run0.bind (run row36653Orientation.signs 8 0x425154314321548053a843a64286a6853285a3845463))).map Grid.toRows)
private def box36653_0_gram284_run8 : Option (Grid 11) := box36653_0_gram284_run8Rows.map Grid.ofRows
private theorem box36653_0_gram284_run8_eq : (box36653_0_gram284_run0.bind (run row36653Orientation.signs 8 0x425154314321548053a843a64286a6853285a3845463)) = box36653_0_gram284_run8 := by decide +kernel

private def box36653_0_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram284_run8.bind (run row36653Orientation.signs 3 0x425154314321))).map Grid.toRows)
private def box36653_0_gram284_run16 : Option (Grid 11) := box36653_0_gram284_run16Rows.map Grid.ofRows
private theorem box36653_0_gram284_run16_eq : (box36653_0_gram284_run8.bind (run row36653Orientation.signs 3 0x425154314321)) = box36653_0_gram284_run16 := by decide +kernel

private theorem box36653_0_gram284_run : box36653_0_gram283_left.bind (run row36653Orientation.signs 19 0x425154314321548053a843a64286a6853285a384546364536582408153804380318082508150) = box36653_0_gram284_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x425154314321548053a843a64286a6853285a384546364536582408153804380318082508150 box36653_0_gram284_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x425154314321548053a843a64286a6853285a3845463 box36653_0_gram284_run8_eq (box36653_0_gram284_run16_eq))

def box36653_0_gram284 : Tree 11 := .close 19 0x425154314321548053a843a64286a6853285a384546364536582408153804380318082508150
private theorem box36653_0_gram284_checked : box36653_0_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram283_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram284_run (by decide +kernel)

private def box36653_0_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram283_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354543154805380438031808150))).map Grid.toRows)
private def box36653_0_gram285_run0 : Option (Grid 11) := box36653_0_gram285_run0Rows.map Grid.ofRows
private theorem box36653_0_gram285_run0_eq : (box36653_0_gram283_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354543154805380438031808150)) = box36653_0_gram285_run0 := by decide +kernel

private def box36653_0_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram285_run0.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_0_gram285_run8 : Option (Grid 11) := box36653_0_gram285_run8Rows.map Grid.ofRows
private theorem box36653_0_gram285_run8_eq : (box36653_0_gram285_run0.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_0_gram285_run8 := by decide +kernel

private theorem box36653_0_gram285_run : box36653_0_gram283_right.bind (run row36653Orientation.signs 10 0x8350853053a8a354543154805380438031808150) = box36653_0_gram285_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8350853053a8a354543154805380438031808150 box36653_0_gram285_run0_eq (box36653_0_gram285_run8_eq)

def box36653_0_gram285 : Tree 11 := .close 10 0x8350853053a8a354543154805380438031808150
private theorem box36653_0_gram285_checked : box36653_0_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram283_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram285_run (by decide +kernel)

def box36653_0_gram283 : Tree 11 := .split 9 0x53a8a3844380531042104051318081502150 0 8 (103602928984982) box36653_0_gram284 box36653_0_gram285
private theorem box36653_0_gram283_checked : box36653_0_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram282_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram283_run box36653_0_gram283_left_eq box36653_0_gram283_right_eq box36653_0_gram284_checked box36653_0_gram285_checked

private def box36653_0_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram282_right.bind (run row36653Orientation.signs 7 0x5320612042103210318081502150))).map Grid.toRows)
private def box36653_0_gram286_run0 : Option (Grid 11) := box36653_0_gram286_run0Rows.map Grid.ofRows
private theorem box36653_0_gram286_run0_eq : (box36653_0_gram282_right.bind (run row36653Orientation.signs 7 0x5320612042103210318081502150)) = box36653_0_gram286_run0 := by decide +kernel

private theorem box36653_0_gram286_run : box36653_0_gram282_right.bind (run row36653Orientation.signs 7 0x5320612042103210318081502150) = box36653_0_gram286_run0 :=
  box36653_0_gram286_run0_eq

private def box36653_0_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram286_run0 0 0 0 8 (103602928984982) false).map Grid.toRows)
private def box36653_0_gram286_left : Option (Grid 11) := box36653_0_gram286_leftRows.map Grid.ofRows
private theorem box36653_0_gram286_left_eq : splitChild? row36653Orientation.signs box36653_0_gram286_run0 0 0 0 8 (103602928984982) false = box36653_0_gram286_left := by decide +kernel

private def box36653_0_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram286_run0 0 0 0 8 (103602928984982) true).map Grid.toRows)
private def box36653_0_gram286_right : Option (Grid 11) := box36653_0_gram286_rightRows.map Grid.ofRows
private theorem box36653_0_gram286_right_eq : splitChild? row36653Orientation.signs box36653_0_gram286_run0 0 0 0 8 (103602928984982) true = box36653_0_gram286_right := by decide +kernel

private def box36653_0_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram286_left.bind (run row36653Orientation.signs 8 0x2186826565846184546364536153654365828241543142315480438053a84286a384648340814380318082508150))).map Grid.toRows)
private def box36653_0_gram287_run0 : Option (Grid 11) := box36653_0_gram287_run0Rows.map Grid.ofRows
private theorem box36653_0_gram287_run0_eq : (box36653_0_gram286_left.bind (run row36653Orientation.signs 8 0x2186826565846184546364536153654365828241543142315480438053a84286a384648340814380318082508150)) = box36653_0_gram287_run0 := by decide +kernel

private def box36653_0_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram287_run0.bind (run row36653Orientation.signs 8 0x2186826565846184546364536153654365828241543142315480438053a8))).map Grid.toRows)
private def box36653_0_gram287_run8 : Option (Grid 11) := box36653_0_gram287_run8Rows.map Grid.ofRows
private theorem box36653_0_gram287_run8_eq : (box36653_0_gram287_run0.bind (run row36653Orientation.signs 8 0x2186826565846184546364536153654365828241543142315480438053a8)) = box36653_0_gram287_run8 := by decide +kernel

private def box36653_0_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram287_run8.bind (run row36653Orientation.signs 7 0x2186826565846184546364536153))).map Grid.toRows)
private def box36653_0_gram287_run16 : Option (Grid 11) := box36653_0_gram287_run16Rows.map Grid.ofRows
private theorem box36653_0_gram287_run16_eq : (box36653_0_gram287_run8.bind (run row36653Orientation.signs 7 0x2186826565846184546364536153)) = box36653_0_gram287_run16 := by decide +kernel

private theorem box36653_0_gram287_run : box36653_0_gram286_left.bind (run row36653Orientation.signs 23 0x2186826565846184546364536153654365828241543142315480438053a84286a384648340814380318082508150) = box36653_0_gram287_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x2186826565846184546364536153654365828241543142315480438053a84286a384648340814380318082508150 box36653_0_gram287_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x2186826565846184546364536153654365828241543142315480438053a8 box36653_0_gram287_run8_eq (box36653_0_gram287_run16_eq))

def box36653_0_gram287 : Tree 11 := .close 23 0x2186826565846184546364536153654365828241543142315480438053a84286a384648340814380318082508150
private theorem box36653_0_gram287_checked : box36653_0_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram286_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram287_run (by decide +kernel)

private def box36653_0_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram286_right.bind (run row36653Orientation.signs 8 0x86528542425182416531543142314321538043805320321053a842866184a354645340515431548053804380318082508150))).map Grid.toRows)
private def box36653_0_gram288_run0 : Option (Grid 11) := box36653_0_gram288_run0Rows.map Grid.ofRows
private theorem box36653_0_gram288_run0_eq : (box36653_0_gram286_right.bind (run row36653Orientation.signs 8 0x86528542425182416531543142314321538043805320321053a842866184a354645340515431548053804380318082508150)) = box36653_0_gram288_run0 := by decide +kernel

private def box36653_0_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram288_run0.bind (run row36653Orientation.signs 8 0x86528542425182416531543142314321538043805320321053a842866184a3546453))).map Grid.toRows)
private def box36653_0_gram288_run8 : Option (Grid 11) := box36653_0_gram288_run8Rows.map Grid.ofRows
private theorem box36653_0_gram288_run8_eq : (box36653_0_gram288_run0.bind (run row36653Orientation.signs 8 0x86528542425182416531543142314321538043805320321053a842866184a3546453)) = box36653_0_gram288_run8 := by decide +kernel

private def box36653_0_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram288_run8.bind (run row36653Orientation.signs 8 0x865285424251824165315431423143215380))).map Grid.toRows)
private def box36653_0_gram288_run16 : Option (Grid 11) := box36653_0_gram288_run16Rows.map Grid.ofRows
private theorem box36653_0_gram288_run16_eq : (box36653_0_gram288_run8.bind (run row36653Orientation.signs 8 0x865285424251824165315431423143215380)) = box36653_0_gram288_run16 := by decide +kernel

private def box36653_0_gram288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram288_run16.bind (run row36653Orientation.signs 1 0x8652))).map Grid.toRows)
private def box36653_0_gram288_run24 : Option (Grid 11) := box36653_0_gram288_run24Rows.map Grid.ofRows
private theorem box36653_0_gram288_run24_eq : (box36653_0_gram288_run16.bind (run row36653Orientation.signs 1 0x8652)) = box36653_0_gram288_run24 := by decide +kernel

private theorem box36653_0_gram288_run : box36653_0_gram286_right.bind (run row36653Orientation.signs 25 0x86528542425182416531543142314321538043805320321053a842866184a354645340515431548053804380318082508150) = box36653_0_gram288_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x86528542425182416531543142314321538043805320321053a842866184a354645340515431548053804380318082508150 box36653_0_gram288_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x86528542425182416531543142314321538043805320321053a842866184a3546453 box36653_0_gram288_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x865285424251824165315431423143215380 box36653_0_gram288_run16_eq (box36653_0_gram288_run24_eq)))

def box36653_0_gram288 : Tree 11 := .close 25 0x86528542425182416531543142314321538043805320321053a842866184a354645340515431548053804380318082508150
private theorem box36653_0_gram288_checked : box36653_0_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram286_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram288_run (by decide +kernel)

def box36653_0_gram286 : Tree 11 := .split 7 0x5320612042103210318081502150 0 8 (103602928984982) box36653_0_gram287 box36653_0_gram288
private theorem box36653_0_gram286_checked : box36653_0_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram282_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram286_run box36653_0_gram286_left_eq box36653_0_gram286_right_eq box36653_0_gram287_checked box36653_0_gram288_checked

def box36653_0_gram282 : Tree 11 := .split 0 0x0 0 5 (181641217566152) box36653_0_gram283 box36653_0_gram286
private theorem box36653_0_gram282_checked : box36653_0_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram281_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram282_run box36653_0_gram282_left_eq box36653_0_gram282_right_eq box36653_0_gram283_checked box36653_0_gram286_checked

private def box36653_0_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram281_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405154a15310a18531808150))).map Grid.toRows)
private def box36653_0_gram289_run0 : Option (Grid 11) := box36653_0_gram289_run0Rows.map Grid.ofRows
private theorem box36653_0_gram289_run0_eq : (box36653_0_gram281_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405154a15310a18531808150)) = box36653_0_gram289_run0 := by decide +kernel

private def box36653_0_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram289_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_0_gram289_run8 : Option (Grid 11) := box36653_0_gram289_run8Rows.map Grid.ofRows
private theorem box36653_0_gram289_run8_eq : (box36653_0_gram289_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_0_gram289_run8 := by decide +kernel

private theorem box36653_0_gram289_run : box36653_0_gram281_right.bind (run row36653Orientation.signs 9 0x53a8a3844380405154a15310a18531808150) = box36653_0_gram289_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3844380405154a15310a18531808150 box36653_0_gram289_run0_eq (box36653_0_gram289_run8_eq)

private def box36653_0_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram289_run8 0 0 0 5 (181641217566152) false).map Grid.toRows)
private def box36653_0_gram289_left : Option (Grid 11) := box36653_0_gram289_leftRows.map Grid.ofRows
private theorem box36653_0_gram289_left_eq : splitChild? row36653Orientation.signs box36653_0_gram289_run8 0 0 0 5 (181641217566152) false = box36653_0_gram289_left := by decide +kernel

private def box36653_0_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram289_run8 0 0 0 5 (181641217566152) true).map Grid.toRows)
private def box36653_0_gram289_right : Option (Grid 11) := box36653_0_gram289_rightRows.map Grid.ofRows
private theorem box36653_0_gram289_right_eq : splitChild? row36653Orientation.signs box36653_0_gram289_run8 0 0 0 5 (181641217566152) true = box36653_0_gram289_right := by decide +kernel

private def box36653_0_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram289_left.bind (run row36653Orientation.signs 8 0x421040a64286a685a08364536582a052603240518241324142314380421032104286a285546364536582408153803180825081502150))).map Grid.toRows)
private def box36653_0_gram290_run0 : Option (Grid 11) := box36653_0_gram290_run0Rows.map Grid.ofRows
private theorem box36653_0_gram290_run0_eq : (box36653_0_gram289_left.bind (run row36653Orientation.signs 8 0x421040a64286a685a08364536582a052603240518241324142314380421032104286a285546364536582408153803180825081502150)) = box36653_0_gram290_run0 := by decide +kernel

private def box36653_0_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram290_run0.bind (run row36653Orientation.signs 8 0x421040a64286a685a08364536582a052603240518241324142314380421032104286a2855463))).map Grid.toRows)
private def box36653_0_gram290_run8 : Option (Grid 11) := box36653_0_gram290_run8Rows.map Grid.ofRows
private theorem box36653_0_gram290_run8_eq : (box36653_0_gram290_run0.bind (run row36653Orientation.signs 8 0x421040a64286a685a08364536582a052603240518241324142314380421032104286a2855463)) = box36653_0_gram290_run8 := by decide +kernel

private def box36653_0_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram290_run8.bind (run row36653Orientation.signs 8 0x421040a64286a685a08364536582a052603240518241))).map Grid.toRows)
private def box36653_0_gram290_run16 : Option (Grid 11) := box36653_0_gram290_run16Rows.map Grid.ofRows
private theorem box36653_0_gram290_run16_eq : (box36653_0_gram290_run8.bind (run row36653Orientation.signs 8 0x421040a64286a685a08364536582a052603240518241)) = box36653_0_gram290_run16 := by decide +kernel

private def box36653_0_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram290_run16.bind (run row36653Orientation.signs 3 0x421040a64286))).map Grid.toRows)
private def box36653_0_gram290_run24 : Option (Grid 11) := box36653_0_gram290_run24Rows.map Grid.ofRows
private theorem box36653_0_gram290_run24_eq : (box36653_0_gram290_run16.bind (run row36653Orientation.signs 3 0x421040a64286)) = box36653_0_gram290_run24 := by decide +kernel

private theorem box36653_0_gram290_run : box36653_0_gram289_left.bind (run row36653Orientation.signs 27 0x421040a64286a685a08364536582a052603240518241324142314380421032104286a285546364536582408153803180825081502150) = box36653_0_gram290_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x421040a64286a685a08364536582a052603240518241324142314380421032104286a285546364536582408153803180825081502150 box36653_0_gram290_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x421040a64286a685a08364536582a052603240518241324142314380421032104286a2855463 box36653_0_gram290_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x421040a64286a685a08364536582a052603240518241 box36653_0_gram290_run16_eq (box36653_0_gram290_run24_eq)))

def box36653_0_gram290 : Tree 11 := .close 27 0x421040a64286a685a08364536582a052603240518241324142314380421032104286a285546364536582408153803180825081502150
private theorem box36653_0_gram290_checked : box36653_0_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram289_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram290_run (by decide +kernel)

private def box36653_0_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram289_right.bind (run row36653Orientation.signs 8 0x40834382326140518241428661845463645361536582824142313260612053a84286a3846483603254a1438042103210a185408153803180825081502150))).map Grid.toRows)
private def box36653_0_gram291_run0 : Option (Grid 11) := box36653_0_gram291_run0Rows.map Grid.ofRows
private theorem box36653_0_gram291_run0_eq : (box36653_0_gram289_right.bind (run row36653Orientation.signs 8 0x40834382326140518241428661845463645361536582824142313260612053a84286a3846483603254a1438042103210a185408153803180825081502150)) = box36653_0_gram291_run0 := by decide +kernel

private def box36653_0_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram291_run0.bind (run row36653Orientation.signs 8 0x40834382326140518241428661845463645361536582824142313260612053a84286a3846483603254a143804210))).map Grid.toRows)
private def box36653_0_gram291_run8 : Option (Grid 11) := box36653_0_gram291_run8Rows.map Grid.ofRows
private theorem box36653_0_gram291_run8_eq : (box36653_0_gram291_run0.bind (run row36653Orientation.signs 8 0x40834382326140518241428661845463645361536582824142313260612053a84286a3846483603254a143804210)) = box36653_0_gram291_run8 := by decide +kernel

private def box36653_0_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram291_run8.bind (run row36653Orientation.signs 8 0x408343823261405182414286618454636453615365828241423132606120))).map Grid.toRows)
private def box36653_0_gram291_run16 : Option (Grid 11) := box36653_0_gram291_run16Rows.map Grid.ofRows
private theorem box36653_0_gram291_run16_eq : (box36653_0_gram291_run8.bind (run row36653Orientation.signs 8 0x408343823261405182414286618454636453615365828241423132606120)) = box36653_0_gram291_run16 := by decide +kernel

private def box36653_0_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram291_run16.bind (run row36653Orientation.signs 7 0x4083438232614051824142866184))).map Grid.toRows)
private def box36653_0_gram291_run24 : Option (Grid 11) := box36653_0_gram291_run24Rows.map Grid.ofRows
private theorem box36653_0_gram291_run24_eq : (box36653_0_gram291_run16.bind (run row36653Orientation.signs 7 0x4083438232614051824142866184)) = box36653_0_gram291_run24 := by decide +kernel

private theorem box36653_0_gram291_run : box36653_0_gram289_right.bind (run row36653Orientation.signs 31 0x40834382326140518241428661845463645361536582824142313260612053a84286a3846483603254a1438042103210a185408153803180825081502150) = box36653_0_gram291_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x40834382326140518241428661845463645361536582824142313260612053a84286a3846483603254a1438042103210a185408153803180825081502150 box36653_0_gram291_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x40834382326140518241428661845463645361536582824142313260612053a84286a3846483603254a143804210 box36653_0_gram291_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x408343823261405182414286618454636453615365828241423132606120 box36653_0_gram291_run16_eq (box36653_0_gram291_run24_eq)))

def box36653_0_gram291 : Tree 11 := .close 31 0x40834382326140518241428661845463645361536582824142313260612053a84286a3846483603254a1438042103210a185408153803180825081502150
private theorem box36653_0_gram291_checked : box36653_0_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram289_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram291_run (by decide +kernel)

def box36653_0_gram289 : Tree 11 := .split 9 0x53a8a3844380405154a15310a18531808150 0 5 (181641217566152) box36653_0_gram290 box36653_0_gram291
private theorem box36653_0_gram289_checked : box36653_0_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram281_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram289_run box36653_0_gram289_left_eq box36653_0_gram289_right_eq box36653_0_gram290_checked box36653_0_gram291_checked

def box36653_0_gram281 : Tree 11 := .split 0 0x0 5 8 (-64583784694398) box36653_0_gram282 box36653_0_gram289
private theorem box36653_0_gram281_checked : box36653_0_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram280_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram281_run box36653_0_gram281_left_eq box36653_0_gram281_right_eq box36653_0_gram282_checked box36653_0_gram289_checked

private def box36653_0_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram280_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240514380652054104063654360525431438053a8a3546543405154314380532053a8a384405143805410321040833180))).map Grid.toRows)
private def box36653_0_gram292_run0 : Option (Grid 11) := box36653_0_gram292_run0Rows.map Grid.ofRows
private theorem box36653_0_gram292_run0_eq : (box36653_0_gram280_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240514380652054104063654360525431438053a8a3546543405154314380532053a8a384405143805410321040833180)) = box36653_0_gram292_run0 := by decide +kernel

private def box36653_0_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram292_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240514380652054104063654360525431438053a8a35465434051543143805320))).map Grid.toRows)
private def box36653_0_gram292_run8 : Option (Grid 11) := box36653_0_gram292_run8Rows.map Grid.ofRows
private theorem box36653_0_gram292_run8_eq : (box36653_0_gram292_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240514380652054104063654360525431438053a8a35465434051543143805320)) = box36653_0_gram292_run8 := by decide +kernel

private def box36653_0_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram292_run8.bind (run row36653Orientation.signs 8 0x4086608440636453605240514380652054104063654360525431))).map Grid.toRows)
private def box36653_0_gram292_run16 : Option (Grid 11) := box36653_0_gram292_run16Rows.map Grid.ofRows
private theorem box36653_0_gram292_run16_eq : (box36653_0_gram292_run8.bind (run row36653Orientation.signs 8 0x4086608440636453605240514380652054104063654360525431)) = box36653_0_gram292_run16 := by decide +kernel

private def box36653_0_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram292_run16.bind (run row36653Orientation.signs 5 0x40866084406364536052))).map Grid.toRows)
private def box36653_0_gram292_run24 : Option (Grid 11) := box36653_0_gram292_run24Rows.map Grid.ofRows
private theorem box36653_0_gram292_run24_eq : (box36653_0_gram292_run16.bind (run row36653Orientation.signs 5 0x40866084406364536052)) = box36653_0_gram292_run24 := by decide +kernel

private theorem box36653_0_gram292_run : box36653_0_gram280_right.bind (run row36653Orientation.signs 29 0x4086608440636453605240514380652054104063654360525431438053a8a3546543405154314380532053a8a384405143805410321040833180) = box36653_0_gram292_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x4086608440636453605240514380652054104063654360525431438053a8a3546543405154314380532053a8a384405143805410321040833180 box36653_0_gram292_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x4086608440636453605240514380652054104063654360525431438053a8a35465434051543143805320 box36653_0_gram292_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x4086608440636453605240514380652054104063654360525431 box36653_0_gram292_run16_eq (box36653_0_gram292_run24_eq)))

def box36653_0_gram292 : Tree 11 := .close 29 0x4086608440636453605240514380652054104063654360525431438053a8a3546543405154314380532053a8a384405143805410321040833180
private theorem box36653_0_gram292_checked : box36653_0_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram280_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram292_run (by decide +kernel)

def box36653_0_gram280 : Tree 11 := .split 1 0x2150 0 8 (116609310415177) box36653_0_gram281 box36653_0_gram292
private theorem box36653_0_gram280_checked : box36653_0_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram272_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram280_run box36653_0_gram280_left_eq box36653_0_gram280_right_eq box36653_0_gram281_checked box36653_0_gram292_checked

def box36653_0_gram272 : Tree 11 := .split 0 0x0 0 5 (168634836135957) box36653_0_gram273 box36653_0_gram280
private theorem box36653_0_gram272_checked : box36653_0_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram271_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram272_run box36653_0_gram272_left_eq box36653_0_gram272_right_eq box36653_0_gram273_checked box36653_0_gram280_checked

private def box36653_0_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram271_right.bind (run row36653Orientation.signs 5 0xa38443808140405154a8))).map Grid.toRows)
private def box36653_0_gram293_run0 : Option (Grid 11) := box36653_0_gram293_run0Rows.map Grid.ofRows
private theorem box36653_0_gram293_run0_eq : (box36653_0_gram271_right.bind (run row36653Orientation.signs 5 0xa38443808140405154a8)) = box36653_0_gram293_run0 := by decide +kernel

private theorem box36653_0_gram293_run : box36653_0_gram271_right.bind (run row36653Orientation.signs 5 0xa38443808140405154a8) = box36653_0_gram293_run0 :=
  box36653_0_gram293_run0_eq

private def box36653_0_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram293_run0 0 0 0 5 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram293_left : Option (Grid 11) := box36653_0_gram293_leftRows.map Grid.ofRows
private theorem box36653_0_gram293_left_eq : splitChild? row36653Orientation.signs box36653_0_gram293_run0 0 0 0 5 (168634836135957) false = box36653_0_gram293_left := by decide +kernel

private def box36653_0_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram293_run0 0 0 0 5 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram293_right : Option (Grid 11) := box36653_0_gram293_rightRows.map Grid.ofRows
private theorem box36653_0_gram293_right_eq : splitChild? row36653Orientation.signs box36653_0_gram293_run0 0 0 0 5 (168634836135957) true = box36653_0_gram293_right := by decide +kernel

private def box36653_0_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram293_left.bind (run row36653Orientation.signs 8 0x60323261632132403140612042104286618460436052405164a054a043806520a08360436052405154a0a3406520a083604360524051a3406520a0836043a052605254a14380a285a1854051825081502150))).map Grid.toRows)
private def box36653_0_gram294_run0 : Option (Grid 11) := box36653_0_gram294_run0Rows.map Grid.ofRows
private theorem box36653_0_gram294_run0_eq : (box36653_0_gram293_left.bind (run row36653Orientation.signs 8 0x60323261632132403140612042104286618460436052405164a054a043806520a08360436052405154a0a3406520a083604360524051a3406520a0836043a052605254a14380a285a1854051825081502150)) = box36653_0_gram294_run0 := by decide +kernel

private def box36653_0_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram294_run0.bind (run row36653Orientation.signs 8 0x60323261632132403140612042104286618460436052405164a054a043806520a08360436052405154a0a3406520a083604360524051a3406520a0836043a0526052))).map Grid.toRows)
private def box36653_0_gram294_run8 : Option (Grid 11) := box36653_0_gram294_run8Rows.map Grid.ofRows
private theorem box36653_0_gram294_run8_eq : (box36653_0_gram294_run0.bind (run row36653Orientation.signs 8 0x60323261632132403140612042104286618460436052405164a054a043806520a08360436052405154a0a3406520a083604360524051a3406520a0836043a0526052)) = box36653_0_gram294_run8 := by decide +kernel

private def box36653_0_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram294_run8.bind (run row36653Orientation.signs 8 0x60323261632132403140612042104286618460436052405164a054a043806520a08360436052405154a0a3406520a0836043))).map Grid.toRows)
private def box36653_0_gram294_run16 : Option (Grid 11) := box36653_0_gram294_run16Rows.map Grid.ofRows
private theorem box36653_0_gram294_run16_eq : (box36653_0_gram294_run8.bind (run row36653Orientation.signs 8 0x60323261632132403140612042104286618460436052405164a054a043806520a08360436052405154a0a3406520a0836043)) = box36653_0_gram294_run16 := by decide +kernel

private def box36653_0_gram294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram294_run16.bind (run row36653Orientation.signs 8 0x60323261632132403140612042104286618460436052405164a054a043806520a083))).map Grid.toRows)
private def box36653_0_gram294_run24 : Option (Grid 11) := box36653_0_gram294_run24Rows.map Grid.ofRows
private theorem box36653_0_gram294_run24_eq : (box36653_0_gram294_run16.bind (run row36653Orientation.signs 8 0x60323261632132403140612042104286618460436052405164a054a043806520a083)) = box36653_0_gram294_run24 := by decide +kernel

private def box36653_0_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram294_run24.bind (run row36653Orientation.signs 8 0x603232616321324031406120421042866184))).map Grid.toRows)
private def box36653_0_gram294_run32 : Option (Grid 11) := box36653_0_gram294_run32Rows.map Grid.ofRows
private theorem box36653_0_gram294_run32_eq : (box36653_0_gram294_run24.bind (run row36653Orientation.signs 8 0x603232616321324031406120421042866184)) = box36653_0_gram294_run32 := by decide +kernel

private def box36653_0_gram294_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram294_run32.bind (run row36653Orientation.signs 1 0x6032))).map Grid.toRows)
private def box36653_0_gram294_run40 : Option (Grid 11) := box36653_0_gram294_run40Rows.map Grid.ofRows
private theorem box36653_0_gram294_run40_eq : (box36653_0_gram294_run32.bind (run row36653Orientation.signs 1 0x6032)) = box36653_0_gram294_run40 := by decide +kernel

private theorem box36653_0_gram294_run : box36653_0_gram293_left.bind (run row36653Orientation.signs 41 0x60323261632132403140612042104286618460436052405164a054a043806520a08360436052405154a0a3406520a083604360524051a3406520a0836043a052605254a14380a285a1854051825081502150) = box36653_0_gram294_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x60323261632132403140612042104286618460436052405164a054a043806520a08360436052405154a0a3406520a083604360524051a3406520a0836043a052605254a14380a285a1854051825081502150 box36653_0_gram294_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x60323261632132403140612042104286618460436052405164a054a043806520a08360436052405154a0a3406520a083604360524051a3406520a0836043a0526052 box36653_0_gram294_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x60323261632132403140612042104286618460436052405164a054a043806520a08360436052405154a0a3406520a0836043 box36653_0_gram294_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x60323261632132403140612042104286618460436052405164a054a043806520a083 box36653_0_gram294_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x603232616321324031406120421042866184 box36653_0_gram294_run32_eq (box36653_0_gram294_run40_eq)))))

def box36653_0_gram294 : Tree 11 := .close 41 0x60323261632132403140612042104286618460436052405164a054a043806520a08360436052405154a0a3406520a083604360524051a3406520a0836043a052605254a14380a285a1854051825081502150
private theorem box36653_0_gram294_checked : box36653_0_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram293_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram294_run (by decide +kernel)

private def box36653_0_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram293_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_0_gram295_run0 : Option (Grid 11) := box36653_0_gram295_run0Rows.map Grid.ofRows
private theorem box36653_0_gram295_run0_eq : (box36653_0_gram293_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_0_gram295_run0 := by decide +kernel

private theorem box36653_0_gram295_run : box36653_0_gram293_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_0_gram295_run0 :=
  box36653_0_gram295_run0_eq

private def box36653_0_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram295_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram295_left : Option (Grid 11) := box36653_0_gram295_leftRows.map Grid.ofRows
private theorem box36653_0_gram295_left_eq : splitChild? row36653Orientation.signs box36653_0_gram295_run0 0 0 0 8 (116609310415177) false = box36653_0_gram295_left := by decide +kernel

private def box36653_0_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram295_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram295_right : Option (Grid 11) := box36653_0_gram295_rightRows.map Grid.ofRows
private theorem box36653_0_gram295_right_eq : splitChild? row36653Orientation.signs box36653_0_gram295_run0 0 0 0 8 (116609310415177) true = box36653_0_gram295_right := by decide +kernel

private def box36653_0_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram295_left.bind (run row36653Orientation.signs 8 0x432131603240432042104286406382536032326164316120618460526431538032606520612053106184648360434380318082508150))).map Grid.toRows)
private def box36653_0_gram296_run0 : Option (Grid 11) := box36653_0_gram296_run0Rows.map Grid.ofRows
private theorem box36653_0_gram296_run0_eq : (box36653_0_gram295_left.bind (run row36653Orientation.signs 8 0x432131603240432042104286406382536032326164316120618460526431538032606520612053106184648360434380318082508150)) = box36653_0_gram296_run0 := by decide +kernel

private def box36653_0_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram296_run0.bind (run row36653Orientation.signs 8 0x4321316032404320421042864063825360323261643161206184605264315380326065206120))).map Grid.toRows)
private def box36653_0_gram296_run8 : Option (Grid 11) := box36653_0_gram296_run8Rows.map Grid.ofRows
private theorem box36653_0_gram296_run8_eq : (box36653_0_gram296_run0.bind (run row36653Orientation.signs 8 0x4321316032404320421042864063825360323261643161206184605264315380326065206120)) = box36653_0_gram296_run8 := by decide +kernel

private def box36653_0_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram296_run8.bind (run row36653Orientation.signs 8 0x43213160324043204210428640638253603232616431))).map Grid.toRows)
private def box36653_0_gram296_run16 : Option (Grid 11) := box36653_0_gram296_run16Rows.map Grid.ofRows
private theorem box36653_0_gram296_run16_eq : (box36653_0_gram296_run8.bind (run row36653Orientation.signs 8 0x43213160324043204210428640638253603232616431)) = box36653_0_gram296_run16 := by decide +kernel

private def box36653_0_gram296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram296_run16.bind (run row36653Orientation.signs 3 0x432131603240))).map Grid.toRows)
private def box36653_0_gram296_run24 : Option (Grid 11) := box36653_0_gram296_run24Rows.map Grid.ofRows
private theorem box36653_0_gram296_run24_eq : (box36653_0_gram296_run16.bind (run row36653Orientation.signs 3 0x432131603240)) = box36653_0_gram296_run24 := by decide +kernel

private theorem box36653_0_gram296_run : box36653_0_gram295_left.bind (run row36653Orientation.signs 27 0x432131603240432042104286406382536032326164316120618460526431538032606520612053106184648360434380318082508150) = box36653_0_gram296_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x432131603240432042104286406382536032326164316120618460526431538032606520612053106184648360434380318082508150 box36653_0_gram296_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x4321316032404320421042864063825360323261643161206184605264315380326065206120 box36653_0_gram296_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x43213160324043204210428640638253603232616431 box36653_0_gram296_run16_eq (box36653_0_gram296_run24_eq)))

def box36653_0_gram296 : Tree 11 := .close 27 0x432131603240432042104286406382536032326164316120618460526431538032606520612053106184648360434380318082508150
private theorem box36653_0_gram296_checked : box36653_0_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram295_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram296_run (by decide +kernel)

private def box36653_0_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram295_right.bind (run row36653Orientation.signs 8 0x632060433261405143806120541061846483608340836043438031808150))).map Grid.toRows)
private def box36653_0_gram297_run0 : Option (Grid 11) := box36653_0_gram297_run0Rows.map Grid.ofRows
private theorem box36653_0_gram297_run0_eq : (box36653_0_gram295_right.bind (run row36653Orientation.signs 8 0x632060433261405143806120541061846483608340836043438031808150)) = box36653_0_gram297_run0 := by decide +kernel

private def box36653_0_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram297_run0.bind (run row36653Orientation.signs 7 0x6320604332614051438061205410))).map Grid.toRows)
private def box36653_0_gram297_run8 : Option (Grid 11) := box36653_0_gram297_run8Rows.map Grid.ofRows
private theorem box36653_0_gram297_run8_eq : (box36653_0_gram297_run0.bind (run row36653Orientation.signs 7 0x6320604332614051438061205410)) = box36653_0_gram297_run8 := by decide +kernel

private theorem box36653_0_gram297_run : box36653_0_gram295_right.bind (run row36653Orientation.signs 15 0x632060433261405143806120541061846483608340836043438031808150) = box36653_0_gram297_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x632060433261405143806120541061846483608340836043438031808150 box36653_0_gram297_run0_eq (box36653_0_gram297_run8_eq)

def box36653_0_gram297 : Tree 11 := .close 15 0x632060433261405143806120541061846483608340836043438031808150
private theorem box36653_0_gram297_checked : box36653_0_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram295_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram297_run (by decide +kernel)

def box36653_0_gram295 : Tree 11 := .split 1 0x2150 0 8 (116609310415177) box36653_0_gram296 box36653_0_gram297
private theorem box36653_0_gram295_checked : box36653_0_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram293_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram295_run box36653_0_gram295_left_eq box36653_0_gram295_right_eq box36653_0_gram296_checked box36653_0_gram297_checked

def box36653_0_gram293 : Tree 11 := .split 5 0xa38443808140405154a8 0 5 (168634836135957) box36653_0_gram294 box36653_0_gram295
private theorem box36653_0_gram293_checked : box36653_0_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram271_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram293_run box36653_0_gram293_left_eq box36653_0_gram293_right_eq box36653_0_gram294_checked box36653_0_gram295_checked

def box36653_0_gram271 : Tree 11 := .split 1 0x3180 5 8 (-38571021834008) box36653_0_gram272 box36653_0_gram293
private theorem box36653_0_gram271_checked : box36653_0_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram270_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram271_run box36653_0_gram271_left_eq box36653_0_gram271_right_eq box36653_0_gram272_checked box36653_0_gram293_checked

private def box36653_0_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram270_right.bind (run row36653Orientation.signs 8 0xa384405143805410408340514380541040834051438054106083408331808130))).map Grid.toRows)
private def box36653_0_gram298_run0 : Option (Grid 11) := box36653_0_gram298_run0Rows.map Grid.ofRows
private theorem box36653_0_gram298_run0_eq : (box36653_0_gram270_right.bind (run row36653Orientation.signs 8 0xa384405143805410408340514380541040834051438054106083408331808130)) = box36653_0_gram298_run0 := by decide +kernel

private def box36653_0_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram298_run0.bind (run row36653Orientation.signs 8 0xa3844051438054104083405143805410))).map Grid.toRows)
private def box36653_0_gram298_run8 : Option (Grid 11) := box36653_0_gram298_run8Rows.map Grid.ofRows
private theorem box36653_0_gram298_run8_eq : (box36653_0_gram298_run0.bind (run row36653Orientation.signs 8 0xa3844051438054104083405143805410)) = box36653_0_gram298_run8 := by decide +kernel

private theorem box36653_0_gram298_run : box36653_0_gram270_right.bind (run row36653Orientation.signs 16 0xa384405143805410408340514380541040834051438054106083408331808130) = box36653_0_gram298_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa384405143805410408340514380541040834051438054106083408331808130 box36653_0_gram298_run0_eq (box36653_0_gram298_run8_eq)

private def box36653_0_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram298_run8 0 0 5 8 (-38571021834008) false).map Grid.toRows)
private def box36653_0_gram298_left : Option (Grid 11) := box36653_0_gram298_leftRows.map Grid.ofRows
private theorem box36653_0_gram298_left_eq : splitChild? row36653Orientation.signs box36653_0_gram298_run8 0 0 5 8 (-38571021834008) false = box36653_0_gram298_left := by decide +kernel

private def box36653_0_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram298_run8 0 0 5 8 (-38571021834008) true).map Grid.toRows)
private def box36653_0_gram298_right : Option (Grid 11) := box36653_0_gram298_rightRows.map Grid.ofRows
private theorem box36653_0_gram298_right_eq : splitChild? row36653Orientation.signs box36653_0_gram298_run8 0 0 5 8 (-38571021834008) true = box36653_0_gram298_right := by decide +kernel

private def box36653_0_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram298_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_0_gram299_run0 : Option (Grid 11) := box36653_0_gram299_run0Rows.map Grid.ofRows
private theorem box36653_0_gram299_run0_eq : (box36653_0_gram298_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_0_gram299_run0 := by decide +kernel

private theorem box36653_0_gram299_run : box36653_0_gram298_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_0_gram299_run0 :=
  box36653_0_gram299_run0_eq

private def box36653_0_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram299_run0 0 0 0 5 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram299_left : Option (Grid 11) := box36653_0_gram299_leftRows.map Grid.ofRows
private theorem box36653_0_gram299_left_eq : splitChild? row36653Orientation.signs box36653_0_gram299_run0 0 0 0 5 (168634836135957) false = box36653_0_gram299_left := by decide +kernel

private def box36653_0_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram299_run0 0 0 0 5 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram299_right : Option (Grid 11) := box36653_0_gram299_rightRows.map Grid.ofRows
private theorem box36653_0_gram299_right_eq : splitChild? row36653Orientation.signs box36653_0_gram299_run0 0 0 0 5 (168634836135957) true = box36653_0_gram299_right := by decide +kernel

private def box36653_0_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram299_left.bind (run row36653Orientation.signs 8 0x54315460436031606520612040636052405143806520541065846184406364536543605253a8a3546543534054105310))).map Grid.toRows)
private def box36653_0_gram300_run0 : Option (Grid 11) := box36653_0_gram300_run0Rows.map Grid.ofRows
private theorem box36653_0_gram300_run0_eq : (box36653_0_gram299_left.bind (run row36653Orientation.signs 8 0x54315460436031606520612040636052405143806520541065846184406364536543605253a8a3546543534054105310)) = box36653_0_gram300_run0 := by decide +kernel

private def box36653_0_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram300_run0.bind (run row36653Orientation.signs 8 0x5431546043603160652061204063605240514380652054106584618440636453))).map Grid.toRows)
private def box36653_0_gram300_run8 : Option (Grid 11) := box36653_0_gram300_run8Rows.map Grid.ofRows
private theorem box36653_0_gram300_run8_eq : (box36653_0_gram300_run0.bind (run row36653Orientation.signs 8 0x5431546043603160652061204063605240514380652054106584618440636453)) = box36653_0_gram300_run8 := by decide +kernel

private def box36653_0_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram300_run8.bind (run row36653Orientation.signs 8 0x54315460436031606520612040636052))).map Grid.toRows)
private def box36653_0_gram300_run16 : Option (Grid 11) := box36653_0_gram300_run16Rows.map Grid.ofRows
private theorem box36653_0_gram300_run16_eq : (box36653_0_gram300_run8.bind (run row36653Orientation.signs 8 0x54315460436031606520612040636052)) = box36653_0_gram300_run16 := by decide +kernel

private theorem box36653_0_gram300_run : box36653_0_gram299_left.bind (run row36653Orientation.signs 24 0x54315460436031606520612040636052405143806520541065846184406364536543605253a8a3546543534054105310) = box36653_0_gram300_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x54315460436031606520612040636052405143806520541065846184406364536543605253a8a3546543534054105310 box36653_0_gram300_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5431546043603160652061204063605240514380652054106584618440636453 box36653_0_gram300_run8_eq (box36653_0_gram300_run16_eq))

def box36653_0_gram300 : Tree 11 := .close 24 0x54315460436031606520612040636052405143806520541065846184406364536543605253a8a3546543534054105310
private theorem box36653_0_gram300_checked : box36653_0_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram299_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram300_run (by decide +kernel)

private def box36653_0_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram299_right.bind (run row36653Orientation.signs 8 0x61506140643065204063506260524051438065205410658461844083645360524051438053408140541053a8a354654340515340652054105310))).map Grid.toRows)
private def box36653_0_gram301_run0 : Option (Grid 11) := box36653_0_gram301_run0Rows.map Grid.ofRows
private theorem box36653_0_gram301_run0_eq : (box36653_0_gram299_right.bind (run row36653Orientation.signs 8 0x61506140643065204063506260524051438065205410658461844083645360524051438053408140541053a8a354654340515340652054105310)) = box36653_0_gram301_run0 := by decide +kernel

private def box36653_0_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram301_run0.bind (run row36653Orientation.signs 8 0x615061406430652040635062605240514380652054106584618440836453605240514380534081405410))).map Grid.toRows)
private def box36653_0_gram301_run8 : Option (Grid 11) := box36653_0_gram301_run8Rows.map Grid.ofRows
private theorem box36653_0_gram301_run8_eq : (box36653_0_gram301_run0.bind (run row36653Orientation.signs 8 0x615061406430652040635062605240514380652054106584618440836453605240514380534081405410)) = box36653_0_gram301_run8 := by decide +kernel

private def box36653_0_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram301_run8.bind (run row36653Orientation.signs 8 0x6150614064306520406350626052405143806520541065846184))).map Grid.toRows)
private def box36653_0_gram301_run16 : Option (Grid 11) := box36653_0_gram301_run16Rows.map Grid.ofRows
private theorem box36653_0_gram301_run16_eq : (box36653_0_gram301_run8.bind (run row36653Orientation.signs 8 0x6150614064306520406350626052405143806520541065846184)) = box36653_0_gram301_run16 := by decide +kernel

private def box36653_0_gram301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram301_run16.bind (run row36653Orientation.signs 5 0x61506140643065204063))).map Grid.toRows)
private def box36653_0_gram301_run24 : Option (Grid 11) := box36653_0_gram301_run24Rows.map Grid.ofRows
private theorem box36653_0_gram301_run24_eq : (box36653_0_gram301_run16.bind (run row36653Orientation.signs 5 0x61506140643065204063)) = box36653_0_gram301_run24 := by decide +kernel

private theorem box36653_0_gram301_run : box36653_0_gram299_right.bind (run row36653Orientation.signs 29 0x61506140643065204063506260524051438065205410658461844083645360524051438053408140541053a8a354654340515340652054105310) = box36653_0_gram301_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x61506140643065204063506260524051438065205410658461844083645360524051438053408140541053a8a354654340515340652054105310 box36653_0_gram301_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x615061406430652040635062605240514380652054106584618440836453605240514380534081405410 box36653_0_gram301_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x6150614064306520406350626052405143806520541065846184 box36653_0_gram301_run16_eq (box36653_0_gram301_run24_eq)))

def box36653_0_gram301 : Tree 11 := .close 29 0x61506140643065204063506260524051438065205410658461844083645360524051438053408140541053a8a354654340515340652054105310
private theorem box36653_0_gram301_checked : box36653_0_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram299_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram301_run (by decide +kernel)

def box36653_0_gram299 : Tree 11 := .split 1 0x53a8 0 5 (168634836135957) box36653_0_gram300 box36653_0_gram301
private theorem box36653_0_gram299_checked : box36653_0_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram298_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram299_run box36653_0_gram299_left_eq box36653_0_gram299_right_eq box36653_0_gram300_checked box36653_0_gram301_checked

private def box36653_0_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram298_right.bind (run row36653Orientation.signs 8 0x2065658460545463645365436043438053406520541060434051504154a8))).map Grid.toRows)
private def box36653_0_gram302_run0 : Option (Grid 11) := box36653_0_gram302_run0Rows.map Grid.ofRows
private theorem box36653_0_gram302_run0_eq : (box36653_0_gram298_right.bind (run row36653Orientation.signs 8 0x2065658460545463645365436043438053406520541060434051504154a8)) = box36653_0_gram302_run0 := by decide +kernel

private def box36653_0_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram302_run0.bind (run row36653Orientation.signs 7 0x2065658460545463645365436043))).map Grid.toRows)
private def box36653_0_gram302_run8 : Option (Grid 11) := box36653_0_gram302_run8Rows.map Grid.ofRows
private theorem box36653_0_gram302_run8_eq : (box36653_0_gram302_run0.bind (run row36653Orientation.signs 7 0x2065658460545463645365436043)) = box36653_0_gram302_run8 := by decide +kernel

private theorem box36653_0_gram302_run : box36653_0_gram298_right.bind (run row36653Orientation.signs 15 0x2065658460545463645365436043438053406520541060434051504154a8) = box36653_0_gram302_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x2065658460545463645365436043438053406520541060434051504154a8 box36653_0_gram302_run0_eq (box36653_0_gram302_run8_eq)

def box36653_0_gram302 : Tree 11 := .close 15 0x2065658460545463645365436043438053406520541060434051504154a8
private theorem box36653_0_gram302_checked : box36653_0_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram298_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram302_run (by decide +kernel)

def box36653_0_gram298 : Tree 11 := .split 16 0xa384405143805410408340514380541040834051438054106083408331808130 5 8 (-38571021834008) box36653_0_gram299 box36653_0_gram302
private theorem box36653_0_gram298_checked : box36653_0_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram270_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram298_run box36653_0_gram298_left_eq box36653_0_gram298_right_eq box36653_0_gram299_checked box36653_0_gram302_checked

def box36653_0_gram270 : Tree 11 := .split 1 0x4051 0 8 (142622073275567) box36653_0_gram271 box36653_0_gram298
private theorem box36653_0_gram270_checked : box36653_0_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram244_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram270_run box36653_0_gram270_left_eq box36653_0_gram270_right_eq box36653_0_gram271_checked box36653_0_gram298_checked

def box36653_0_gram244 : Tree 11 := .split 0 0x0 0 5 (142622073275567) box36653_0_gram245 box36653_0_gram270
theorem box36653_0_gram244_checked : box36653_0_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram198_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram244_run box36653_0_gram244_left_eq box36653_0_gram244_right_eq box36653_0_gram245_checked box36653_0_gram270_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
