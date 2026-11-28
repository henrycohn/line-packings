module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_7_gram244_run : box12133_7_gram204_right.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram204_right :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram204_right

private def box12133_7_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram204_right 0 0 4 8 (98352620757526) false).map Grid.toRows)
private def box12133_7_gram244_left : Option (Grid 12) := box12133_7_gram244_leftRows.map Grid.ofRows
private theorem box12133_7_gram244_left_eq : splitChild? row12133Orientation.signs box12133_7_gram204_right 0 0 4 8 (98352620757526) false = box12133_7_gram244_left := by decide +kernel

private def box12133_7_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram204_right 0 0 4 8 (98352620757526) true).map Grid.toRows)
private def box12133_7_gram244_right : Option (Grid 12) := box12133_7_gram244_rightRows.map Grid.ofRows
private theorem box12133_7_gram244_right_eq : splitChild? row12133Orientation.signs box12133_7_gram204_right 0 0 4 8 (98352620757526) true = box12133_7_gram244_right := by decide +kernel

private def box12133_7_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram244_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_7_gram245_run0 : Option (Grid 12) := box12133_7_gram245_run0Rows.map Grid.ofRows
private theorem box12133_7_gram245_run0_eq : (box12133_7_gram244_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_7_gram245_run0 := by decide +kernel

private theorem box12133_7_gram245_run : box12133_7_gram244_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_7_gram245_run0 :=
  box12133_7_gram245_run0_eq

private def box12133_7_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram245_run0 0 0 1 10 (160344178163677) false).map Grid.toRows)
private def box12133_7_gram245_left : Option (Grid 12) := box12133_7_gram245_leftRows.map Grid.ofRows
private theorem box12133_7_gram245_left_eq : splitChild? row12133Orientation.signs box12133_7_gram245_run0 0 0 1 10 (160344178163677) false = box12133_7_gram245_left := by decide +kernel

private def box12133_7_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram245_run0 0 0 1 10 (160344178163677) true).map Grid.toRows)
private def box12133_7_gram245_right : Option (Grid 12) := box12133_7_gram245_rightRows.map Grid.ofRows
private theorem box12133_7_gram245_right_eq : splitChild? row12133Orientation.signs box12133_7_gram245_run0 0 0 1 10 (160344178163677) true = box12133_7_gram245_right := by decide +kernel

private theorem box12133_7_gram246_run : box12133_7_gram245_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram245_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram245_left

private def box12133_7_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram245_left 0 0 1 8 (161441581636485) false).map Grid.toRows)
private def box12133_7_gram246_left : Option (Grid 12) := box12133_7_gram246_leftRows.map Grid.ofRows
private theorem box12133_7_gram246_left_eq : splitChild? row12133Orientation.signs box12133_7_gram245_left 0 0 1 8 (161441581636485) false = box12133_7_gram246_left := by decide +kernel

private def box12133_7_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram245_left 0 0 1 8 (161441581636485) true).map Grid.toRows)
private def box12133_7_gram246_right : Option (Grid 12) := box12133_7_gram246_rightRows.map Grid.ofRows
private theorem box12133_7_gram246_right_eq : splitChild? row12133Orientation.signs box12133_7_gram245_left 0 0 1 8 (161441581636485) true = box12133_7_gram246_right := by decide +kernel

private def box12133_7_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram246_left.bind (run row12133Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box12133_7_gram247_run0 : Option (Grid 12) := box12133_7_gram247_run0Rows.map Grid.ofRows
private theorem box12133_7_gram247_run0_eq : (box12133_7_gram246_left.bind (run row12133Orientation.signs 2 0x93818031)) = box12133_7_gram247_run0 := by decide +kernel

private theorem box12133_7_gram247_run : box12133_7_gram246_left.bind (run row12133Orientation.signs 2 0x93818031) = box12133_7_gram247_run0 :=
  box12133_7_gram247_run0_eq

private def box12133_7_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram247_run0 0 0 4 8 (59749611115153) false).map Grid.toRows)
private def box12133_7_gram247_left : Option (Grid 12) := box12133_7_gram247_leftRows.map Grid.ofRows
private theorem box12133_7_gram247_left_eq : splitChild? row12133Orientation.signs box12133_7_gram247_run0 0 0 4 8 (59749611115153) false = box12133_7_gram247_left := by decide +kernel

private def box12133_7_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram247_run0 0 0 4 8 (59749611115153) true).map Grid.toRows)
private def box12133_7_gram247_right : Option (Grid 12) := box12133_7_gram247_rightRows.map Grid.ofRows
private theorem box12133_7_gram247_right_eq : splitChild? row12133Orientation.signs box12133_7_gram247_run0 0 0 4 8 (59749611115153) true = box12133_7_gram247_right := by decide +kernel

private def box12133_7_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram247_left.bind (run row12133Orientation.signs 4 0x9031b49893849184))).map Grid.toRows)
private def box12133_7_gram248_run0 : Option (Grid 12) := box12133_7_gram248_run0Rows.map Grid.ofRows
private theorem box12133_7_gram248_run0_eq : (box12133_7_gram247_left.bind (run row12133Orientation.signs 4 0x9031b49893849184)) = box12133_7_gram248_run0 := by decide +kernel

private theorem box12133_7_gram248_run : box12133_7_gram247_left.bind (run row12133Orientation.signs 4 0x9031b49893849184) = box12133_7_gram248_run0 :=
  box12133_7_gram248_run0_eq

private def box12133_7_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram248_run0 0 0 1 10 (137144582048527) false).map Grid.toRows)
private def box12133_7_gram248_left : Option (Grid 12) := box12133_7_gram248_leftRows.map Grid.ofRows
private theorem box12133_7_gram248_left_eq : splitChild? row12133Orientation.signs box12133_7_gram248_run0 0 0 1 10 (137144582048527) false = box12133_7_gram248_left := by decide +kernel

private def box12133_7_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram248_run0 0 0 1 10 (137144582048527) true).map Grid.toRows)
private def box12133_7_gram248_right : Option (Grid 12) := box12133_7_gram248_rightRows.map Grid.ofRows
private theorem box12133_7_gram248_right_eq : splitChild? row12133Orientation.signs box12133_7_gram248_run0 0 0 1 10 (137144582048527) true = box12133_7_gram248_right := by decide +kernel

private theorem box12133_7_gram249_run : box12133_7_gram248_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram248_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram248_left

private def box12133_7_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram248_left 0 0 1 8 (138790687257739) false).map Grid.toRows)
private def box12133_7_gram249_left : Option (Grid 12) := box12133_7_gram249_leftRows.map Grid.ofRows
private theorem box12133_7_gram249_left_eq : splitChild? row12133Orientation.signs box12133_7_gram248_left 0 0 1 8 (138790687257739) false = box12133_7_gram249_left := by decide +kernel

private def box12133_7_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram248_left 0 0 1 8 (138790687257739) true).map Grid.toRows)
private def box12133_7_gram249_right : Option (Grid 12) := box12133_7_gram249_rightRows.map Grid.ofRows
private theorem box12133_7_gram249_right_eq : splitChild? row12133Orientation.signs box12133_7_gram248_left 0 0 1 8 (138790687257739) true = box12133_7_gram249_right := by decide +kernel

private def box12133_7_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram249_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031))).map Grid.toRows)
private def box12133_7_gram250_run0 : Option (Grid 12) := box12133_7_gram250_run0Rows.map Grid.ofRows
private theorem box12133_7_gram250_run0_eq : (box12133_7_gram249_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031)) = box12133_7_gram250_run0 := by decide +kernel

private theorem box12133_7_gram250_run : box12133_7_gram249_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031) = box12133_7_gram250_run0 :=
  box12133_7_gram250_run0_eq

private def box12133_7_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram250_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram250_left : Option (Grid 12) := box12133_7_gram250_leftRows.map Grid.ofRows
private theorem box12133_7_gram250_left_eq : splitChild? row12133Orientation.signs box12133_7_gram250_run0 0 0 4 8 (40448106293966) false = box12133_7_gram250_left := by decide +kernel

private def box12133_7_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram250_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram250_right : Option (Grid 12) := box12133_7_gram250_rightRows.map Grid.ofRows
private theorem box12133_7_gram250_right_eq : splitChild? row12133Orientation.signs box12133_7_gram250_run0 0 0 4 8 (40448106293966) true = box12133_7_gram250_right := by decide +kernel

private def box12133_7_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram250_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184))).map Grid.toRows)
private def box12133_7_gram251_run0 : Option (Grid 12) := box12133_7_gram251_run0Rows.map Grid.ofRows
private theorem box12133_7_gram251_run0_eq : (box12133_7_gram250_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184)) = box12133_7_gram251_run0 := by decide +kernel

private theorem box12133_7_gram251_run : box12133_7_gram250_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184) = box12133_7_gram251_run0 :=
  box12133_7_gram251_run0_eq

def box12133_7_gram251 : Tree 12 := .close 6 0x805151a951a4a94154b89184
private theorem box12133_7_gram251_checked : box12133_7_gram251.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram250_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram251_run (by decide +kernel)

private def box12133_7_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram250_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_7_gram252_run0 : Option (Grid 12) := box12133_7_gram252_run0Rows.map Grid.ofRows
private theorem box12133_7_gram252_run0_eq : (box12133_7_gram250_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_7_gram252_run0 := by decide +kernel

private theorem box12133_7_gram252_run : box12133_7_gram250_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_7_gram252_run0 :=
  box12133_7_gram252_run0_eq

def box12133_7_gram252 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_7_gram252_checked : box12133_7_gram252.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram250_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram252_run (by decide +kernel)

def box12133_7_gram250 : Tree 12 := .split 6 0xb580b0989084908140818031 4 8 (40448106293966) box12133_7_gram251 box12133_7_gram252
private theorem box12133_7_gram250_checked : box12133_7_gram250.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram249_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram250_run box12133_7_gram250_left_eq box12133_7_gram250_right_eq box12133_7_gram251_checked box12133_7_gram252_checked

private def box12133_7_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram249_right.bind (run row12133Orientation.signs 16 0x805151a951a454b8b4939381a941b580b0989384918490844381908140818031))).map Grid.toRows)
private def box12133_7_gram253_run0 : Option (Grid 12) := box12133_7_gram253_run0Rows.map Grid.ofRows
private theorem box12133_7_gram253_run0_eq : (box12133_7_gram249_right.bind (run row12133Orientation.signs 16 0x805151a951a454b8b4939381a941b580b0989384918490844381908140818031)) = box12133_7_gram253_run0 := by decide +kernel

private theorem box12133_7_gram253_run : box12133_7_gram249_right.bind (run row12133Orientation.signs 16 0x805151a951a454b8b4939381a941b580b0989384918490844381908140818031) = box12133_7_gram253_run0 :=
  box12133_7_gram253_run0_eq

def box12133_7_gram253 : Tree 12 := .close 16 0x805151a951a454b8b4939381a941b580b0989384918490844381908140818031
private theorem box12133_7_gram253_checked : box12133_7_gram253.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram249_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram253_run (by decide +kernel)

def box12133_7_gram249 : Tree 12 := .split 0 0x0 1 8 (138790687257739) box12133_7_gram250 box12133_7_gram253
private theorem box12133_7_gram249_checked : box12133_7_gram249.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram248_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram249_run box12133_7_gram249_left_eq box12133_7_gram249_right_eq box12133_7_gram250_checked box12133_7_gram253_checked

private def box12133_7_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram248_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_7_gram254_run0 : Option (Grid 12) := box12133_7_gram254_run0Rows.map Grid.ofRows
private theorem box12133_7_gram254_run0_eq : (box12133_7_gram248_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_7_gram254_run0 := by decide +kernel

private theorem box12133_7_gram254_run : box12133_7_gram248_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_7_gram254_run0 :=
  box12133_7_gram254_run0_eq

private def box12133_7_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram254_run0 0 0 1 8 (137805451529700) false).map Grid.toRows)
private def box12133_7_gram254_left : Option (Grid 12) := box12133_7_gram254_leftRows.map Grid.ofRows
private theorem box12133_7_gram254_left_eq : splitChild? row12133Orientation.signs box12133_7_gram254_run0 0 0 1 8 (137805451529700) false = box12133_7_gram254_left := by decide +kernel

private def box12133_7_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram254_run0 0 0 1 8 (137805451529700) true).map Grid.toRows)
private def box12133_7_gram254_right : Option (Grid 12) := box12133_7_gram254_rightRows.map Grid.ofRows
private theorem box12133_7_gram254_right_eq : splitChild? row12133Orientation.signs box12133_7_gram254_run0 0 0 1 8 (137805451529700) true = box12133_7_gram254_right := by decide +kernel

private def box12133_7_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram254_left.bind (run row12133Orientation.signs 10 0xa15454835183538053a95398a391938143818031))).map Grid.toRows)
private def box12133_7_gram255_run0 : Option (Grid 12) := box12133_7_gram255_run0Rows.map Grid.ofRows
private theorem box12133_7_gram255_run0_eq : (box12133_7_gram254_left.bind (run row12133Orientation.signs 10 0xa15454835183538053a95398a391938143818031)) = box12133_7_gram255_run0 := by decide +kernel

private theorem box12133_7_gram255_run : box12133_7_gram254_left.bind (run row12133Orientation.signs 10 0xa15454835183538053a95398a391938143818031) = box12133_7_gram255_run0 :=
  box12133_7_gram255_run0_eq

def box12133_7_gram255 : Tree 12 := .close 10 0xa15454835183538053a95398a391938143818031
private theorem box12133_7_gram255_checked : box12133_7_gram255.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram254_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram255_run (by decide +kernel)

private def box12133_7_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram254_right.bind (run row12133Orientation.signs 3 0xa95151a95198))).map Grid.toRows)
private def box12133_7_gram256_run0 : Option (Grid 12) := box12133_7_gram256_run0Rows.map Grid.ofRows
private theorem box12133_7_gram256_run0_eq : (box12133_7_gram254_right.bind (run row12133Orientation.signs 3 0xa95151a95198)) = box12133_7_gram256_run0 := by decide +kernel

private theorem box12133_7_gram256_run : box12133_7_gram254_right.bind (run row12133Orientation.signs 3 0xa95151a95198) = box12133_7_gram256_run0 :=
  box12133_7_gram256_run0_eq

def box12133_7_gram256 : Tree 12 := .close 3 0xa95151a95198
private theorem box12133_7_gram256_checked : box12133_7_gram256.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram254_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram256_run (by decide +kernel)

def box12133_7_gram254 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (137805451529700) box12133_7_gram255 box12133_7_gram256
private theorem box12133_7_gram254_checked : box12133_7_gram254.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram248_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram254_run box12133_7_gram254_left_eq box12133_7_gram254_right_eq box12133_7_gram255_checked box12133_7_gram256_checked

def box12133_7_gram248 : Tree 12 := .split 4 0x9031b49893849184 1 10 (137144582048527) box12133_7_gram249 box12133_7_gram254
private theorem box12133_7_gram248_checked : box12133_7_gram248.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram247_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram248_run box12133_7_gram248_left_eq box12133_7_gram248_right_eq box12133_7_gram249_checked box12133_7_gram254_checked

private def box12133_7_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram247_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_7_gram257_run0 : Option (Grid 12) := box12133_7_gram257_run0Rows.map Grid.ofRows
private theorem box12133_7_gram257_run0_eq : (box12133_7_gram247_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_7_gram257_run0 := by decide +kernel

private theorem box12133_7_gram257_run : box12133_7_gram247_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_7_gram257_run0 :=
  box12133_7_gram257_run0_eq

private def box12133_7_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram257_run0 0 0 1 10 (137144582048527) false).map Grid.toRows)
private def box12133_7_gram257_left : Option (Grid 12) := box12133_7_gram257_leftRows.map Grid.ofRows
private theorem box12133_7_gram257_left_eq : splitChild? row12133Orientation.signs box12133_7_gram257_run0 0 0 1 10 (137144582048527) false = box12133_7_gram257_left := by decide +kernel

private def box12133_7_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram257_run0 0 0 1 10 (137144582048527) true).map Grid.toRows)
private def box12133_7_gram257_right : Option (Grid 12) := box12133_7_gram257_rightRows.map Grid.ofRows
private theorem box12133_7_gram257_right_eq : splitChild? row12133Orientation.signs box12133_7_gram257_run0 0 0 1 10 (137144582048527) true = box12133_7_gram257_right := by decide +kernel

private def box12133_7_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram257_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_7_gram258_run0 : Option (Grid 12) := box12133_7_gram258_run0Rows.map Grid.ofRows
private theorem box12133_7_gram258_run0_eq : (box12133_7_gram257_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_7_gram258_run0 := by decide +kernel

private theorem box12133_7_gram258_run : box12133_7_gram257_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_7_gram258_run0 :=
  box12133_7_gram258_run0_eq

private def box12133_7_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram258_run0 0 0 1 8 (138790687257739) false).map Grid.toRows)
private def box12133_7_gram258_left : Option (Grid 12) := box12133_7_gram258_leftRows.map Grid.ofRows
private theorem box12133_7_gram258_left_eq : splitChild? row12133Orientation.signs box12133_7_gram258_run0 0 0 1 8 (138790687257739) false = box12133_7_gram258_left := by decide +kernel

private def box12133_7_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram258_run0 0 0 1 8 (138790687257739) true).map Grid.toRows)
private def box12133_7_gram258_right : Option (Grid 12) := box12133_7_gram258_rightRows.map Grid.ofRows
private theorem box12133_7_gram258_right_eq : splitChild? row12133Orientation.signs box12133_7_gram258_run0 0 0 1 8 (138790687257739) true = box12133_7_gram258_right := by decide +kernel

private def box12133_7_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram258_left.bind (run row12133Orientation.signs 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b198b0844081a8418031))).map Grid.toRows)
private def box12133_7_gram259_run0 : Option (Grid 12) := box12133_7_gram259_run0Rows.map Grid.ofRows
private theorem box12133_7_gram259_run0_eq : (box12133_7_gram258_left.bind (run row12133Orientation.signs 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b198b0844081a8418031)) = box12133_7_gram259_run0 := by decide +kernel

private theorem box12133_7_gram259_run : box12133_7_gram258_left.bind (run row12133Orientation.signs 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b198b0844081a8418031) = box12133_7_gram259_run0 :=
  box12133_7_gram259_run0_eq

def box12133_7_gram259 : Tree 12 := .close 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b198b0844081a8418031
private theorem box12133_7_gram259_checked : box12133_7_gram259.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram258_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram259_run (by decide +kernel)

private def box12133_7_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram258_right.bind (run row12133Orientation.signs 17 0x41baa1b8ba85b1a4a8b1b581ba41ba85b1a4b580b198ba859184b0844081a8418031))).map Grid.toRows)
private def box12133_7_gram260_run0 : Option (Grid 12) := box12133_7_gram260_run0Rows.map Grid.ofRows
private theorem box12133_7_gram260_run0_eq : (box12133_7_gram258_right.bind (run row12133Orientation.signs 17 0x41baa1b8ba85b1a4a8b1b581ba41ba85b1a4b580b198ba859184b0844081a8418031)) = box12133_7_gram260_run0 := by decide +kernel

private theorem box12133_7_gram260_run : box12133_7_gram258_right.bind (run row12133Orientation.signs 17 0x41baa1b8ba85b1a4a8b1b581ba41ba85b1a4b580b198ba859184b0844081a8418031) = box12133_7_gram260_run0 :=
  box12133_7_gram260_run0_eq

def box12133_7_gram260 : Tree 12 := .close 17 0x41baa1b8ba85b1a4a8b1b581ba41ba85b1a4b580b198ba859184b0844081a8418031
private theorem box12133_7_gram260_checked : box12133_7_gram260.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram258_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram260_run (by decide +kernel)

def box12133_7_gram258 : Tree 12 := .split 1 0xba84 1 8 (138790687257739) box12133_7_gram259 box12133_7_gram260
private theorem box12133_7_gram258_checked : box12133_7_gram258.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram257_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram258_run box12133_7_gram258_left_eq box12133_7_gram258_right_eq box12133_7_gram259_checked box12133_7_gram260_checked

private def box12133_7_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram257_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841))).map Grid.toRows)
private def box12133_7_gram261_run0 : Option (Grid 12) := box12133_7_gram261_run0Rows.map Grid.ofRows
private theorem box12133_7_gram261_run0_eq : (box12133_7_gram257_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841)) = box12133_7_gram261_run0 := by decide +kernel

private theorem box12133_7_gram261_run : box12133_7_gram257_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841) = box12133_7_gram261_run0 :=
  box12133_7_gram261_run0_eq

def box12133_7_gram261 : Tree 12 := .close 9 0x108551a454b8b581b1a4ba8551a4ba84a841
private theorem box12133_7_gram261_checked : box12133_7_gram261.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram257_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram261_run (by decide +kernel)

def box12133_7_gram257 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (137144582048527) box12133_7_gram258 box12133_7_gram261
private theorem box12133_7_gram257_checked : box12133_7_gram257.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram247_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram257_run box12133_7_gram257_left_eq box12133_7_gram257_right_eq box12133_7_gram258_checked box12133_7_gram261_checked

def box12133_7_gram247 : Tree 12 := .split 2 0x93818031 4 8 (59749611115153) box12133_7_gram248 box12133_7_gram257
private theorem box12133_7_gram247_checked : box12133_7_gram247.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram246_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram247_run box12133_7_gram247_left_eq box12133_7_gram247_right_eq box12133_7_gram248_checked box12133_7_gram257_checked

private def box12133_7_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram246_right.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_7_gram262_run0 : Option (Grid 12) := box12133_7_gram262_run0Rows.map Grid.ofRows
private theorem box12133_7_gram262_run0_eq : (box12133_7_gram246_right.bind (run row12133Orientation.signs 1 0xa941)) = box12133_7_gram262_run0 := by decide +kernel

private theorem box12133_7_gram262_run : box12133_7_gram246_right.bind (run row12133Orientation.signs 1 0xa941) = box12133_7_gram262_run0 :=
  box12133_7_gram262_run0_eq

private def box12133_7_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram262_run0 0 0 4 8 (63801890960899) false).map Grid.toRows)
private def box12133_7_gram262_left : Option (Grid 12) := box12133_7_gram262_leftRows.map Grid.ofRows
private theorem box12133_7_gram262_left_eq : splitChild? row12133Orientation.signs box12133_7_gram262_run0 0 0 4 8 (63801890960899) false = box12133_7_gram262_left := by decide +kernel

private def box12133_7_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram262_run0 0 0 4 8 (63801890960899) true).map Grid.toRows)
private def box12133_7_gram262_right : Option (Grid 12) := box12133_7_gram262_rightRows.map Grid.ofRows
private theorem box12133_7_gram262_right_eq : splitChild? row12133Orientation.signs box12133_7_gram262_run0 0 0 4 8 (63801890960899) true = box12133_7_gram262_right := by decide +kernel

private def box12133_7_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram262_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184))).map Grid.toRows)
private def box12133_7_gram263_run0 : Option (Grid 12) := box12133_7_gram263_run0Rows.map Grid.ofRows
private theorem box12133_7_gram263_run0_eq : (box12133_7_gram262_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184)) = box12133_7_gram263_run0 := by decide +kernel

private theorem box12133_7_gram263_run : box12133_7_gram262_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184) = box12133_7_gram263_run0 :=
  box12133_7_gram263_run0_eq

def box12133_7_gram263 : Tree 12 := .close 8 0x51a4549151a95198a194a941a1949184
private theorem box12133_7_gram263_checked : box12133_7_gram263.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram262_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram263_run (by decide +kernel)

private def box12133_7_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram262_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba9443b1b498b1989184))).map Grid.toRows)
private def box12133_7_gram264_run0 : Option (Grid 12) := box12133_7_gram264_run0Rows.map Grid.ofRows
private theorem box12133_7_gram264_run0_eq : (box12133_7_gram262_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba9443b1b498b1989184)) = box12133_7_gram264_run0 := by decide +kernel

private theorem box12133_7_gram264_run : box12133_7_gram262_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba9443b1b498b1989184) = box12133_7_gram264_run0 :=
  box12133_7_gram264_run0_eq

private def box12133_7_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram264_run0 0 0 1 10 (137144582048527) false).map Grid.toRows)
private def box12133_7_gram264_left : Option (Grid 12) := box12133_7_gram264_leftRows.map Grid.ofRows
private theorem box12133_7_gram264_left_eq : splitChild? row12133Orientation.signs box12133_7_gram264_run0 0 0 1 10 (137144582048527) false = box12133_7_gram264_left := by decide +kernel

private def box12133_7_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram264_run0 0 0 1 10 (137144582048527) true).map Grid.toRows)
private def box12133_7_gram264_right : Option (Grid 12) := box12133_7_gram264_rightRows.map Grid.ofRows
private theorem box12133_7_gram264_right_eq : splitChild? row12133Orientation.signs box12133_7_gram264_run0 0 0 1 10 (137144582048527) true = box12133_7_gram264_right := by decide +kernel

private def box12133_7_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram264_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_7_gram265_run0 : Option (Grid 12) := box12133_7_gram265_run0Rows.map Grid.ofRows
private theorem box12133_7_gram265_run0_eq : (box12133_7_gram264_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_7_gram265_run0 := by decide +kernel

private theorem box12133_7_gram265_run : box12133_7_gram264_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_7_gram265_run0 :=
  box12133_7_gram265_run0_eq

private def box12133_7_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram265_run0 0 0 1 8 (184092476015230) false).map Grid.toRows)
private def box12133_7_gram265_left : Option (Grid 12) := box12133_7_gram265_leftRows.map Grid.ofRows
private theorem box12133_7_gram265_left_eq : splitChild? row12133Orientation.signs box12133_7_gram265_run0 0 0 1 8 (184092476015230) false = box12133_7_gram265_left := by decide +kernel

private def box12133_7_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram265_run0 0 0 1 8 (184092476015230) true).map Grid.toRows)
private def box12133_7_gram265_right : Option (Grid 12) := box12133_7_gram265_rightRows.map Grid.ofRows
private theorem box12133_7_gram265_right_eq : splitChild? row12133Orientation.signs box12133_7_gram265_run0 0 0 1 8 (184092476015230) true = box12133_7_gram265_right := by decide +kernel

private def box12133_7_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram265_left.bind (run row12133Orientation.signs 11 0xa951a94151a991b851b8a1b481b4b1a4b198ba85a841))).map Grid.toRows)
private def box12133_7_gram266_run0 : Option (Grid 12) := box12133_7_gram266_run0Rows.map Grid.ofRows
private theorem box12133_7_gram266_run0_eq : (box12133_7_gram265_left.bind (run row12133Orientation.signs 11 0xa951a94151a991b851b8a1b481b4b1a4b198ba85a841)) = box12133_7_gram266_run0 := by decide +kernel

private theorem box12133_7_gram266_run : box12133_7_gram265_left.bind (run row12133Orientation.signs 11 0xa951a94151a991b851b8a1b481b4b1a4b198ba85a841) = box12133_7_gram266_run0 :=
  box12133_7_gram266_run0_eq

def box12133_7_gram266 : Tree 12 := .close 11 0xa951a94151a991b851b8a1b481b4b1a4b198ba85a841
private theorem box12133_7_gram266_checked : box12133_7_gram266.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram265_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram266_run (by decide +kernel)

private def box12133_7_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram265_right.bind (run row12133Orientation.signs 8 0x918551a4519454b154a1b19851989184))).map Grid.toRows)
private def box12133_7_gram267_run0 : Option (Grid 12) := box12133_7_gram267_run0Rows.map Grid.ofRows
private theorem box12133_7_gram267_run0_eq : (box12133_7_gram265_right.bind (run row12133Orientation.signs 8 0x918551a4519454b154a1b19851989184)) = box12133_7_gram267_run0 := by decide +kernel

private theorem box12133_7_gram267_run : box12133_7_gram265_right.bind (run row12133Orientation.signs 8 0x918551a4519454b154a1b19851989184) = box12133_7_gram267_run0 :=
  box12133_7_gram267_run0_eq

def box12133_7_gram267 : Tree 12 := .close 8 0x918551a4519454b154a1b19851989184
private theorem box12133_7_gram267_checked : box12133_7_gram267.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram265_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram267_run (by decide +kernel)

def box12133_7_gram265 : Tree 12 := .split 1 0xa941 1 8 (184092476015230) box12133_7_gram266 box12133_7_gram267
private theorem box12133_7_gram265_checked : box12133_7_gram265.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram264_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram265_run box12133_7_gram265_left_eq box12133_7_gram265_right_eq box12133_7_gram266_checked box12133_7_gram267_checked

private def box12133_7_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram264_right.bind (run row12133Orientation.signs 9 0x705275b172b1b7a1b581ba415198b1a4ba71))).map Grid.toRows)
private def box12133_7_gram268_run0 : Option (Grid 12) := box12133_7_gram268_run0Rows.map Grid.ofRows
private theorem box12133_7_gram268_run0_eq : (box12133_7_gram264_right.bind (run row12133Orientation.signs 9 0x705275b172b1b7a1b581ba415198b1a4ba71)) = box12133_7_gram268_run0 := by decide +kernel

private theorem box12133_7_gram268_run : box12133_7_gram264_right.bind (run row12133Orientation.signs 9 0x705275b172b1b7a1b581ba415198b1a4ba71) = box12133_7_gram268_run0 :=
  box12133_7_gram268_run0_eq

def box12133_7_gram268 : Tree 12 := .close 9 0x705275b172b1b7a1b581ba415198b1a4ba71
private theorem box12133_7_gram268_checked : box12133_7_gram268.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram264_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram268_run (by decide +kernel)

def box12133_7_gram264 : Tree 12 := .split 8 0xb580b0844031ba9443b1b498b1989184 1 10 (137144582048527) box12133_7_gram265 box12133_7_gram268
private theorem box12133_7_gram264_checked : box12133_7_gram264.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram262_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram264_run box12133_7_gram264_left_eq box12133_7_gram264_right_eq box12133_7_gram265_checked box12133_7_gram268_checked

def box12133_7_gram262 : Tree 12 := .split 1 0xa941 4 8 (63801890960899) box12133_7_gram263 box12133_7_gram264
private theorem box12133_7_gram262_checked : box12133_7_gram262.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram246_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram262_run box12133_7_gram262_left_eq box12133_7_gram262_right_eq box12133_7_gram263_checked box12133_7_gram264_checked

def box12133_7_gram246 : Tree 12 := .split 0 0x0 1 8 (161441581636485) box12133_7_gram247 box12133_7_gram262
private theorem box12133_7_gram246_checked : box12133_7_gram246.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram245_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram246_run box12133_7_gram246_left_eq box12133_7_gram246_right_eq box12133_7_gram247_checked box12133_7_gram262_checked

private def box12133_7_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram245_right.bind (run row12133Orientation.signs 2 0x91a4a941))).map Grid.toRows)
private def box12133_7_gram269_run0 : Option (Grid 12) := box12133_7_gram269_run0Rows.map Grid.ofRows
private theorem box12133_7_gram269_run0_eq : (box12133_7_gram245_right.bind (run row12133Orientation.signs 2 0x91a4a941)) = box12133_7_gram269_run0 := by decide +kernel

private theorem box12133_7_gram269_run : box12133_7_gram245_right.bind (run row12133Orientation.signs 2 0x91a4a941) = box12133_7_gram269_run0 :=
  box12133_7_gram269_run0_eq

private def box12133_7_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram269_run0 0 0 4 8 (59749611115153) false).map Grid.toRows)
private def box12133_7_gram269_left : Option (Grid 12) := box12133_7_gram269_leftRows.map Grid.ofRows
private theorem box12133_7_gram269_left_eq : splitChild? row12133Orientation.signs box12133_7_gram269_run0 0 0 4 8 (59749611115153) false = box12133_7_gram269_left := by decide +kernel

private def box12133_7_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram269_run0 0 0 4 8 (59749611115153) true).map Grid.toRows)
private def box12133_7_gram269_right : Option (Grid 12) := box12133_7_gram269_rightRows.map Grid.ofRows
private theorem box12133_7_gram269_right_eq : splitChild? row12133Orientation.signs box12133_7_gram269_run0 0 0 4 8 (59749611115153) true = box12133_7_gram269_right := by decide +kernel

private def box12133_7_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram269_left.bind (run row12133Orientation.signs 11 0xa194a9b3ba73a391ba819381a941b198a19481949184))).map Grid.toRows)
private def box12133_7_gram270_run0 : Option (Grid 12) := box12133_7_gram270_run0Rows.map Grid.ofRows
private theorem box12133_7_gram270_run0_eq : (box12133_7_gram269_left.bind (run row12133Orientation.signs 11 0xa194a9b3ba73a391ba819381a941b198a19481949184)) = box12133_7_gram270_run0 := by decide +kernel

private theorem box12133_7_gram270_run : box12133_7_gram269_left.bind (run row12133Orientation.signs 11 0xa194a9b3ba73a391ba819381a941b198a19481949184) = box12133_7_gram270_run0 :=
  box12133_7_gram270_run0_eq

def box12133_7_gram270 : Tree 12 := .close 11 0xa194a9b3ba73a391ba819381a941b198a19481949184
private theorem box12133_7_gram270_checked : box12133_7_gram270.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram269_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram270_run (by decide +kernel)

private def box12133_7_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram269_right.bind (run row12133Orientation.signs 6 0x519891a451a4b194a941b498))).map Grid.toRows)
private def box12133_7_gram271_run0 : Option (Grid 12) := box12133_7_gram271_run0Rows.map Grid.ofRows
private theorem box12133_7_gram271_run0_eq : (box12133_7_gram269_right.bind (run row12133Orientation.signs 6 0x519891a451a4b194a941b498)) = box12133_7_gram271_run0 := by decide +kernel

private theorem box12133_7_gram271_run : box12133_7_gram269_right.bind (run row12133Orientation.signs 6 0x519891a451a4b194a941b498) = box12133_7_gram271_run0 :=
  box12133_7_gram271_run0_eq

private def box12133_7_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram271_run0 0 0 1 8 (152940769474861) false).map Grid.toRows)
private def box12133_7_gram271_left : Option (Grid 12) := box12133_7_gram271_leftRows.map Grid.ofRows
private theorem box12133_7_gram271_left_eq : splitChild? row12133Orientation.signs box12133_7_gram271_run0 0 0 1 8 (152940769474861) false = box12133_7_gram271_left := by decide +kernel

private def box12133_7_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram271_run0 0 0 1 8 (152940769474861) true).map Grid.toRows)
private def box12133_7_gram271_right : Option (Grid 12) := box12133_7_gram271_rightRows.map Grid.ofRows
private theorem box12133_7_gram271_right_eq : splitChild? row12133Orientation.signs box12133_7_gram271_run0 0 0 1 8 (152940769474861) true = box12133_7_gram271_right := by decide +kernel

private def box12133_7_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram271_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198))).map Grid.toRows)
private def box12133_7_gram272_run0 : Option (Grid 12) := box12133_7_gram272_run0Rows.map Grid.ofRows
private theorem box12133_7_gram272_run0_eq : (box12133_7_gram271_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198)) = box12133_7_gram272_run0 := by decide +kernel

private theorem box12133_7_gram272_run : box12133_7_gram271_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198) = box12133_7_gram272_run0 :=
  box12133_7_gram272_run0_eq

def box12133_7_gram272 : Tree 12 := .close 4 0x51a454b8b581b198
private theorem box12133_7_gram272_checked : box12133_7_gram272.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram271_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram272_run (by decide +kernel)

private def box12133_7_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram271_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581))).map Grid.toRows)
private def box12133_7_gram273_run0 : Option (Grid 12) := box12133_7_gram273_run0Rows.map Grid.ofRows
private theorem box12133_7_gram273_run0_eq : (box12133_7_gram271_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581)) = box12133_7_gram273_run0 := by decide +kernel

private theorem box12133_7_gram273_run : box12133_7_gram271_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581) = box12133_7_gram273_run0 :=
  box12133_7_gram273_run0_eq

def box12133_7_gram273 : Tree 12 := .close 4 0xa15454b85198b581
private theorem box12133_7_gram273_checked : box12133_7_gram273.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram271_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram273_run (by decide +kernel)

def box12133_7_gram271 : Tree 12 := .split 6 0x519891a451a4b194a941b498 1 8 (152940769474861) box12133_7_gram272 box12133_7_gram273
private theorem box12133_7_gram271_checked : box12133_7_gram271.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram269_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram271_run box12133_7_gram271_left_eq box12133_7_gram271_right_eq box12133_7_gram272_checked box12133_7_gram273_checked

def box12133_7_gram269 : Tree 12 := .split 2 0x91a4a941 4 8 (59749611115153) box12133_7_gram270 box12133_7_gram271
private theorem box12133_7_gram269_checked : box12133_7_gram269.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram245_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram269_run box12133_7_gram269_left_eq box12133_7_gram269_right_eq box12133_7_gram270_checked box12133_7_gram271_checked

def box12133_7_gram245 : Tree 12 := .split 1 0x9184 1 10 (160344178163677) box12133_7_gram246 box12133_7_gram269
private theorem box12133_7_gram245_checked : box12133_7_gram245.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram244_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram245_run box12133_7_gram245_left_eq box12133_7_gram245_right_eq box12133_7_gram246_checked box12133_7_gram269_checked

private def box12133_7_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram244_right.bind (run row12133Orientation.signs 12 0x84b9b49884b9b49884b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_7_gram274_run0 : Option (Grid 12) := box12133_7_gram274_run0Rows.map Grid.ofRows
private theorem box12133_7_gram274_run0_eq : (box12133_7_gram244_right.bind (run row12133Orientation.signs 12 0x84b9b49884b9b49884b9b49884b9b49884b9b49884b9b498)) = box12133_7_gram274_run0 := by decide +kernel

private theorem box12133_7_gram274_run : box12133_7_gram244_right.bind (run row12133Orientation.signs 12 0x84b9b49884b9b49884b9b49884b9b49884b9b49884b9b498) = box12133_7_gram274_run0 :=
  box12133_7_gram274_run0_eq

def box12133_7_gram274 : Tree 12 := .close 12 0x84b9b49884b9b49884b9b49884b9b49884b9b49884b9b498
private theorem box12133_7_gram274_checked : box12133_7_gram274.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram244_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram274_run (by decide +kernel)

def box12133_7_gram244 : Tree 12 := .split 0 0x0 4 8 (98352620757526) box12133_7_gram245 box12133_7_gram274
theorem box12133_7_gram244_checked : box12133_7_gram244.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram204_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram244_run box12133_7_gram244_left_eq box12133_7_gram244_right_eq box12133_7_gram245_checked box12133_7_gram274_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
