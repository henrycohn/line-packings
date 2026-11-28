module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram243_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
private def box27686_8_gram244_run0 : Option (Grid 12) := box27686_8_gram244_run0Rows.map Grid.ofRows
private theorem box27686_8_gram244_run0_eq : (box27686_8_gram243_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_8_gram244_run0 := by decide +kernel

private theorem box27686_8_gram244_run : box27686_8_gram243_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_8_gram244_run0 :=
  box27686_8_gram244_run0_eq

private def box27686_8_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram244_run0 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram244_left : Option (Grid 12) := box27686_8_gram244_leftRows.map Grid.ofRows
private theorem box27686_8_gram244_left_eq : splitChild? row27686Orientation.signs box27686_8_gram244_run0 0 0 1 7 (-88234466724836) false = box27686_8_gram244_left := by decide +kernel

private def box27686_8_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram244_run0 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram244_right : Option (Grid 12) := box27686_8_gram244_rightRows.map Grid.ofRows
private theorem box27686_8_gram244_right_eq : splitChild? row27686Orientation.signs box27686_8_gram244_run0 0 0 1 7 (-88234466724836) true = box27686_8_gram244_right := by decide +kernel

private def box27686_8_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram244_left.bind (run row27686Orientation.signs 5 0x9741a931403191434371))).map Grid.toRows)
private def box27686_8_gram245_run0 : Option (Grid 12) := box27686_8_gram245_run0Rows.map Grid.ofRows
private theorem box27686_8_gram245_run0_eq : (box27686_8_gram244_left.bind (run row27686Orientation.signs 5 0x9741a931403191434371)) = box27686_8_gram245_run0 := by decide +kernel

private theorem box27686_8_gram245_run : box27686_8_gram244_left.bind (run row27686Orientation.signs 5 0x9741a931403191434371) = box27686_8_gram245_run0 :=
  box27686_8_gram245_run0_eq

private def box27686_8_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram245_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram245_left : Option (Grid 12) := box27686_8_gram245_leftRows.map Grid.ofRows
private theorem box27686_8_gram245_left_eq : splitChild? row27686Orientation.signs box27686_8_gram245_run0 0 0 1 10 (135120817922785) false = box27686_8_gram245_left := by decide +kernel

private def box27686_8_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram245_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram245_right : Option (Grid 12) := box27686_8_gram245_rightRows.map Grid.ofRows
private theorem box27686_8_gram245_right_eq : splitChild? row27686Orientation.signs box27686_8_gram245_run0 0 0 1 10 (135120817922785) true = box27686_8_gram245_right := by decide +kernel

private theorem box27686_8_gram246_run : box27686_8_gram245_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram245_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram245_left

private def box27686_8_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram245_left 0 0 3 7 (-23484769309228) false).map Grid.toRows)
private def box27686_8_gram246_left : Option (Grid 12) := box27686_8_gram246_leftRows.map Grid.ofRows
private theorem box27686_8_gram246_left_eq : splitChild? row27686Orientation.signs box27686_8_gram245_left 0 0 3 7 (-23484769309228) false = box27686_8_gram246_left := by decide +kernel

private def box27686_8_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram245_left 0 0 3 7 (-23484769309228) true).map Grid.toRows)
private def box27686_8_gram246_right : Option (Grid 12) := box27686_8_gram246_rightRows.map Grid.ofRows
private theorem box27686_8_gram246_right_eq : splitChild? row27686Orientation.signs box27686_8_gram245_left 0 0 3 7 (-23484769309228) true = box27686_8_gram246_right := by decide +kernel

private theorem box27686_8_gram247_run : box27686_8_gram246_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram246_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram246_left

private def box27686_8_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram246_left 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram247_left : Option (Grid 12) := box27686_8_gram247_leftRows.map Grid.ofRows
private theorem box27686_8_gram247_left_eq : splitChild? row27686Orientation.signs box27686_8_gram246_left 0 0 1 7 (-99956054524324) false = box27686_8_gram247_left := by decide +kernel

private def box27686_8_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram246_left 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram247_right : Option (Grid 12) := box27686_8_gram247_rightRows.map Grid.ofRows
private theorem box27686_8_gram247_right_eq : splitChild? row27686Orientation.signs box27686_8_gram246_left 0 0 1 7 (-99956054524324) true = box27686_8_gram247_right := by decide +kernel

private def box27686_8_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram247_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_8_gram248_run0 : Option (Grid 12) := box27686_8_gram248_run0Rows.map Grid.ofRows
private theorem box27686_8_gram248_run0_eq : (box27686_8_gram247_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_8_gram248_run0 := by decide +kernel

private theorem box27686_8_gram248_run : box27686_8_gram247_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_8_gram248_run0 :=
  box27686_8_gram248_run0_eq

def box27686_8_gram248 : Tree 12 := .close 2 0x71434371
private theorem box27686_8_gram248_checked : box27686_8_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram247_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram248_run (by decide +kernel)

private def box27686_8_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram247_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_8_gram249_run0 : Option (Grid 12) := box27686_8_gram249_run0Rows.map Grid.ofRows
private theorem box27686_8_gram249_run0_eq : (box27686_8_gram247_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_8_gram249_run0 := by decide +kernel

private theorem box27686_8_gram249_run : box27686_8_gram247_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_8_gram249_run0 :=
  box27686_8_gram249_run0_eq

def box27686_8_gram249 : Tree 12 := .close 2 0x71434371
private theorem box27686_8_gram249_checked : box27686_8_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram247_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram249_run (by decide +kernel)

def box27686_8_gram247 : Tree 12 := .split 0 0x0 1 7 (-99956054524324) box27686_8_gram248 box27686_8_gram249
private theorem box27686_8_gram247_checked : box27686_8_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram246_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram247_run box27686_8_gram247_left_eq box27686_8_gram247_right_eq box27686_8_gram248_checked box27686_8_gram249_checked

private def box27686_8_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram246_right.bind (run row27686Orientation.signs 13 0x984084939840847187938493807380919871974087a3a3717031))).map Grid.toRows)
private def box27686_8_gram250_run0 : Option (Grid 12) := box27686_8_gram250_run0Rows.map Grid.ofRows
private theorem box27686_8_gram250_run0_eq : (box27686_8_gram246_right.bind (run row27686Orientation.signs 13 0x984084939840847187938493807380919871974087a3a3717031)) = box27686_8_gram250_run0 := by decide +kernel

private theorem box27686_8_gram250_run : box27686_8_gram246_right.bind (run row27686Orientation.signs 13 0x984084939840847187938493807380919871974087a3a3717031) = box27686_8_gram250_run0 :=
  box27686_8_gram250_run0_eq

private def box27686_8_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram250_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram250_left : Option (Grid 12) := box27686_8_gram250_leftRows.map Grid.ofRows
private theorem box27686_8_gram250_left_eq : splitChild? row27686Orientation.signs box27686_8_gram250_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram250_left := by decide +kernel

private def box27686_8_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram250_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram250_right : Option (Grid 12) := box27686_8_gram250_rightRows.map Grid.ofRows
private theorem box27686_8_gram250_right_eq : splitChild? row27686Orientation.signs box27686_8_gram250_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram250_right := by decide +kernel

private def box27686_8_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram250_left.bind (run row27686Orientation.signs 20 0xa08484939873807384714031a490a94080a4a09487a38493a983a0738073a471a371437187417031))).map Grid.toRows)
private def box27686_8_gram251_run0 : Option (Grid 12) := box27686_8_gram251_run0Rows.map Grid.ofRows
private theorem box27686_8_gram251_run0_eq : (box27686_8_gram250_left.bind (run row27686Orientation.signs 20 0xa08484939873807384714031a490a94080a4a09487a38493a983a0738073a471a371437187417031)) = box27686_8_gram251_run0 := by decide +kernel

private theorem box27686_8_gram251_run : box27686_8_gram250_left.bind (run row27686Orientation.signs 20 0xa08484939873807384714031a490a94080a4a09487a38493a983a0738073a471a371437187417031) = box27686_8_gram251_run0 :=
  box27686_8_gram251_run0_eq

def box27686_8_gram251 : Tree 12 := .close 20 0xa08484939873807384714031a490a94080a4a09487a38493a983a0738073a471a371437187417031
private theorem box27686_8_gram251_checked : box27686_8_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram250_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram251_run (by decide +kernel)

private def box27686_8_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram250_right.bind (run row27686Orientation.signs 26 0xa094a084807487a3a493a9838471a37180417031a94073a8a3878793849398738073a0414031974087a3a072a471a37143717031))).map Grid.toRows)
private def box27686_8_gram252_run0 : Option (Grid 12) := box27686_8_gram252_run0Rows.map Grid.ofRows
private theorem box27686_8_gram252_run0_eq : (box27686_8_gram250_right.bind (run row27686Orientation.signs 26 0xa094a084807487a3a493a9838471a37180417031a94073a8a3878793849398738073a0414031974087a3a072a471a37143717031)) = box27686_8_gram252_run0 := by decide +kernel

private theorem box27686_8_gram252_run : box27686_8_gram250_right.bind (run row27686Orientation.signs 26 0xa094a084807487a3a493a9838471a37180417031a94073a8a3878793849398738073a0414031974087a3a072a471a37143717031) = box27686_8_gram252_run0 :=
  box27686_8_gram252_run0_eq

def box27686_8_gram252 : Tree 12 := .close 26 0xa094a084807487a3a493a9838471a37180417031a94073a8a3878793849398738073a0414031974087a3a072a471a37143717031
private theorem box27686_8_gram252_checked : box27686_8_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram250_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram252_run (by decide +kernel)

def box27686_8_gram250 : Tree 12 := .split 13 0x984084939840847187938493807380919871974087a3a3717031 1 7 (-99956054524324) box27686_8_gram251 box27686_8_gram252
private theorem box27686_8_gram250_checked : box27686_8_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram246_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram250_run box27686_8_gram250_left_eq box27686_8_gram250_right_eq box27686_8_gram251_checked box27686_8_gram252_checked

def box27686_8_gram246 : Tree 12 := .split 0 0x0 3 7 (-23484769309228) box27686_8_gram247 box27686_8_gram250
private theorem box27686_8_gram246_checked : box27686_8_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram245_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram246_run box27686_8_gram246_left_eq box27686_8_gram246_right_eq box27686_8_gram247_checked box27686_8_gram250_checked

private def box27686_8_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram245_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_8_gram253_run0 : Option (Grid 12) := box27686_8_gram253_run0Rows.map Grid.ofRows
private theorem box27686_8_gram253_run0_eq : (box27686_8_gram245_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_8_gram253_run0 := by decide +kernel

private theorem box27686_8_gram253_run : box27686_8_gram245_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_8_gram253_run0 :=
  box27686_8_gram253_run0_eq

private def box27686_8_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram253_run0 0 0 3 7 (-23484769309228) false).map Grid.toRows)
private def box27686_8_gram253_left : Option (Grid 12) := box27686_8_gram253_leftRows.map Grid.ofRows
private theorem box27686_8_gram253_left_eq : splitChild? row27686Orientation.signs box27686_8_gram253_run0 0 0 3 7 (-23484769309228) false = box27686_8_gram253_left := by decide +kernel

private def box27686_8_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram253_run0 0 0 3 7 (-23484769309228) true).map Grid.toRows)
private def box27686_8_gram253_right : Option (Grid 12) := box27686_8_gram253_rightRows.map Grid.ofRows
private theorem box27686_8_gram253_right_eq : splitChild? row27686Orientation.signs box27686_8_gram253_run0 0 0 3 7 (-23484769309228) true = box27686_8_gram253_right := by decide +kernel

private theorem box27686_8_gram254_run : box27686_8_gram253_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram253_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram253_left

private def box27686_8_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram253_left 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram254_left : Option (Grid 12) := box27686_8_gram254_leftRows.map Grid.ofRows
private theorem box27686_8_gram254_left_eq : splitChild? row27686Orientation.signs box27686_8_gram253_left 0 0 1 7 (-99956054524324) false = box27686_8_gram254_left := by decide +kernel

private def box27686_8_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram253_left 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram254_right : Option (Grid 12) := box27686_8_gram254_rightRows.map Grid.ofRows
private theorem box27686_8_gram254_right_eq : splitChild? row27686Orientation.signs box27686_8_gram253_left 0 0 1 7 (-99956054524324) true = box27686_8_gram254_right := by decide +kernel

private def box27686_8_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram254_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_8_gram255_run0 : Option (Grid 12) := box27686_8_gram255_run0Rows.map Grid.ofRows
private theorem box27686_8_gram255_run0_eq : (box27686_8_gram254_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_8_gram255_run0 := by decide +kernel

private theorem box27686_8_gram255_run : box27686_8_gram254_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_8_gram255_run0 :=
  box27686_8_gram255_run0_eq

def box27686_8_gram255 : Tree 12 := .close 2 0x71434371
private theorem box27686_8_gram255_checked : box27686_8_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram254_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram255_run (by decide +kernel)

private def box27686_8_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram254_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_8_gram256_run0 : Option (Grid 12) := box27686_8_gram256_run0Rows.map Grid.ofRows
private theorem box27686_8_gram256_run0_eq : (box27686_8_gram254_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_8_gram256_run0 := by decide +kernel

private theorem box27686_8_gram256_run : box27686_8_gram254_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_8_gram256_run0 :=
  box27686_8_gram256_run0_eq

def box27686_8_gram256 : Tree 12 := .close 2 0x71434371
private theorem box27686_8_gram256_checked : box27686_8_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram254_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram256_run (by decide +kernel)

def box27686_8_gram254 : Tree 12 := .split 0 0x0 1 7 (-99956054524324) box27686_8_gram255 box27686_8_gram256
private theorem box27686_8_gram254_checked : box27686_8_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram253_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram254_run box27686_8_gram254_left_eq box27686_8_gram254_right_eq box27686_8_gram255_checked box27686_8_gram256_checked

private def box27686_8_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram253_right.bind (run row27686Orientation.signs 6 0x84939871974087a3a3717031))).map Grid.toRows)
private def box27686_8_gram257_run0 : Option (Grid 12) := box27686_8_gram257_run0Rows.map Grid.ofRows
private theorem box27686_8_gram257_run0_eq : (box27686_8_gram253_right.bind (run row27686Orientation.signs 6 0x84939871974087a3a3717031)) = box27686_8_gram257_run0 := by decide +kernel

private theorem box27686_8_gram257_run : box27686_8_gram253_right.bind (run row27686Orientation.signs 6 0x84939871974087a3a3717031) = box27686_8_gram257_run0 :=
  box27686_8_gram257_run0_eq

private def box27686_8_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram257_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram257_left : Option (Grid 12) := box27686_8_gram257_leftRows.map Grid.ofRows
private theorem box27686_8_gram257_left_eq : splitChild? row27686Orientation.signs box27686_8_gram257_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram257_left := by decide +kernel

private def box27686_8_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram257_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram257_right : Option (Grid 12) := box27686_8_gram257_rightRows.map Grid.ofRows
private theorem box27686_8_gram257_right_eq : splitChild? row27686Orientation.signs box27686_8_gram257_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram257_right := by decide +kernel

private def box27686_8_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram257_left.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b7a8b1988173ba81b1988793b193b39898735273917332709840974087a3807375a18471a3717031))).map Grid.toRows)
private def box27686_8_gram258_run0 : Option (Grid 12) := box27686_8_gram258_run0Rows.map Grid.ofRows
private theorem box27686_8_gram258_run0_eq : (box27686_8_gram257_left.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b7a8b1988173ba81b1988793b193b39898735273917332709840974087a3807375a18471a3717031)) = box27686_8_gram258_run0 := by decide +kernel

private theorem box27686_8_gram258_run : box27686_8_gram257_left.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b7a8b1988173ba81b1988793b193b39898735273917332709840974087a3807375a18471a3717031) = box27686_8_gram258_run0 :=
  box27686_8_gram258_run0_eq

def box27686_8_gram258 : Tree 12 := .close 25 0x52b6b265b573b273b781b7a8b1988173ba81b1988793b193b39898735273917332709840974087a3807375a18471a3717031
private theorem box27686_8_gram258_checked : box27686_8_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram257_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram258_run (by decide +kernel)

private def box27686_8_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram257_right.bind (run row27686Orientation.signs 32 0x52b6b573b792b562b35292a0a9b8b7a8b2a8b26592a3b573a273ba323210b265b783b573a2739273827352732173a9403210b398b7948793b78398732173a05150419731974091403210b398879398732173904398715471a041503140313270974087a375a1a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram259_run0 : Option (Grid 12) := box27686_8_gram259_run0Rows.map Grid.ofRows
private theorem box27686_8_gram259_run0_eq : (box27686_8_gram257_right.bind (run row27686Orientation.signs 32 0x52b6b573b792b562b35292a0a9b8b7a8b2a8b26592a3b573a273ba323210b265b783b573a2739273827352732173a9403210b398b7948793b78398732173a05150419731974091403210b398879398732173904398715471a041503140313270974087a375a1a471a371537143717031)) = box27686_8_gram259_run0 := by decide +kernel

private def box27686_8_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram259_run0.bind (run row27686Orientation.signs 24 0x52b6b573b792b562b35292a0a9b8b7a8b2a8b26592a3b573a273ba323210b265b783b573a2739273827352732173a940))).map Grid.toRows)
private def box27686_8_gram259_run32 : Option (Grid 12) := box27686_8_gram259_run32Rows.map Grid.ofRows
private theorem box27686_8_gram259_run32_eq : (box27686_8_gram259_run0.bind (run row27686Orientation.signs 24 0x52b6b573b792b562b35292a0a9b8b7a8b2a8b26592a3b573a273ba323210b265b783b573a2739273827352732173a940)) = box27686_8_gram259_run32 := by decide +kernel

private theorem box27686_8_gram259_run : box27686_8_gram257_right.bind (run row27686Orientation.signs 56 0x52b6b573b792b562b35292a0a9b8b7a8b2a8b26592a3b573a273ba323210b265b783b573a2739273827352732173a9403210b398b7948793b78398732173a05150419731974091403210b398879398732173904398715471a041503140313270974087a375a1a471a371537143717031) = box27686_8_gram259_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x52b6b573b792b562b35292a0a9b8b7a8b2a8b26592a3b573a273ba323210b265b783b573a2739273827352732173a9403210b398b7948793b78398732173a05150419731974091403210b398879398732173904398715471a041503140313270974087a375a1a471a371537143717031 box27686_8_gram259_run0_eq (box27686_8_gram259_run32_eq)

def box27686_8_gram259 : Tree 12 := .close 56 0x52b6b573b792b562b35292a0a9b8b7a8b2a8b26592a3b573a273ba323210b265b783b573a2739273827352732173a9403210b398b7948793b78398732173a05150419731974091403210b398879398732173904398715471a041503140313270974087a375a1a471a371537143717031
private theorem box27686_8_gram259_checked : box27686_8_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram257_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram259_run (by decide +kernel)

def box27686_8_gram257 : Tree 12 := .split 6 0x84939871974087a3a3717031 1 7 (-99956054524324) box27686_8_gram258 box27686_8_gram259
private theorem box27686_8_gram257_checked : box27686_8_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram253_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram257_run box27686_8_gram257_left_eq box27686_8_gram257_right_eq box27686_8_gram258_checked box27686_8_gram259_checked

def box27686_8_gram253 : Tree 12 := .split 1 0x75a1 3 7 (-23484769309228) box27686_8_gram254 box27686_8_gram257
private theorem box27686_8_gram253_checked : box27686_8_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram245_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram253_run box27686_8_gram253_left_eq box27686_8_gram253_right_eq box27686_8_gram254_checked box27686_8_gram257_checked

def box27686_8_gram245 : Tree 12 := .split 5 0x9741a931403191434371 1 10 (135120817922785) box27686_8_gram246 box27686_8_gram253
private theorem box27686_8_gram245_checked : box27686_8_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram244_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram245_run box27686_8_gram245_left_eq box27686_8_gram245_right_eq box27686_8_gram246_checked box27686_8_gram253_checked

private def box27686_8_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram244_right.bind (run row27686Orientation.signs 17 0x21732130321021732130503191405371a941954140313270923075a1a47143717031))).map Grid.toRows)
private def box27686_8_gram260_run0 : Option (Grid 12) := box27686_8_gram260_run0Rows.map Grid.ofRows
private theorem box27686_8_gram260_run0_eq : (box27686_8_gram244_right.bind (run row27686Orientation.signs 17 0x21732130321021732130503191405371a941954140313270923075a1a47143717031)) = box27686_8_gram260_run0 := by decide +kernel

private theorem box27686_8_gram260_run : box27686_8_gram244_right.bind (run row27686Orientation.signs 17 0x21732130321021732130503191405371a941954140313270923075a1a47143717031) = box27686_8_gram260_run0 :=
  box27686_8_gram260_run0_eq

private def box27686_8_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram260_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram260_left : Option (Grid 12) := box27686_8_gram260_leftRows.map Grid.ofRows
private theorem box27686_8_gram260_left_eq : splitChild? row27686Orientation.signs box27686_8_gram260_run0 0 0 1 10 (135120817922785) false = box27686_8_gram260_left := by decide +kernel

private def box27686_8_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram260_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram260_right : Option (Grid 12) := box27686_8_gram260_rightRows.map Grid.ofRows
private theorem box27686_8_gram260_right_eq : splitChild? row27686Orientation.signs box27686_8_gram260_run0 0 0 1 10 (135120817922785) true = box27686_8_gram260_right := by decide +kernel

private def box27686_8_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram260_left.bind (run row27686Orientation.signs 10 0x6320321060525041213032105273217375a13210))).map Grid.toRows)
private def box27686_8_gram261_run0 : Option (Grid 12) := box27686_8_gram261_run0Rows.map Grid.ofRows
private theorem box27686_8_gram261_run0_eq : (box27686_8_gram260_left.bind (run row27686Orientation.signs 10 0x6320321060525041213032105273217375a13210)) = box27686_8_gram261_run0 := by decide +kernel

private theorem box27686_8_gram261_run : box27686_8_gram260_left.bind (run row27686Orientation.signs 10 0x6320321060525041213032105273217375a13210) = box27686_8_gram261_run0 :=
  box27686_8_gram261_run0_eq

private def box27686_8_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram261_run0 0 0 3 7 (-23484769309228) false).map Grid.toRows)
private def box27686_8_gram261_left : Option (Grid 12) := box27686_8_gram261_leftRows.map Grid.ofRows
private theorem box27686_8_gram261_left_eq : splitChild? row27686Orientation.signs box27686_8_gram261_run0 0 0 3 7 (-23484769309228) false = box27686_8_gram261_left := by decide +kernel

private def box27686_8_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram261_run0 0 0 3 7 (-23484769309228) true).map Grid.toRows)
private def box27686_8_gram261_right : Option (Grid 12) := box27686_8_gram261_rightRows.map Grid.ofRows
private theorem box27686_8_gram261_right_eq : splitChild? row27686Orientation.signs box27686_8_gram261_run0 0 0 3 7 (-23484769309228) true = box27686_8_gram261_right := by decide +kernel

private def box27686_8_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram261_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_8_gram262_run0 : Option (Grid 12) := box27686_8_gram262_run0Rows.map Grid.ofRows
private theorem box27686_8_gram262_run0_eq : (box27686_8_gram261_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_8_gram262_run0 := by decide +kernel

private theorem box27686_8_gram262_run : box27686_8_gram261_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_8_gram262_run0 :=
  box27686_8_gram262_run0_eq

def box27686_8_gram262 : Tree 12 := .close 2 0x31744371
private theorem box27686_8_gram262_checked : box27686_8_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram262_run (by decide +kernel)

private def box27686_8_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram261_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a27321736352321052732173a62121303210a2732173615253712130321087a375a352732173a371))).map Grid.toRows)
private def box27686_8_gram263_run0 : Option (Grid 12) := box27686_8_gram263_run0Rows.map Grid.ofRows
private theorem box27686_8_gram263_run0_eq : (box27686_8_gram261_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a27321736352321052732173a62121303210a2732173615253712130321087a375a352732173a371)) = box27686_8_gram263_run0 := by decide +kernel

private def box27686_8_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram263_run0.bind (run row27686Orientation.signs 6 0x61a5a2732173a62121303210))).map Grid.toRows)
private def box27686_8_gram263_run32 : Option (Grid 12) := box27686_8_gram263_run32Rows.map Grid.ofRows
private theorem box27686_8_gram263_run32_eq : (box27686_8_gram263_run0.bind (run row27686Orientation.signs 6 0x61a5a2732173a62121303210)) = box27686_8_gram263_run32 := by decide +kernel

private theorem box27686_8_gram263_run : box27686_8_gram261_right.bind (run row27686Orientation.signs 38 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a27321736352321052732173a62121303210a2732173615253712130321087a375a352732173a371) = box27686_8_gram263_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a27321736352321052732173a62121303210a2732173615253712130321087a375a352732173a371 box27686_8_gram263_run0_eq (box27686_8_gram263_run32_eq)

private def box27686_8_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram263_run32 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram263_left : Option (Grid 12) := box27686_8_gram263_leftRows.map Grid.ofRows
private theorem box27686_8_gram263_left_eq : splitChild? row27686Orientation.signs box27686_8_gram263_run32 0 0 1 7 (-76512878925349) false = box27686_8_gram263_left := by decide +kernel

private def box27686_8_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram263_run32 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram263_right : Option (Grid 12) := box27686_8_gram263_rightRows.map Grid.ofRows
private theorem box27686_8_gram263_right_eq : splitChild? row27686Orientation.signs box27686_8_gram263_run32 0 0 1 7 (-76512878925349) true = box27686_8_gram263_right := by decide +kernel

private def box27686_8_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram263_left.bind (run row27686Orientation.signs 32 0x86a585a3a693a98396838573a38287328571826186216321a94086b961a59873827381739871537197418741a0414031a6219610321061a587a375a38493a273a07398539543914375a18571a4715471a37153714371a621602121303210))).map Grid.toRows)
private def box27686_8_gram264_run0 : Option (Grid 12) := box27686_8_gram264_run0Rows.map Grid.ofRows
private theorem box27686_8_gram264_run0_eq : (box27686_8_gram263_left.bind (run row27686Orientation.signs 32 0x86a585a3a693a98396838573a38287328571826186216321a94086b961a59873827381739871537197418741a0414031a6219610321061a587a375a38493a273a07398539543914375a18571a4715471a37153714371a621602121303210)) = box27686_8_gram264_run0 := by decide +kernel

private def box27686_8_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram264_run0.bind (run row27686Orientation.signs 15 0x86a585a3a693a98396838573a38287328571826186216321a94086b961a5))).map Grid.toRows)
private def box27686_8_gram264_run32 : Option (Grid 12) := box27686_8_gram264_run32Rows.map Grid.ofRows
private theorem box27686_8_gram264_run32_eq : (box27686_8_gram264_run0.bind (run row27686Orientation.signs 15 0x86a585a3a693a98396838573a38287328571826186216321a94086b961a5)) = box27686_8_gram264_run32 := by decide +kernel

private theorem box27686_8_gram264_run : box27686_8_gram263_left.bind (run row27686Orientation.signs 47 0x86a585a3a693a98396838573a38287328571826186216321a94086b961a59873827381739871537197418741a0414031a6219610321061a587a375a38493a273a07398539543914375a18571a4715471a37153714371a621602121303210) = box27686_8_gram264_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86a585a3a693a98396838573a38287328571826186216321a94086b961a59873827381739871537197418741a0414031a6219610321061a587a375a38493a273a07398539543914375a18571a4715471a37153714371a621602121303210 box27686_8_gram264_run0_eq (box27686_8_gram264_run32_eq)

def box27686_8_gram264 : Tree 12 := .close 47 0x86a585a3a693a98396838573a38287328571826186216321a94086b961a59873827381739871537197418741a0414031a6219610321061a587a375a38493a273a07398539543914375a18571a4715471a37153714371a621602121303210
private theorem box27686_8_gram264_checked : box27686_8_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram264_run (by decide +kernel)

private def box27686_8_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram263_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9409840321086b998b661a58493a27382732173a07380737032809196718471974198314031a621862176212130321087a38473a2738273217376539143763287a175a1a471a37153714371973170316321))).map Grid.toRows)
private def box27686_8_gram265_run0 : Option (Grid 12) := box27686_8_gram265_run0Rows.map Grid.ofRows
private theorem box27686_8_gram265_run0_eq : (box27686_8_gram263_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9409840321086b998b661a58493a27382732173a07380737032809196718471974198314031a621862176212130321087a38473a2738273217376539143763287a175a1a471a37153714371973170316321)) = box27686_8_gram265_run0 := by decide +kernel

private def box27686_8_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram265_run0.bind (run row27686Orientation.signs 22 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9409840321086b998b661a58493a2738273))).map Grid.toRows)
private def box27686_8_gram265_run32 : Option (Grid 12) := box27686_8_gram265_run32Rows.map Grid.ofRows
private theorem box27686_8_gram265_run32_eq : (box27686_8_gram265_run0.bind (run row27686Orientation.signs 22 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9409840321086b998b661a58493a2738273)) = box27686_8_gram265_run32 := by decide +kernel

private theorem box27686_8_gram265_run : box27686_8_gram263_right.bind (run row27686Orientation.signs 54 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9409840321086b998b661a58493a27382732173a07380737032809196718471974198314031a621862176212130321087a38473a2738273217376539143763287a175a1a471a37153714371973170316321) = box27686_8_gram265_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9409840321086b998b661a58493a27382732173a07380737032809196718471974198314031a621862176212130321087a38473a2738273217376539143763287a175a1a471a37153714371973170316321 box27686_8_gram265_run0_eq (box27686_8_gram265_run32_eq)

def box27686_8_gram265 : Tree 12 := .close 54 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9409840321086b998b661a58493a27382732173a07380737032809196718471974198314031a621862176212130321087a38473a2738273217376539143763287a175a1a471a37153714371973170316321
private theorem box27686_8_gram265_checked : box27686_8_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram263_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram265_run (by decide +kernel)

def box27686_8_gram263 : Tree 12 := .split 38 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a27321736352321052732173a62121303210a2732173615253712130321087a375a352732173a371 1 7 (-76512878925349) box27686_8_gram264 box27686_8_gram265
private theorem box27686_8_gram263_checked : box27686_8_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram263_run box27686_8_gram263_left_eq box27686_8_gram263_right_eq box27686_8_gram264_checked box27686_8_gram265_checked

def box27686_8_gram261 : Tree 12 := .split 10 0x6320321060525041213032105273217375a13210 3 7 (-23484769309228) box27686_8_gram262 box27686_8_gram263
private theorem box27686_8_gram261_checked : box27686_8_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram260_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram261_run box27686_8_gram261_left_eq box27686_8_gram261_right_eq box27686_8_gram262_checked box27686_8_gram263_checked

private def box27686_8_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram260_right.bind (run row27686Orientation.signs 3 0x637287a1a471))).map Grid.toRows)
private def box27686_8_gram266_run0 : Option (Grid 12) := box27686_8_gram266_run0Rows.map Grid.ofRows
private theorem box27686_8_gram266_run0_eq : (box27686_8_gram260_right.bind (run row27686Orientation.signs 3 0x637287a1a471)) = box27686_8_gram266_run0 := by decide +kernel

private theorem box27686_8_gram266_run : box27686_8_gram260_right.bind (run row27686Orientation.signs 3 0x637287a1a471) = box27686_8_gram266_run0 :=
  box27686_8_gram266_run0_eq

private def box27686_8_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram266_run0 0 0 3 7 (-23484769309228) false).map Grid.toRows)
private def box27686_8_gram266_left : Option (Grid 12) := box27686_8_gram266_leftRows.map Grid.ofRows
private theorem box27686_8_gram266_left_eq : splitChild? row27686Orientation.signs box27686_8_gram266_run0 0 0 3 7 (-23484769309228) false = box27686_8_gram266_left := by decide +kernel

private def box27686_8_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram266_run0 0 0 3 7 (-23484769309228) true).map Grid.toRows)
private def box27686_8_gram266_right : Option (Grid 12) := box27686_8_gram266_rightRows.map Grid.ofRows
private theorem box27686_8_gram266_right_eq : splitChild? row27686Orientation.signs box27686_8_gram266_run0 0 0 3 7 (-23484769309228) true = box27686_8_gram266_right := by decide +kernel

private def box27686_8_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram266_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_8_gram267_run0 : Option (Grid 12) := box27686_8_gram267_run0Rows.map Grid.ofRows
private theorem box27686_8_gram267_run0_eq : (box27686_8_gram266_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_8_gram267_run0 := by decide +kernel

private theorem box27686_8_gram267_run : box27686_8_gram266_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_8_gram267_run0 :=
  box27686_8_gram267_run0_eq

def box27686_8_gram267 : Tree 12 := .close 2 0x31744371
private theorem box27686_8_gram267_checked : box27686_8_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram266_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram267_run (by decide +kernel)

private def box27686_8_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram266_right.bind (run row27686Orientation.signs 32 0x61a5a273217376a28432a0514231a6212130321061a5a2738273217350737032a6212130321061a5a62121303210a2732173321061a521732130321021732130321087a375a32173a371))).map Grid.toRows)
private def box27686_8_gram268_run0 : Option (Grid 12) := box27686_8_gram268_run0Rows.map Grid.ofRows
private theorem box27686_8_gram268_run0_eq : (box27686_8_gram266_right.bind (run row27686Orientation.signs 32 0x61a5a273217376a28432a0514231a6212130321061a5a2738273217350737032a6212130321061a5a62121303210a2732173321061a521732130321021732130321087a375a32173a371)) = box27686_8_gram268_run0 := by decide +kernel

private def box27686_8_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram268_run0.bind (run row27686Orientation.signs 5 0x61a5a273217376a28432))).map Grid.toRows)
private def box27686_8_gram268_run32 : Option (Grid 12) := box27686_8_gram268_run32Rows.map Grid.ofRows
private theorem box27686_8_gram268_run32_eq : (box27686_8_gram268_run0.bind (run row27686Orientation.signs 5 0x61a5a273217376a28432)) = box27686_8_gram268_run32 := by decide +kernel

private theorem box27686_8_gram268_run : box27686_8_gram266_right.bind (run row27686Orientation.signs 37 0x61a5a273217376a28432a0514231a6212130321061a5a2738273217350737032a6212130321061a5a62121303210a2732173321061a521732130321021732130321087a375a32173a371) = box27686_8_gram268_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a273217376a28432a0514231a6212130321061a5a2738273217350737032a6212130321061a5a62121303210a2732173321061a521732130321021732130321087a375a32173a371 box27686_8_gram268_run0_eq (box27686_8_gram268_run32_eq)

private def box27686_8_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram268_run32 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram268_left : Option (Grid 12) := box27686_8_gram268_leftRows.map Grid.ofRows
private theorem box27686_8_gram268_left_eq : splitChild? row27686Orientation.signs box27686_8_gram268_run32 0 0 1 7 (-76512878925349) false = box27686_8_gram268_left := by decide +kernel

private def box27686_8_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram268_run32 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram268_right : Option (Grid 12) := box27686_8_gram268_rightRows.map Grid.ofRows
private theorem box27686_8_gram268_right_eq : splitChild? row27686Orientation.signs box27686_8_gram268_run32 0 0 1 7 (-76512878925349) true = box27686_8_gram268_right := by decide +kernel

private def box27686_8_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram268_left.bind (run row27686Orientation.signs 32 0x98636372869176919681986197318621632197409140961086b996b898b661a58273904397414031a62186219840961061a587a38493a27382738073985395439143857184715471a371537143717031a621602121303210))).map Grid.toRows)
private def box27686_8_gram269_run0 : Option (Grid 12) := box27686_8_gram269_run0Rows.map Grid.ofRows
private theorem box27686_8_gram269_run0_eq : (box27686_8_gram268_left.bind (run row27686Orientation.signs 32 0x98636372869176919681986197318621632197409140961086b996b898b661a58273904397414031a62186219840961061a587a38493a27382738073985395439143857184715471a371537143717031a621602121303210)) = box27686_8_gram269_run0 := by decide +kernel

private def box27686_8_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram269_run0.bind (run row27686Orientation.signs 12 0x986363728691769196819861973186216321974091409610))).map Grid.toRows)
private def box27686_8_gram269_run32 : Option (Grid 12) := box27686_8_gram269_run32Rows.map Grid.ofRows
private theorem box27686_8_gram269_run32_eq : (box27686_8_gram269_run0.bind (run row27686Orientation.signs 12 0x986363728691769196819861973186216321974091409610)) = box27686_8_gram269_run32 := by decide +kernel

private theorem box27686_8_gram269_run : box27686_8_gram268_left.bind (run row27686Orientation.signs 44 0x98636372869176919681986197318621632197409140961086b996b898b661a58273904397414031a62186219840961061a587a38493a27382738073985395439143857184715471a371537143717031a621602121303210) = box27686_8_gram269_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98636372869176919681986197318621632197409140961086b996b898b661a58273904397414031a62186219840961061a587a38493a27382738073985395439143857184715471a371537143717031a621602121303210 box27686_8_gram269_run0_eq (box27686_8_gram269_run32_eq)

def box27686_8_gram269 : Tree 12 := .close 44 0x98636372869176919681986197318621632197409140961086b996b898b661a58273904397414031a62186219840961061a587a38493a27382738073985395439143857184715471a371537143717031a621602121303210
private theorem box27686_8_gram269_checked : box27686_8_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram268_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram269_run (by decide +kernel)

private def box27686_8_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram268_right.bind (run row27686Orientation.signs 32 0x9265957492a39562967154719761926197417621a940213096103210617575a392a352a3a983a27352732173a073914360727632a371637153714371973170317621a940))).map Grid.toRows)
private def box27686_8_gram270_run0 : Option (Grid 12) := box27686_8_gram270_run0Rows.map Grid.ofRows
private theorem box27686_8_gram270_run0_eq : (box27686_8_gram268_right.bind (run row27686Orientation.signs 32 0x9265957492a39562967154719761926197417621a940213096103210617575a392a352a3a983a27352732173a073914360727632a371637153714371973170317621a940)) = box27686_8_gram270_run0 := by decide +kernel

private def box27686_8_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram270_run0.bind (run row27686Orientation.signs 2 0x92659574))).map Grid.toRows)
private def box27686_8_gram270_run32 : Option (Grid 12) := box27686_8_gram270_run32Rows.map Grid.ofRows
private theorem box27686_8_gram270_run32_eq : (box27686_8_gram270_run0.bind (run row27686Orientation.signs 2 0x92659574)) = box27686_8_gram270_run32 := by decide +kernel

private theorem box27686_8_gram270_run : box27686_8_gram268_right.bind (run row27686Orientation.signs 34 0x9265957492a39562967154719761926197417621a940213096103210617575a392a352a3a983a27352732173a073914360727632a371637153714371973170317621a940) = box27686_8_gram270_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x9265957492a39562967154719761926197417621a940213096103210617575a392a352a3a983a27352732173a073914360727632a371637153714371973170317621a940 box27686_8_gram270_run0_eq (box27686_8_gram270_run32_eq)

def box27686_8_gram270 : Tree 12 := .close 34 0x9265957492a39562967154719761926197417621a940213096103210617575a392a352a3a983a27352732173a073914360727632a371637153714371973170317621a940
private theorem box27686_8_gram270_checked : box27686_8_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram268_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram270_run (by decide +kernel)

def box27686_8_gram268 : Tree 12 := .split 37 0x61a5a273217376a28432a0514231a6212130321061a5a2738273217350737032a6212130321061a5a62121303210a2732173321061a521732130321021732130321087a375a32173a371 1 7 (-76512878925349) box27686_8_gram269 box27686_8_gram270
private theorem box27686_8_gram268_checked : box27686_8_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram266_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram268_run box27686_8_gram268_left_eq box27686_8_gram268_right_eq box27686_8_gram269_checked box27686_8_gram270_checked

def box27686_8_gram266 : Tree 12 := .split 3 0x637287a1a471 3 7 (-23484769309228) box27686_8_gram267 box27686_8_gram268
private theorem box27686_8_gram266_checked : box27686_8_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram260_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram266_run box27686_8_gram266_left_eq box27686_8_gram266_right_eq box27686_8_gram267_checked box27686_8_gram268_checked

def box27686_8_gram260 : Tree 12 := .split 17 0x21732130321021732130503191405371a941954140313270923075a1a47143717031 1 10 (135120817922785) box27686_8_gram261 box27686_8_gram266
private theorem box27686_8_gram260_checked : box27686_8_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram244_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram260_run box27686_8_gram260_left_eq box27686_8_gram260_right_eq box27686_8_gram261_checked box27686_8_gram266_checked

def box27686_8_gram244 : Tree 12 := .split 2 0x437575a3 1 7 (-88234466724836) box27686_8_gram245 box27686_8_gram260
theorem box27686_8_gram244_checked : box27686_8_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram243_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram244_run box27686_8_gram244_left_eq box27686_8_gram244_right_eq box27686_8_gram245_checked box27686_8_gram260_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
