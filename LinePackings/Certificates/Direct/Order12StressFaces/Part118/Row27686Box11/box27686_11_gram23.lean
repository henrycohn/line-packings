module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram23_run : box27686_11_gram22_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram22_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram22_left

private def box27686_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram22_left 0 0 3 7 (-34151653309353) false).map Grid.toRows)
private def box27686_11_gram23_left : Option (Grid 12) := box27686_11_gram23_leftRows.map Grid.ofRows
private theorem box27686_11_gram23_left_eq : splitChild? row27686Orientation.signs box27686_11_gram22_left 0 0 3 7 (-34151653309353) false = box27686_11_gram23_left := by decide +kernel

private def box27686_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram22_left 0 0 3 7 (-34151653309353) true).map Grid.toRows)
private def box27686_11_gram23_right : Option (Grid 12) := box27686_11_gram23_rightRows.map Grid.ofRows
private theorem box27686_11_gram23_right_eq : splitChild? row27686Orientation.signs box27686_11_gram22_left 0 0 3 7 (-34151653309353) true = box27686_11_gram23_right := by decide +kernel

private theorem box27686_11_gram24_run : box27686_11_gram23_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram23_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram23_left

private def box27686_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram23_left 0 0 1 7 (-159384271114962) false).map Grid.toRows)
private def box27686_11_gram24_left : Option (Grid 12) := box27686_11_gram24_leftRows.map Grid.ofRows
private theorem box27686_11_gram24_left_eq : splitChild? row27686Orientation.signs box27686_11_gram23_left 0 0 1 7 (-159384271114962) false = box27686_11_gram24_left := by decide +kernel

private def box27686_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram23_left 0 0 1 7 (-159384271114962) true).map Grid.toRows)
private def box27686_11_gram24_right : Option (Grid 12) := box27686_11_gram24_rightRows.map Grid.ofRows
private theorem box27686_11_gram24_right_eq : splitChild? row27686Orientation.signs box27686_11_gram23_left 0 0 1 7 (-159384271114962) true = box27686_11_gram24_right := by decide +kernel

private def box27686_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram24_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031))).map Grid.toRows)
private def box27686_11_gram25_run0 : Option (Grid 12) := box27686_11_gram25_run0Rows.map Grid.ofRows
private theorem box27686_11_gram25_run0_eq : (box27686_11_gram24_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031)) = box27686_11_gram25_run0 := by decide +kernel

private theorem box27686_11_gram25_run : box27686_11_gram24_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031) = box27686_11_gram25_run0 :=
  box27686_11_gram25_run0_eq

private def box27686_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram25_run0 0 0 1 10 (66143816184664) false).map Grid.toRows)
private def box27686_11_gram25_left : Option (Grid 12) := box27686_11_gram25_leftRows.map Grid.ofRows
private theorem box27686_11_gram25_left_eq : splitChild? row27686Orientation.signs box27686_11_gram25_run0 0 0 1 10 (66143816184664) false = box27686_11_gram25_left := by decide +kernel

private def box27686_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram25_run0 0 0 1 10 (66143816184664) true).map Grid.toRows)
private def box27686_11_gram25_right : Option (Grid 12) := box27686_11_gram25_rightRows.map Grid.ofRows
private theorem box27686_11_gram25_right_eq : splitChild? row27686Orientation.signs box27686_11_gram25_run0 0 0 1 10 (66143816184664) true = box27686_11_gram25_right := by decide +kernel

private def box27686_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram25_left.bind (run row27686Orientation.signs 22 0x7031403171a4a47143717341437071a4a471734171a4a1744391a4719173974071a4a471703171a4a174a451))).map Grid.toRows)
private def box27686_11_gram26_run0 : Option (Grid 12) := box27686_11_gram26_run0Rows.map Grid.ofRows
private theorem box27686_11_gram26_run0_eq : (box27686_11_gram25_left.bind (run row27686Orientation.signs 22 0x7031403171a4a47143717341437071a4a471734171a4a1744391a4719173974071a4a471703171a4a174a451)) = box27686_11_gram26_run0 := by decide +kernel

private theorem box27686_11_gram26_run : box27686_11_gram25_left.bind (run row27686Orientation.signs 22 0x7031403171a4a47143717341437071a4a471734171a4a1744391a4719173974071a4a471703171a4a174a451) = box27686_11_gram26_run0 :=
  box27686_11_gram26_run0_eq

private def box27686_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram26_run0 0 0 1 10 (44326578008829) false).map Grid.toRows)
private def box27686_11_gram26_left : Option (Grid 12) := box27686_11_gram26_leftRows.map Grid.ofRows
private theorem box27686_11_gram26_left_eq : splitChild? row27686Orientation.signs box27686_11_gram26_run0 0 0 1 10 (44326578008829) false = box27686_11_gram26_left := by decide +kernel

private def box27686_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram26_run0 0 0 1 10 (44326578008829) true).map Grid.toRows)
private def box27686_11_gram26_right : Option (Grid 12) := box27686_11_gram26_rightRows.map Grid.ofRows
private theorem box27686_11_gram26_right_eq : splitChild? row27686Orientation.signs box27686_11_gram26_run0 0 0 1 10 (44326578008829) true = box27686_11_gram26_right := by decide +kernel

private def box27686_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram26_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_11_gram27_run0 : Option (Grid 12) := box27686_11_gram27_run0Rows.map Grid.ofRows
private theorem box27686_11_gram27_run0_eq : (box27686_11_gram26_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_11_gram27_run0 := by decide +kernel

private theorem box27686_11_gram27_run : box27686_11_gram26_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_11_gram27_run0 :=
  box27686_11_gram27_run0_eq

def box27686_11_gram27 : Tree 12 := .close 2 0x705275a1
private theorem box27686_11_gram27_checked : box27686_11_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram27_run (by decide +kernel)

private def box27686_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram26_right.bind (run row27686Orientation.signs 9 0x73a88793a34198319173a471734197409140))).map Grid.toRows)
private def box27686_11_gram28_run0 : Option (Grid 12) := box27686_11_gram28_run0Rows.map Grid.ofRows
private theorem box27686_11_gram28_run0_eq : (box27686_11_gram26_right.bind (run row27686Orientation.signs 9 0x73a88793a34198319173a471734197409140)) = box27686_11_gram28_run0 := by decide +kernel

private theorem box27686_11_gram28_run : box27686_11_gram26_right.bind (run row27686Orientation.signs 9 0x73a88793a34198319173a471734197409140) = box27686_11_gram28_run0 :=
  box27686_11_gram28_run0_eq

def box27686_11_gram28 : Tree 12 := .close 9 0x73a88793a34198319173a471734197409140
private theorem box27686_11_gram28_checked : box27686_11_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram28_run (by decide +kernel)

def box27686_11_gram26 : Tree 12 := .split 22 0x7031403171a4a47143717341437071a4a471734171a4a1744391a4719173974071a4a471703171a4a174a451 1 10 (44326578008829) box27686_11_gram27 box27686_11_gram28
private theorem box27686_11_gram26_checked : box27686_11_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram26_run box27686_11_gram26_left_eq box27686_11_gram26_right_eq box27686_11_gram27_checked box27686_11_gram28_checked

private def box27686_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram25_right.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_11_gram29_run0 : Option (Grid 12) := box27686_11_gram29_run0Rows.map Grid.ofRows
private theorem box27686_11_gram29_run0_eq : (box27686_11_gram25_right.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_11_gram29_run0 := by decide +kernel

private theorem box27686_11_gram29_run : box27686_11_gram25_right.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_11_gram29_run0 :=
  box27686_11_gram29_run0_eq

private def box27686_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram29_run0 0 0 3 7 (-58167268498299) false).map Grid.toRows)
private def box27686_11_gram29_left : Option (Grid 12) := box27686_11_gram29_leftRows.map Grid.ofRows
private theorem box27686_11_gram29_left_eq : splitChild? row27686Orientation.signs box27686_11_gram29_run0 0 0 3 7 (-58167268498299) false = box27686_11_gram29_left := by decide +kernel

private def box27686_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram29_run0 0 0 3 7 (-58167268498299) true).map Grid.toRows)
private def box27686_11_gram29_right : Option (Grid 12) := box27686_11_gram29_rightRows.map Grid.ofRows
private theorem box27686_11_gram29_right_eq : splitChild? row27686Orientation.signs box27686_11_gram29_run0 0 0 3 7 (-58167268498299) true = box27686_11_gram29_right := by decide +kernel

private def box27686_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram29_left.bind (run row27686Orientation.signs 13 0x73a88793a34198319173a4717341974071304391703171309173))).map Grid.toRows)
private def box27686_11_gram30_run0 : Option (Grid 12) := box27686_11_gram30_run0Rows.map Grid.ofRows
private theorem box27686_11_gram30_run0_eq : (box27686_11_gram29_left.bind (run row27686Orientation.signs 13 0x73a88793a34198319173a4717341974071304391703171309173)) = box27686_11_gram30_run0 := by decide +kernel

private theorem box27686_11_gram30_run : box27686_11_gram29_left.bind (run row27686Orientation.signs 13 0x73a88793a34198319173a4717341974071304391703171309173) = box27686_11_gram30_run0 :=
  box27686_11_gram30_run0_eq

def box27686_11_gram30 : Tree 12 := .close 13 0x73a88793a34198319173a4717341974071304391703171309173
private theorem box27686_11_gram30_checked : box27686_11_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram30_run (by decide +kernel)

private def box27686_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram29_right.bind (run row27686Orientation.signs 21 0x403197408091437171309173907370314031974091407130907343717031403143709740713070317130))).map Grid.toRows)
private def box27686_11_gram31_run0 : Option (Grid 12) := box27686_11_gram31_run0Rows.map Grid.ofRows
private theorem box27686_11_gram31_run0_eq : (box27686_11_gram29_right.bind (run row27686Orientation.signs 21 0x403197408091437171309173907370314031974091407130907343717031403143709740713070317130)) = box27686_11_gram31_run0 := by decide +kernel

private theorem box27686_11_gram31_run : box27686_11_gram29_right.bind (run row27686Orientation.signs 21 0x403197408091437171309173907370314031974091407130907343717031403143709740713070317130) = box27686_11_gram31_run0 :=
  box27686_11_gram31_run0_eq

private def box27686_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram31_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram31_left : Option (Grid 12) := box27686_11_gram31_leftRows.map Grid.ofRows
private theorem box27686_11_gram31_left_eq : splitChild? row27686Orientation.signs box27686_11_gram31_run0 0 0 1 10 (89453929917238) false = box27686_11_gram31_left := by decide +kernel

private def box27686_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram31_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram31_right : Option (Grid 12) := box27686_11_gram31_rightRows.map Grid.ofRows
private theorem box27686_11_gram31_right_eq : splitChild? row27686Orientation.signs box27686_11_gram31_run0 0 0 1 10 (89453929917238) true = box27686_11_gram31_right := by decide +kernel

private def box27686_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram31_left.bind (run row27686Orientation.signs 10 0x90a7a094a983987087a380a3a083a341a041a471))).map Grid.toRows)
private def box27686_11_gram32_run0 : Option (Grid 12) := box27686_11_gram32_run0Rows.map Grid.ofRows
private theorem box27686_11_gram32_run0_eq : (box27686_11_gram31_left.bind (run row27686Orientation.signs 10 0x90a7a094a983987087a380a3a083a341a041a471)) = box27686_11_gram32_run0 := by decide +kernel

private theorem box27686_11_gram32_run : box27686_11_gram31_left.bind (run row27686Orientation.signs 10 0x90a7a094a983987087a380a3a083a341a041a471) = box27686_11_gram32_run0 :=
  box27686_11_gram32_run0_eq

def box27686_11_gram32 : Tree 12 := .close 10 0x90a7a094a983987087a380a3a083a341a041a471
private theorem box27686_11_gram32_checked : box27686_11_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram32_run (by decide +kernel)

private def box27686_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram31_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_11_gram33_run0 : Option (Grid 12) := box27686_11_gram33_run0Rows.map Grid.ofRows
private theorem box27686_11_gram33_run0_eq : (box27686_11_gram31_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471)) = box27686_11_gram33_run0 := by decide +kernel

private theorem box27686_11_gram33_run : box27686_11_gram31_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471) = box27686_11_gram33_run0 :=
  box27686_11_gram33_run0_eq

def box27686_11_gram33 : Tree 12 := .close 8 0x73a88793987087a380a3a341a041a471
private theorem box27686_11_gram33_checked : box27686_11_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram33_run (by decide +kernel)

def box27686_11_gram31 : Tree 12 := .split 21 0x403197408091437171309173907370314031974091407130907343717031403143709740713070317130 1 10 (89453929917238) box27686_11_gram32 box27686_11_gram33
private theorem box27686_11_gram31_checked : box27686_11_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram31_run box27686_11_gram31_left_eq box27686_11_gram31_right_eq box27686_11_gram32_checked box27686_11_gram33_checked

def box27686_11_gram29 : Tree 12 := .split 2 0xa974a471 3 7 (-58167268498299) box27686_11_gram30 box27686_11_gram31
private theorem box27686_11_gram29_checked : box27686_11_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram29_run box27686_11_gram29_left_eq box27686_11_gram29_right_eq box27686_11_gram30_checked box27686_11_gram31_checked

def box27686_11_gram25 : Tree 12 := .split 7 0x4351974091745471974175417031 1 10 (66143816184664) box27686_11_gram26 box27686_11_gram29
private theorem box27686_11_gram25_checked : box27686_11_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram25_run box27686_11_gram25_left_eq box27686_11_gram25_right_eq box27686_11_gram26_checked box27686_11_gram29_checked

private def box27686_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram24_right.bind (run row27686Orientation.signs 2 0x54719741))).map Grid.toRows)
private def box27686_11_gram34_run0 : Option (Grid 12) := box27686_11_gram34_run0Rows.map Grid.ofRows
private theorem box27686_11_gram34_run0_eq : (box27686_11_gram24_right.bind (run row27686Orientation.signs 2 0x54719741)) = box27686_11_gram34_run0 := by decide +kernel

private theorem box27686_11_gram34_run : box27686_11_gram24_right.bind (run row27686Orientation.signs 2 0x54719741) = box27686_11_gram34_run0 :=
  box27686_11_gram34_run0_eq

private def box27686_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram34_run0 0 0 1 10 (66143816184664) false).map Grid.toRows)
private def box27686_11_gram34_left : Option (Grid 12) := box27686_11_gram34_leftRows.map Grid.ofRows
private theorem box27686_11_gram34_left_eq : splitChild? row27686Orientation.signs box27686_11_gram34_run0 0 0 1 10 (66143816184664) false = box27686_11_gram34_left := by decide +kernel

private def box27686_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram34_run0 0 0 1 10 (66143816184664) true).map Grid.toRows)
private def box27686_11_gram34_right : Option (Grid 12) := box27686_11_gram34_rightRows.map Grid.ofRows
private theorem box27686_11_gram34_right_eq : splitChild? row27686Orientation.signs box27686_11_gram34_run0 0 0 1 10 (66143816184664) true = box27686_11_gram34_right := by decide +kernel

private def box27686_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram34_left.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_11_gram35_run0 : Option (Grid 12) := box27686_11_gram35_run0Rows.map Grid.ofRows
private theorem box27686_11_gram35_run0_eq : (box27686_11_gram34_left.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_11_gram35_run0 := by decide +kernel

private theorem box27686_11_gram35_run : box27686_11_gram34_left.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_11_gram35_run0 :=
  box27686_11_gram35_run0_eq

private def box27686_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram35_run0 0 0 3 7 (-58167268498299) false).map Grid.toRows)
private def box27686_11_gram35_left : Option (Grid 12) := box27686_11_gram35_leftRows.map Grid.ofRows
private theorem box27686_11_gram35_left_eq : splitChild? row27686Orientation.signs box27686_11_gram35_run0 0 0 3 7 (-58167268498299) false = box27686_11_gram35_left := by decide +kernel

private def box27686_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram35_run0 0 0 3 7 (-58167268498299) true).map Grid.toRows)
private def box27686_11_gram35_right : Option (Grid 12) := box27686_11_gram35_rightRows.map Grid.ofRows
private theorem box27686_11_gram35_right_eq : splitChild? row27686Orientation.signs box27686_11_gram35_run0 0 0 3 7 (-58167268498299) true = box27686_11_gram35_right := by decide +kernel

private def box27686_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram35_left.bind (run row27686Orientation.signs 10 0x4173714343919173974097419173734143757031))).map Grid.toRows)
private def box27686_11_gram36_run0 : Option (Grid 12) := box27686_11_gram36_run0Rows.map Grid.ofRows
private theorem box27686_11_gram36_run0_eq : (box27686_11_gram35_left.bind (run row27686Orientation.signs 10 0x4173714343919173974097419173734143757031)) = box27686_11_gram36_run0 := by decide +kernel

private theorem box27686_11_gram36_run : box27686_11_gram35_left.bind (run row27686Orientation.signs 10 0x4173714343919173974097419173734143757031) = box27686_11_gram36_run0 :=
  box27686_11_gram36_run0_eq

def box27686_11_gram36 : Tree 12 := .close 10 0x4173714343919173974097419173734143757031
private theorem box27686_11_gram36_checked : box27686_11_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram36_run (by decide +kernel)

private theorem box27686_11_gram37_run : box27686_11_gram35_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram35_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram35_right

private def box27686_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram35_right 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram37_left : Option (Grid 12) := box27686_11_gram37_leftRows.map Grid.ofRows
private theorem box27686_11_gram37_left_eq : splitChild? row27686Orientation.signs box27686_11_gram35_right 0 0 1 7 (-136074157382388) false = box27686_11_gram37_left := by decide +kernel

private def box27686_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram35_right 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram37_right : Option (Grid 12) := box27686_11_gram37_rightRows.map Grid.ofRows
private theorem box27686_11_gram37_right_eq : splitChild? row27686Orientation.signs box27686_11_gram35_right 0 0 1 7 (-136074157382388) true = box27686_11_gram37_right := by decide +kernel

private def box27686_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram37_left.bind (run row27686Orientation.signs 6 0x73a8879191739740a3717031))).map Grid.toRows)
private def box27686_11_gram38_run0 : Option (Grid 12) := box27686_11_gram38_run0Rows.map Grid.ofRows
private theorem box27686_11_gram38_run0_eq : (box27686_11_gram37_left.bind (run row27686Orientation.signs 6 0x73a8879191739740a3717031)) = box27686_11_gram38_run0 := by decide +kernel

private theorem box27686_11_gram38_run : box27686_11_gram37_left.bind (run row27686Orientation.signs 6 0x73a8879191739740a3717031) = box27686_11_gram38_run0 :=
  box27686_11_gram38_run0_eq

def box27686_11_gram38 : Tree 12 := .close 6 0x73a8879191739740a3717031
private theorem box27686_11_gram38_checked : box27686_11_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram38_run (by decide +kernel)

private def box27686_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram37_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371))).map Grid.toRows)
private def box27686_11_gram39_run0 : Option (Grid 12) := box27686_11_gram39_run0Rows.map Grid.ofRows
private theorem box27686_11_gram39_run0_eq : (box27686_11_gram37_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371)) = box27686_11_gram39_run0 := by decide +kernel

private theorem box27686_11_gram39_run : box27686_11_gram37_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371) = box27686_11_gram39_run0 :=
  box27686_11_gram39_run0_eq

def box27686_11_gram39 : Tree 12 := .close 5 0x4173437143a7a471a371
private theorem box27686_11_gram39_checked : box27686_11_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram39_run (by decide +kernel)

def box27686_11_gram37 : Tree 12 := .split 0 0x0 1 7 (-136074157382388) box27686_11_gram38 box27686_11_gram39
private theorem box27686_11_gram37_checked : box27686_11_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram37_run box27686_11_gram37_left_eq box27686_11_gram37_right_eq box27686_11_gram38_checked box27686_11_gram39_checked

def box27686_11_gram35 : Tree 12 := .split 2 0x75a154a1 3 7 (-58167268498299) box27686_11_gram36 box27686_11_gram37
private theorem box27686_11_gram35_checked : box27686_11_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram35_run box27686_11_gram35_left_eq box27686_11_gram35_right_eq box27686_11_gram36_checked box27686_11_gram37_checked

private def box27686_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram34_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_11_gram40_run0 : Option (Grid 12) := box27686_11_gram40_run0Rows.map Grid.ofRows
private theorem box27686_11_gram40_run0_eq : (box27686_11_gram34_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_11_gram40_run0 := by decide +kernel

private theorem box27686_11_gram40_run : box27686_11_gram34_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_11_gram40_run0 :=
  box27686_11_gram40_run0_eq

private def box27686_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram40_run0 0 0 3 7 (-58167268498299) false).map Grid.toRows)
private def box27686_11_gram40_left : Option (Grid 12) := box27686_11_gram40_leftRows.map Grid.ofRows
private theorem box27686_11_gram40_left_eq : splitChild? row27686Orientation.signs box27686_11_gram40_run0 0 0 3 7 (-58167268498299) false = box27686_11_gram40_left := by decide +kernel

private def box27686_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram40_run0 0 0 3 7 (-58167268498299) true).map Grid.toRows)
private def box27686_11_gram40_right : Option (Grid 12) := box27686_11_gram40_rightRows.map Grid.ofRows
private theorem box27686_11_gram40_right_eq : splitChild? row27686Orientation.signs box27686_11_gram40_run0 0 0 3 7 (-58167268498299) true = box27686_11_gram40_right := by decide +kernel

private def box27686_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram40_left.bind (run row27686Orientation.signs 9 0x417343714391917397419174973173414375))).map Grid.toRows)
private def box27686_11_gram41_run0 : Option (Grid 12) := box27686_11_gram41_run0Rows.map Grid.ofRows
private theorem box27686_11_gram41_run0_eq : (box27686_11_gram40_left.bind (run row27686Orientation.signs 9 0x417343714391917397419174973173414375)) = box27686_11_gram41_run0 := by decide +kernel

private theorem box27686_11_gram41_run : box27686_11_gram40_left.bind (run row27686Orientation.signs 9 0x417343714391917397419174973173414375) = box27686_11_gram41_run0 :=
  box27686_11_gram41_run0_eq

def box27686_11_gram41 : Tree 12 := .close 9 0x417343714391917397419174973173414375
private theorem box27686_11_gram41_checked : box27686_11_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram41_run (by decide +kernel)

private theorem box27686_11_gram42_run : box27686_11_gram40_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram40_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram40_right

private def box27686_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram40_right 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram42_left : Option (Grid 12) := box27686_11_gram42_leftRows.map Grid.ofRows
private theorem box27686_11_gram42_left_eq : splitChild? row27686Orientation.signs box27686_11_gram40_right 0 0 1 7 (-136074157382388) false = box27686_11_gram42_left := by decide +kernel

private def box27686_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram40_right 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram42_right : Option (Grid 12) := box27686_11_gram42_rightRows.map Grid.ofRows
private theorem box27686_11_gram42_right_eq : splitChild? row27686Orientation.signs box27686_11_gram40_right 0 0 1 7 (-136074157382388) true = box27686_11_gram42_right := by decide +kernel

private def box27686_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram42_left.bind (run row27686Orientation.signs 7 0x73a88793983191739740a3717031))).map Grid.toRows)
private def box27686_11_gram43_run0 : Option (Grid 12) := box27686_11_gram43_run0Rows.map Grid.ofRows
private theorem box27686_11_gram43_run0_eq : (box27686_11_gram42_left.bind (run row27686Orientation.signs 7 0x73a88793983191739740a3717031)) = box27686_11_gram43_run0 := by decide +kernel

private theorem box27686_11_gram43_run : box27686_11_gram42_left.bind (run row27686Orientation.signs 7 0x73a88793983191739740a3717031) = box27686_11_gram43_run0 :=
  box27686_11_gram43_run0_eq

def box27686_11_gram43 : Tree 12 := .close 7 0x73a88793983191739740a3717031
private theorem box27686_11_gram43_checked : box27686_11_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram43_run (by decide +kernel)

private def box27686_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram42_right.bind (run row27686Orientation.signs 4 0x41734371437575a1))).map Grid.toRows)
private def box27686_11_gram44_run0 : Option (Grid 12) := box27686_11_gram44_run0Rows.map Grid.ofRows
private theorem box27686_11_gram44_run0_eq : (box27686_11_gram42_right.bind (run row27686Orientation.signs 4 0x41734371437575a1)) = box27686_11_gram44_run0 := by decide +kernel

private theorem box27686_11_gram44_run : box27686_11_gram42_right.bind (run row27686Orientation.signs 4 0x41734371437575a1) = box27686_11_gram44_run0 :=
  box27686_11_gram44_run0_eq

def box27686_11_gram44 : Tree 12 := .close 4 0x41734371437575a1
private theorem box27686_11_gram44_checked : box27686_11_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram44_run (by decide +kernel)

def box27686_11_gram42 : Tree 12 := .split 0 0x0 1 7 (-136074157382388) box27686_11_gram43 box27686_11_gram44
private theorem box27686_11_gram42_checked : box27686_11_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram42_run box27686_11_gram42_left_eq box27686_11_gram42_right_eq box27686_11_gram43_checked box27686_11_gram44_checked

def box27686_11_gram40 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-58167268498299) box27686_11_gram41 box27686_11_gram42
private theorem box27686_11_gram40_checked : box27686_11_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram40_run box27686_11_gram40_left_eq box27686_11_gram40_right_eq box27686_11_gram41_checked box27686_11_gram42_checked

def box27686_11_gram34 : Tree 12 := .split 2 0x54719741 1 10 (66143816184664) box27686_11_gram35 box27686_11_gram40
private theorem box27686_11_gram34_checked : box27686_11_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram34_run box27686_11_gram34_left_eq box27686_11_gram34_right_eq box27686_11_gram35_checked box27686_11_gram40_checked

def box27686_11_gram24 : Tree 12 := .split 0 0x0 1 7 (-159384271114962) box27686_11_gram25 box27686_11_gram34
private theorem box27686_11_gram24_checked : box27686_11_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram24_run box27686_11_gram24_left_eq box27686_11_gram24_right_eq box27686_11_gram25_checked box27686_11_gram34_checked

private theorem box27686_11_gram45_run : box27686_11_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram23_right

private def box27686_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram23_right 0 0 1 7 (-159384271114962) false).map Grid.toRows)
private def box27686_11_gram45_left : Option (Grid 12) := box27686_11_gram45_leftRows.map Grid.ofRows
private theorem box27686_11_gram45_left_eq : splitChild? row27686Orientation.signs box27686_11_gram23_right 0 0 1 7 (-159384271114962) false = box27686_11_gram45_left := by decide +kernel

private def box27686_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram23_right 0 0 1 7 (-159384271114962) true).map Grid.toRows)
private def box27686_11_gram45_right : Option (Grid 12) := box27686_11_gram45_rightRows.map Grid.ofRows
private theorem box27686_11_gram45_right_eq : splitChild? row27686Orientation.signs box27686_11_gram23_right 0 0 1 7 (-159384271114962) true = box27686_11_gram45_right := by decide +kernel

private def box27686_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram45_left.bind (run row27686Orientation.signs 20 0x21303210213032102130321021303210974092302130321095412130321021a75471327175317031))).map Grid.toRows)
private def box27686_11_gram46_run0 : Option (Grid 12) := box27686_11_gram46_run0Rows.map Grid.ofRows
private theorem box27686_11_gram46_run0_eq : (box27686_11_gram45_left.bind (run row27686Orientation.signs 20 0x21303210213032102130321021303210974092302130321095412130321021a75471327175317031)) = box27686_11_gram46_run0 := by decide +kernel

private theorem box27686_11_gram46_run : box27686_11_gram45_left.bind (run row27686Orientation.signs 20 0x21303210213032102130321021303210974092302130321095412130321021a75471327175317031) = box27686_11_gram46_run0 :=
  box27686_11_gram46_run0_eq

private def box27686_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram46_run0 0 0 1 10 (66369015439816) false).map Grid.toRows)
private def box27686_11_gram46_left : Option (Grid 12) := box27686_11_gram46_leftRows.map Grid.ofRows
private theorem box27686_11_gram46_left_eq : splitChild? row27686Orientation.signs box27686_11_gram46_run0 0 0 1 10 (66369015439816) false = box27686_11_gram46_left := by decide +kernel

private def box27686_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram46_run0 0 0 1 10 (66369015439816) true).map Grid.toRows)
private def box27686_11_gram46_right : Option (Grid 12) := box27686_11_gram46_rightRows.map Grid.ofRows
private theorem box27686_11_gram46_right_eq : splitChild? row27686Orientation.signs box27686_11_gram46_run0 0 0 1 10 (66369015439816) true = box27686_11_gram46_right := by decide +kernel

private def box27686_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram46_left.bind (run row27686Orientation.signs 23 0x90736073765375a170315321632052a76397609771a4a17496739073765375a1a471a271632071a4a45163216021))).map Grid.toRows)
private def box27686_11_gram47_run0 : Option (Grid 12) := box27686_11_gram47_run0Rows.map Grid.ofRows
private theorem box27686_11_gram47_run0_eq : (box27686_11_gram46_left.bind (run row27686Orientation.signs 23 0x90736073765375a170315321632052a76397609771a4a17496739073765375a1a471a271632071a4a45163216021)) = box27686_11_gram47_run0 := by decide +kernel

private theorem box27686_11_gram47_run : box27686_11_gram46_left.bind (run row27686Orientation.signs 23 0x90736073765375a170315321632052a76397609771a4a17496739073765375a1a471a271632071a4a45163216021) = box27686_11_gram47_run0 :=
  box27686_11_gram47_run0_eq

private def box27686_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram47_run0 0 0 3 7 (-10136038120407) false).map Grid.toRows)
private def box27686_11_gram47_left : Option (Grid 12) := box27686_11_gram47_leftRows.map Grid.ofRows
private theorem box27686_11_gram47_left_eq : splitChild? row27686Orientation.signs box27686_11_gram47_run0 0 0 3 7 (-10136038120407) false = box27686_11_gram47_left := by decide +kernel

private def box27686_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram47_run0 0 0 3 7 (-10136038120407) true).map Grid.toRows)
private def box27686_11_gram47_right : Option (Grid 12) := box27686_11_gram47_rightRows.map Grid.ofRows
private theorem box27686_11_gram47_right_eq : splitChild? row27686Orientation.signs box27686_11_gram47_run0 0 0 3 7 (-10136038120407) true = box27686_11_gram47_right := by decide +kernel

private def box27686_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram47_left.bind (run row27686Orientation.signs 32 0x82a78793957398538521974082a78793985340318521437082a78793957375639853403185215321637043709740713082a752a76397879396739573607375639853765375a1a271a2517031403185215321637043709740713082a752a76397a174879396739573607375639853765375a1a471a2717031403185215321637043709740713082a752a76397a1749673957360737563765375a1a471a271703140315321637043709740713052a76397a1749673907375a1a471a2717031974071307031))).map Grid.toRows)
private def box27686_11_gram48_run0 : Option (Grid 12) := box27686_11_gram48_run0Rows.map Grid.ofRows
private theorem box27686_11_gram48_run0_eq : (box27686_11_gram47_left.bind (run row27686Orientation.signs 32 0x82a78793957398538521974082a78793985340318521437082a78793957375639853403185215321637043709740713082a752a76397879396739573607375639853765375a1a271a2517031403185215321637043709740713082a752a76397a174879396739573607375639853765375a1a471a2717031403185215321637043709740713082a752a76397a1749673957360737563765375a1a471a271703140315321637043709740713052a76397a1749673907375a1a471a2717031974071307031)) = box27686_11_gram48_run0 := by decide +kernel

private def box27686_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram48_run0.bind (run row27686Orientation.signs 32 0x82a78793957398538521974082a78793985340318521437082a78793957375639853403185215321637043709740713082a752a76397879396739573607375639853765375a1a271a2517031403185215321637043709740713082a752a76397a174879396739573607375639853765375a1a471a2717031403185215321637043709740))).map Grid.toRows)
private def box27686_11_gram48_run32 : Option (Grid 12) := box27686_11_gram48_run32Rows.map Grid.ofRows
private theorem box27686_11_gram48_run32_eq : (box27686_11_gram48_run0.bind (run row27686Orientation.signs 32 0x82a78793957398538521974082a78793985340318521437082a78793957375639853403185215321637043709740713082a752a76397879396739573607375639853765375a1a271a2517031403185215321637043709740713082a752a76397a174879396739573607375639853765375a1a471a2717031403185215321637043709740)) = box27686_11_gram48_run32 := by decide +kernel

private def box27686_11_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram48_run32.bind (run row27686Orientation.signs 32 0x82a78793957398538521974082a78793985340318521437082a78793957375639853403185215321637043709740713082a752a763978793967395736073756398537653))).map Grid.toRows)
private def box27686_11_gram48_run64 : Option (Grid 12) := box27686_11_gram48_run64Rows.map Grid.ofRows
private theorem box27686_11_gram48_run64_eq : (box27686_11_gram48_run32.bind (run row27686Orientation.signs 32 0x82a78793957398538521974082a78793985340318521437082a78793957375639853403185215321637043709740713082a752a763978793967395736073756398537653)) = box27686_11_gram48_run64 := by decide +kernel

private def box27686_11_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram48_run64.bind (run row27686Orientation.signs 2 0x82a78793))).map Grid.toRows)
private def box27686_11_gram48_run96 : Option (Grid 12) := box27686_11_gram48_run96Rows.map Grid.ofRows
private theorem box27686_11_gram48_run96_eq : (box27686_11_gram48_run64.bind (run row27686Orientation.signs 2 0x82a78793)) = box27686_11_gram48_run96 := by decide +kernel

private theorem box27686_11_gram48_run : box27686_11_gram47_left.bind (run row27686Orientation.signs 98 0x82a78793957398538521974082a78793985340318521437082a78793957375639853403185215321637043709740713082a752a76397879396739573607375639853765375a1a271a2517031403185215321637043709740713082a752a76397a174879396739573607375639853765375a1a471a2717031403185215321637043709740713082a752a76397a1749673957360737563765375a1a471a271703140315321637043709740713052a76397a1749673907375a1a471a2717031974071307031) = box27686_11_gram48_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x82a78793957398538521974082a78793985340318521437082a78793957375639853403185215321637043709740713082a752a76397879396739573607375639853765375a1a271a2517031403185215321637043709740713082a752a76397a174879396739573607375639853765375a1a471a2717031403185215321637043709740713082a752a76397a1749673957360737563765375a1a471a271703140315321637043709740713052a76397a1749673907375a1a471a2717031974071307031 box27686_11_gram48_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x82a78793957398538521974082a78793985340318521437082a78793957375639853403185215321637043709740713082a752a76397879396739573607375639853765375a1a271a2517031403185215321637043709740713082a752a76397a174879396739573607375639853765375a1a471a2717031403185215321637043709740 box27686_11_gram48_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x82a78793957398538521974082a78793985340318521437082a78793957375639853403185215321637043709740713082a752a763978793967395736073756398537653 box27686_11_gram48_run64_eq (box27686_11_gram48_run96_eq)))

private def box27686_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram48_run96 0 0 1 10 (44458327207593) false).map Grid.toRows)
private def box27686_11_gram48_left : Option (Grid 12) := box27686_11_gram48_leftRows.map Grid.ofRows
private theorem box27686_11_gram48_left_eq : splitChild? row27686Orientation.signs box27686_11_gram48_run96 0 0 1 10 (44458327207593) false = box27686_11_gram48_left := by decide +kernel

private def box27686_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram48_run96 0 0 1 10 (44458327207593) true).map Grid.toRows)
private def box27686_11_gram48_right : Option (Grid 12) := box27686_11_gram48_rightRows.map Grid.ofRows
private theorem box27686_11_gram48_right_eq : splitChild? row27686Orientation.signs box27686_11_gram48_run96 0 0 1 10 (44458327207593) true = box27686_11_gram48_right := by decide +kernel

private def box27686_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram48_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_11_gram49_run0 : Option (Grid 12) := box27686_11_gram49_run0Rows.map Grid.ofRows
private theorem box27686_11_gram49_run0_eq : (box27686_11_gram48_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_11_gram49_run0 := by decide +kernel

private theorem box27686_11_gram49_run : box27686_11_gram48_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_11_gram49_run0 :=
  box27686_11_gram49_run0_eq

def box27686_11_gram49 : Tree 12 := .close 2 0x705275a1
private theorem box27686_11_gram49_checked : box27686_11_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram49_run (by decide +kernel)

private def box27686_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram48_right.bind (run row27686Orientation.signs 18 0x73a887939853a34185215321321082a752a721a771a487939573985375a1a471a2518521))).map Grid.toRows)
private def box27686_11_gram50_run0 : Option (Grid 12) := box27686_11_gram50_run0Rows.map Grid.ofRows
private theorem box27686_11_gram50_run0_eq : (box27686_11_gram48_right.bind (run row27686Orientation.signs 18 0x73a887939853a34185215321321082a752a721a771a487939573985375a1a471a2518521)) = box27686_11_gram50_run0 := by decide +kernel

private theorem box27686_11_gram50_run : box27686_11_gram48_right.bind (run row27686Orientation.signs 18 0x73a887939853a34185215321321082a752a721a771a487939573985375a1a471a2518521) = box27686_11_gram50_run0 :=
  box27686_11_gram50_run0_eq

def box27686_11_gram50 : Tree 12 := .close 18 0x73a887939853a34185215321321082a752a721a771a487939573985375a1a471a2518521
private theorem box27686_11_gram50_checked : box27686_11_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram50_run (by decide +kernel)

def box27686_11_gram48 : Tree 12 := .split 98 0x82a78793957398538521974082a78793985340318521437082a78793957375639853403185215321637043709740713082a752a76397879396739573607375639853765375a1a271a2517031403185215321637043709740713082a752a76397a174879396739573607375639853765375a1a471a2717031403185215321637043709740713082a752a76397a1749673957360737563765375a1a471a271703140315321637043709740713052a76397a1749673907375a1a471a2717031974071307031 1 10 (44458327207593) box27686_11_gram49 box27686_11_gram50
private theorem box27686_11_gram48_checked : box27686_11_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram48_run box27686_11_gram48_left_eq box27686_11_gram48_right_eq box27686_11_gram49_checked box27686_11_gram50_checked

private def box27686_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram47_right.bind (run row27686Orientation.signs 32 0xa297a98392739863a372635286a1a271a651a251a6217321532196709740713021306320321052a7a974a174617321739073607376536352615275a1a471a27132717031637097407130))).map Grid.toRows)
private def box27686_11_gram51_run0 : Option (Grid 12) := box27686_11_gram51_run0Rows.map Grid.ofRows
private theorem box27686_11_gram51_run0_eq : (box27686_11_gram47_right.bind (run row27686Orientation.signs 32 0xa297a98392739863a372635286a1a271a651a251a6217321532196709740713021306320321052a7a974a174617321739073607376536352615275a1a471a27132717031637097407130)) = box27686_11_gram51_run0 := by decide +kernel

private def box27686_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram51_run0.bind (run row27686Orientation.signs 5 0xa297a98392739863a372))).map Grid.toRows)
private def box27686_11_gram51_run32 : Option (Grid 12) := box27686_11_gram51_run32Rows.map Grid.ofRows
private theorem box27686_11_gram51_run32_eq : (box27686_11_gram51_run0.bind (run row27686Orientation.signs 5 0xa297a98392739863a372)) = box27686_11_gram51_run32 := by decide +kernel

private theorem box27686_11_gram51_run : box27686_11_gram47_right.bind (run row27686Orientation.signs 37 0xa297a98392739863a372635286a1a271a651a251a6217321532196709740713021306320321052a7a974a174617321739073607376536352615275a1a471a27132717031637097407130) = box27686_11_gram51_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa297a98392739863a372635286a1a271a651a251a6217321532196709740713021306320321052a7a974a174617321739073607376536352615275a1a471a27132717031637097407130 box27686_11_gram51_run0_eq (box27686_11_gram51_run32_eq)

def box27686_11_gram51 : Tree 12 := .close 37 0xa297a98392739863a372635286a1a271a651a251a6217321532196709740713021306320321052a7a974a174617321739073607376536352615275a1a471a27132717031637097407130
private theorem box27686_11_gram51_checked : box27686_11_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram51_run (by decide +kernel)

def box27686_11_gram47 : Tree 12 := .split 23 0x90736073765375a170315321632052a76397609771a4a17496739073765375a1a471a271632071a4a45163216021 3 7 (-10136038120407) box27686_11_gram48 box27686_11_gram51
private theorem box27686_11_gram47_checked : box27686_11_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram47_run box27686_11_gram47_left_eq box27686_11_gram47_right_eq box27686_11_gram48_checked box27686_11_gram51_checked

private def box27686_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram46_right.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_11_gram52_run0 : Option (Grid 12) := box27686_11_gram52_run0Rows.map Grid.ofRows
private theorem box27686_11_gram52_run0_eq : (box27686_11_gram46_right.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_11_gram52_run0 := by decide +kernel

private theorem box27686_11_gram52_run : box27686_11_gram46_right.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_11_gram52_run0 :=
  box27686_11_gram52_run0_eq

private def box27686_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram52_run0 0 0 3 7 (-10136038120407) false).map Grid.toRows)
private def box27686_11_gram52_left : Option (Grid 12) := box27686_11_gram52_leftRows.map Grid.ofRows
private theorem box27686_11_gram52_left_eq : splitChild? row27686Orientation.signs box27686_11_gram52_run0 0 0 3 7 (-10136038120407) false = box27686_11_gram52_left := by decide +kernel

private def box27686_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram52_run0 0 0 3 7 (-10136038120407) true).map Grid.toRows)
private def box27686_11_gram52_right : Option (Grid 12) := box27686_11_gram52_rightRows.map Grid.ofRows
private theorem box27686_11_gram52_right_eq : splitChild? row27686Orientation.signs box27686_11_gram52_run0 0 0 3 7 (-10136038120407) true = box27686_11_gram52_right := by decide +kernel

private def box27686_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram52_left.bind (run row27686Orientation.signs 8 0x9073a471703197407130907370317130))).map Grid.toRows)
private def box27686_11_gram53_run0 : Option (Grid 12) := box27686_11_gram53_run0Rows.map Grid.ofRows
private theorem box27686_11_gram53_run0_eq : (box27686_11_gram52_left.bind (run row27686Orientation.signs 8 0x9073a471703197407130907370317130)) = box27686_11_gram53_run0 := by decide +kernel

private theorem box27686_11_gram53_run : box27686_11_gram52_left.bind (run row27686Orientation.signs 8 0x9073a471703197407130907370317130) = box27686_11_gram53_run0 :=
  box27686_11_gram53_run0_eq

private def box27686_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram53_run0 0 0 1 10 (89566529544814) false).map Grid.toRows)
private def box27686_11_gram53_left : Option (Grid 12) := box27686_11_gram53_leftRows.map Grid.ofRows
private theorem box27686_11_gram53_left_eq : splitChild? row27686Orientation.signs box27686_11_gram53_run0 0 0 1 10 (89566529544814) false = box27686_11_gram53_left := by decide +kernel

private def box27686_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram53_run0 0 0 1 10 (89566529544814) true).map Grid.toRows)
private def box27686_11_gram53_right : Option (Grid 12) := box27686_11_gram53_rightRows.map Grid.ofRows
private theorem box27686_11_gram53_right_eq : splitChild? row27686Orientation.signs box27686_11_gram53_run0 0 0 1 10 (89566529544814) true = box27686_11_gram53_right := by decide +kernel

private def box27686_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram53_left.bind (run row27686Orientation.signs 11 0x90a7a094a983a341a041987087a3a471a071a3414370))).map Grid.toRows)
private def box27686_11_gram54_run0 : Option (Grid 12) := box27686_11_gram54_run0Rows.map Grid.ofRows
private theorem box27686_11_gram54_run0_eq : (box27686_11_gram53_left.bind (run row27686Orientation.signs 11 0x90a7a094a983a341a041987087a3a471a071a3414370)) = box27686_11_gram54_run0 := by decide +kernel

private theorem box27686_11_gram54_run : box27686_11_gram53_left.bind (run row27686Orientation.signs 11 0x90a7a094a983a341a041987087a3a471a071a3414370) = box27686_11_gram54_run0 :=
  box27686_11_gram54_run0_eq

def box27686_11_gram54 : Tree 12 := .close 11 0x90a7a094a983a341a041987087a3a471a071a3414370
private theorem box27686_11_gram54_checked : box27686_11_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram54_run (by decide +kernel)

private def box27686_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram53_right.bind (run row27686Orientation.signs 9 0x73a88793987087a380a3a341a041a4714370))).map Grid.toRows)
private def box27686_11_gram55_run0 : Option (Grid 12) := box27686_11_gram55_run0Rows.map Grid.ofRows
private theorem box27686_11_gram55_run0_eq : (box27686_11_gram53_right.bind (run row27686Orientation.signs 9 0x73a88793987087a380a3a341a041a4714370)) = box27686_11_gram55_run0 := by decide +kernel

private theorem box27686_11_gram55_run : box27686_11_gram53_right.bind (run row27686Orientation.signs 9 0x73a88793987087a380a3a341a041a4714370) = box27686_11_gram55_run0 :=
  box27686_11_gram55_run0_eq

def box27686_11_gram55 : Tree 12 := .close 9 0x73a88793987087a380a3a341a041a4714370
private theorem box27686_11_gram55_checked : box27686_11_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram55_run (by decide +kernel)

def box27686_11_gram53 : Tree 12 := .split 8 0x9073a471703197407130907370317130 1 10 (89566529544814) box27686_11_gram54 box27686_11_gram55
private theorem box27686_11_gram53_checked : box27686_11_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram53_run box27686_11_gram53_left_eq box27686_11_gram53_right_eq box27686_11_gram54_checked box27686_11_gram55_checked

private def box27686_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram52_right.bind (run row27686Orientation.signs 21 0x73a88793a372a27198217321213032109174927397408230713021303210917321739073327170317130))).map Grid.toRows)
private def box27686_11_gram56_run0 : Option (Grid 12) := box27686_11_gram56_run0Rows.map Grid.ofRows
private theorem box27686_11_gram56_run0_eq : (box27686_11_gram52_right.bind (run row27686Orientation.signs 21 0x73a88793a372a27198217321213032109174927397408230713021303210917321739073327170317130)) = box27686_11_gram56_run0 := by decide +kernel

private theorem box27686_11_gram56_run : box27686_11_gram52_right.bind (run row27686Orientation.signs 21 0x73a88793a372a27198217321213032109174927397408230713021303210917321739073327170317130) = box27686_11_gram56_run0 :=
  box27686_11_gram56_run0_eq

def box27686_11_gram56 : Tree 12 := .close 21 0x73a88793a372a27198217321213032109174927397408230713021303210917321739073327170317130
private theorem box27686_11_gram56_checked : box27686_11_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram56_run (by decide +kernel)

def box27686_11_gram52 : Tree 12 := .split 2 0xa974a471 3 7 (-10136038120407) box27686_11_gram53 box27686_11_gram56
private theorem box27686_11_gram52_checked : box27686_11_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram52_run box27686_11_gram52_left_eq box27686_11_gram52_right_eq box27686_11_gram53_checked box27686_11_gram56_checked

def box27686_11_gram46 : Tree 12 := .split 20 0x21303210213032102130321021303210974092302130321095412130321021a75471327175317031 1 10 (66369015439816) box27686_11_gram47 box27686_11_gram52
private theorem box27686_11_gram46_checked : box27686_11_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram46_run box27686_11_gram46_left_eq box27686_11_gram46_right_eq box27686_11_gram47_checked box27686_11_gram52_checked

private theorem box27686_11_gram57_run : box27686_11_gram45_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram45_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram45_right

private def box27686_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram45_right 0 0 1 10 (66143816184664) false).map Grid.toRows)
private def box27686_11_gram57_left : Option (Grid 12) := box27686_11_gram57_leftRows.map Grid.ofRows
private theorem box27686_11_gram57_left_eq : splitChild? row27686Orientation.signs box27686_11_gram45_right 0 0 1 10 (66143816184664) false = box27686_11_gram57_left := by decide +kernel

private def box27686_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram45_right 0 0 1 10 (66143816184664) true).map Grid.toRows)
private def box27686_11_gram57_right : Option (Grid 12) := box27686_11_gram57_rightRows.map Grid.ofRows
private theorem box27686_11_gram57_right_eq : splitChild? row27686Orientation.signs box27686_11_gram45_right 0 0 1 10 (66143816184664) true = box27686_11_gram57_right := by decide +kernel

private theorem box27686_11_gram58_run : box27686_11_gram57_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram57_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram57_left

private def box27686_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram57_left 0 0 3 7 (-10136038120407) false).map Grid.toRows)
private def box27686_11_gram58_left : Option (Grid 12) := box27686_11_gram58_leftRows.map Grid.ofRows
private theorem box27686_11_gram58_left_eq : splitChild? row27686Orientation.signs box27686_11_gram57_left 0 0 3 7 (-10136038120407) false = box27686_11_gram58_left := by decide +kernel

private def box27686_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram57_left 0 0 3 7 (-10136038120407) true).map Grid.toRows)
private def box27686_11_gram58_right : Option (Grid 12) := box27686_11_gram58_rightRows.map Grid.ofRows
private theorem box27686_11_gram58_right_eq : splitChild? row27686Orientation.signs box27686_11_gram57_left 0 0 3 7 (-10136038120407) true = box27686_11_gram58_right := by decide +kernel

private theorem box27686_11_gram59_run : box27686_11_gram58_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram58_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram58_left

private def box27686_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram58_left 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram59_left : Option (Grid 12) := box27686_11_gram59_leftRows.map Grid.ofRows
private theorem box27686_11_gram59_left_eq : splitChild? row27686Orientation.signs box27686_11_gram58_left 0 0 1 7 (-136074157382388) false = box27686_11_gram59_left := by decide +kernel

private def box27686_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram58_left 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram59_right : Option (Grid 12) := box27686_11_gram59_rightRows.map Grid.ofRows
private theorem box27686_11_gram59_right_eq : splitChild? row27686Orientation.signs box27686_11_gram58_left 0 0 1 7 (-136074157382388) true = box27686_11_gram59_right := by decide +kernel

private def box27686_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram59_left.bind (run row27686Orientation.signs 10 0x73a88793a3414391983191739740a47197417031))).map Grid.toRows)
private def box27686_11_gram60_run0 : Option (Grid 12) := box27686_11_gram60_run0Rows.map Grid.ofRows
private theorem box27686_11_gram60_run0_eq : (box27686_11_gram59_left.bind (run row27686Orientation.signs 10 0x73a88793a3414391983191739740a47197417031)) = box27686_11_gram60_run0 := by decide +kernel

private theorem box27686_11_gram60_run : box27686_11_gram59_left.bind (run row27686Orientation.signs 10 0x73a88793a3414391983191739740a47197417031) = box27686_11_gram60_run0 :=
  box27686_11_gram60_run0_eq

def box27686_11_gram60 : Tree 12 := .close 10 0x73a88793a3414391983191739740a47197417031
private theorem box27686_11_gram60_checked : box27686_11_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram60_run (by decide +kernel)

private def box27686_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram59_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_11_gram61_run0 : Option (Grid 12) := box27686_11_gram61_run0Rows.map Grid.ofRows
private theorem box27686_11_gram61_run0_eq : (box27686_11_gram59_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_11_gram61_run0 := by decide +kernel

private theorem box27686_11_gram61_run : box27686_11_gram59_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_11_gram61_run0 :=
  box27686_11_gram61_run0_eq

private def box27686_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram61_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram61_left : Option (Grid 12) := box27686_11_gram61_leftRows.map Grid.ofRows
private theorem box27686_11_gram61_left_eq : splitChild? row27686Orientation.signs box27686_11_gram61_run0 0 0 1 10 (42833702452090) false = box27686_11_gram61_left := by decide +kernel

private def box27686_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram61_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram61_right : Option (Grid 12) := box27686_11_gram61_rightRows.map Grid.ofRows
private theorem box27686_11_gram61_right_eq : splitChild? row27686Orientation.signs box27686_11_gram61_run0 0 0 1 10 (42833702452090) true = box27686_11_gram61_right := by decide +kernel

private def box27686_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram61_left.bind (run row27686Orientation.signs 21 0x987387a19740981091a487a380a3a983a08380919741a341a0419831403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_11_gram62_run0 : Option (Grid 12) := box27686_11_gram62_run0Rows.map Grid.ofRows
private theorem box27686_11_gram62_run0_eq : (box27686_11_gram61_left.bind (run row27686Orientation.signs 21 0x987387a19740981091a487a380a3a983a08380919741a341a0419831403191434371437575a154a1a471)) = box27686_11_gram62_run0 := by decide +kernel

private theorem box27686_11_gram62_run : box27686_11_gram61_left.bind (run row27686Orientation.signs 21 0x987387a19740981091a487a380a3a983a08380919741a341a0419831403191434371437575a154a1a471) = box27686_11_gram62_run0 :=
  box27686_11_gram62_run0_eq

def box27686_11_gram62 : Tree 12 := .close 21 0x987387a19740981091a487a380a3a983a08380919741a341a0419831403191434371437575a154a1a471
private theorem box27686_11_gram62_checked : box27686_11_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram62_run (by decide +kernel)

private def box27686_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram61_right.bind (run row27686Orientation.signs 17 0x987387a19740981087a380a3a08380919741a341a04191434371437575a154a1a471))).map Grid.toRows)
private def box27686_11_gram63_run0 : Option (Grid 12) := box27686_11_gram63_run0Rows.map Grid.ofRows
private theorem box27686_11_gram63_run0_eq : (box27686_11_gram61_right.bind (run row27686Orientation.signs 17 0x987387a19740981087a380a3a08380919741a341a04191434371437575a154a1a471)) = box27686_11_gram63_run0 := by decide +kernel

private theorem box27686_11_gram63_run : box27686_11_gram61_right.bind (run row27686Orientation.signs 17 0x987387a19740981087a380a3a08380919741a341a04191434371437575a154a1a471) = box27686_11_gram63_run0 :=
  box27686_11_gram63_run0_eq

def box27686_11_gram63 : Tree 12 := .close 17 0x987387a19740981087a380a3a08380919741a341a04191434371437575a154a1a471
private theorem box27686_11_gram63_checked : box27686_11_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram63_run (by decide +kernel)

def box27686_11_gram61 : Tree 12 := .split 1 0x7031 1 10 (42833702452090) box27686_11_gram62 box27686_11_gram63
private theorem box27686_11_gram61_checked : box27686_11_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram61_run box27686_11_gram61_left_eq box27686_11_gram61_right_eq box27686_11_gram62_checked box27686_11_gram63_checked

def box27686_11_gram59 : Tree 12 := .split 0 0x0 1 7 (-136074157382388) box27686_11_gram60 box27686_11_gram61
private theorem box27686_11_gram59_checked : box27686_11_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram59_run box27686_11_gram59_left_eq box27686_11_gram59_right_eq box27686_11_gram60_checked box27686_11_gram61_checked

private theorem box27686_11_gram64_run : box27686_11_gram58_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram58_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram58_right

private def box27686_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram58_right 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram64_left : Option (Grid 12) := box27686_11_gram64_leftRows.map Grid.ofRows
private theorem box27686_11_gram64_left_eq : splitChild? row27686Orientation.signs box27686_11_gram58_right 0 0 1 7 (-136074157382388) false = box27686_11_gram64_left := by decide +kernel

private def box27686_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram58_right 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram64_right : Option (Grid 12) := box27686_11_gram64_rightRows.map Grid.ofRows
private theorem box27686_11_gram64_right_eq : splitChild? row27686Orientation.signs box27686_11_gram58_right 0 0 1 7 (-136074157382388) true = box27686_11_gram64_right := by decide +kernel

private def box27686_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram64_left.bind (run row27686Orientation.signs 21 0x637097406097917340319670632032106097217390737653437143709740632075a1a471327197417031))).map Grid.toRows)
private def box27686_11_gram65_run0 : Option (Grid 12) := box27686_11_gram65_run0Rows.map Grid.ofRows
private theorem box27686_11_gram65_run0_eq : (box27686_11_gram64_left.bind (run row27686Orientation.signs 21 0x637097406097917340319670632032106097217390737653437143709740632075a1a471327197417031)) = box27686_11_gram65_run0 := by decide +kernel

private theorem box27686_11_gram65_run : box27686_11_gram64_left.bind (run row27686Orientation.signs 21 0x637097406097917340319670632032106097217390737653437143709740632075a1a471327197417031) = box27686_11_gram65_run0 :=
  box27686_11_gram65_run0_eq

private def box27686_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram65_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram65_left : Option (Grid 12) := box27686_11_gram65_leftRows.map Grid.ofRows
private theorem box27686_11_gram65_left_eq : splitChild? row27686Orientation.signs box27686_11_gram65_run0 0 0 1 10 (42833702452090) false = box27686_11_gram65_left := by decide +kernel

private def box27686_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram65_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram65_right : Option (Grid 12) := box27686_11_gram65_rightRows.map Grid.ofRows
private theorem box27686_11_gram65_right_eq : splitChild? row27686Orientation.signs box27686_11_gram65_run0 0 0 1 10 (42833702452090) true = box27686_11_gram65_right := by decide +kernel

private def box27686_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram65_left.bind (run row27686Orientation.signs 21 0x73a88793986386a1a6516370639761a5a6759673617375637653a3416370639760976375765375a1a471))).map Grid.toRows)
private def box27686_11_gram66_run0 : Option (Grid 12) := box27686_11_gram66_run0Rows.map Grid.ofRows
private theorem box27686_11_gram66_run0_eq : (box27686_11_gram65_left.bind (run row27686Orientation.signs 21 0x73a88793986386a1a6516370639761a5a6759673617375637653a3416370639760976375765375a1a471)) = box27686_11_gram66_run0 := by decide +kernel

private theorem box27686_11_gram66_run : box27686_11_gram65_left.bind (run row27686Orientation.signs 21 0x73a88793986386a1a6516370639761a5a6759673617375637653a3416370639760976375765375a1a471) = box27686_11_gram66_run0 :=
  box27686_11_gram66_run0_eq

def box27686_11_gram66 : Tree 12 := .close 21 0x73a88793986386a1a6516370639761a5a6759673617375637653a3416370639760976375765375a1a471
private theorem box27686_11_gram66_checked : box27686_11_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram66_run (by decide +kernel)

private def box27686_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_11_gram67_run0 : Option (Grid 12) := box27686_11_gram67_run0Rows.map Grid.ofRows
private theorem box27686_11_gram67_run0_eq : (box27686_11_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_11_gram67_run0 := by decide +kernel

private theorem box27686_11_gram67_run : box27686_11_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_11_gram67_run0 :=
  box27686_11_gram67_run0_eq

def box27686_11_gram67 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_11_gram67_checked : box27686_11_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram67_run (by decide +kernel)

def box27686_11_gram65 : Tree 12 := .split 21 0x637097406097917340319670632032106097217390737653437143709740632075a1a471327197417031 1 10 (42833702452090) box27686_11_gram66 box27686_11_gram67
private theorem box27686_11_gram65_checked : box27686_11_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram65_run box27686_11_gram65_left_eq box27686_11_gram65_right_eq box27686_11_gram66_checked box27686_11_gram67_checked

private def box27686_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_11_gram68_run0 : Option (Grid 12) := box27686_11_gram68_run0Rows.map Grid.ofRows
private theorem box27686_11_gram68_run0_eq : (box27686_11_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_11_gram68_run0 := by decide +kernel

private theorem box27686_11_gram68_run : box27686_11_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_11_gram68_run0 :=
  box27686_11_gram68_run0_eq

private def box27686_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram68_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram68_left : Option (Grid 12) := box27686_11_gram68_leftRows.map Grid.ofRows
private theorem box27686_11_gram68_left_eq : splitChild? row27686Orientation.signs box27686_11_gram68_run0 0 0 1 10 (42833702452090) false = box27686_11_gram68_left := by decide +kernel

private def box27686_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram68_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram68_right : Option (Grid 12) := box27686_11_gram68_rightRows.map Grid.ofRows
private theorem box27686_11_gram68_right_eq : splitChild? row27686Orientation.signs box27686_11_gram68_run0 0 0 1 10 (42833702452090) true = box27686_11_gram68_right := by decide +kernel

private def box27686_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_11_gram69_run0 : Option (Grid 12) := box27686_11_gram69_run0Rows.map Grid.ofRows
private theorem box27686_11_gram69_run0_eq : (box27686_11_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_11_gram69_run0 := by decide +kernel

private theorem box27686_11_gram69_run : box27686_11_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_11_gram69_run0 :=
  box27686_11_gram69_run0_eq

private def box27686_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram69_run0 0 0 3 7 (1871769474066) false).map Grid.toRows)
private def box27686_11_gram69_left : Option (Grid 12) := box27686_11_gram69_leftRows.map Grid.ofRows
private theorem box27686_11_gram69_left_eq : splitChild? row27686Orientation.signs box27686_11_gram69_run0 0 0 3 7 (1871769474066) false = box27686_11_gram69_left := by decide +kernel

private def box27686_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram69_run0 0 0 3 7 (1871769474066) true).map Grid.toRows)
private def box27686_11_gram69_right : Option (Grid 12) := box27686_11_gram69_rightRows.map Grid.ofRows
private theorem box27686_11_gram69_right_eq : splitChild? row27686Orientation.signs box27686_11_gram69_run0 0 0 3 7 (1871769474066) true = box27686_11_gram69_right := by decide +kernel

private def box27686_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a3419740a37143717031))).map Grid.toRows)
private def box27686_11_gram70_run0 : Option (Grid 12) := box27686_11_gram70_run0Rows.map Grid.ofRows
private theorem box27686_11_gram70_run0_eq : (box27686_11_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a3419740a37143717031)) = box27686_11_gram70_run0 := by decide +kernel

private theorem box27686_11_gram70_run : box27686_11_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a3419740a37143717031) = box27686_11_gram70_run0 :=
  box27686_11_gram70_run0_eq

def box27686_11_gram70 : Tree 12 := .close 10 0x987387a1987187a39173a3419740a37143717031
private theorem box27686_11_gram70_checked : box27686_11_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram70_run (by decide +kernel)

private def box27686_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram69_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031))).map Grid.toRows)
private def box27686_11_gram71_run0 : Option (Grid 12) := box27686_11_gram71_run0Rows.map Grid.ofRows
private theorem box27686_11_gram71_run0_eq : (box27686_11_gram69_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031)) = box27686_11_gram71_run0 := by decide +kernel

private theorem box27686_11_gram71_run : box27686_11_gram69_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031) = box27686_11_gram71_run0 :=
  box27686_11_gram71_run0_eq

def box27686_11_gram71 : Tree 12 := .close 9 0x987387a19871974087a3a341a37143717031
private theorem box27686_11_gram71_checked : box27686_11_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram71_run (by decide +kernel)

def box27686_11_gram69 : Tree 12 := .split 3 0x437575a154a1 3 7 (1871769474066) box27686_11_gram70 box27686_11_gram71
private theorem box27686_11_gram69_checked : box27686_11_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram69_run box27686_11_gram69_left_eq box27686_11_gram69_right_eq box27686_11_gram70_checked box27686_11_gram71_checked

private def box27686_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram68_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a39741a34191434371435154a1a471))).map Grid.toRows)
private def box27686_11_gram72_run0 : Option (Grid 12) := box27686_11_gram72_run0Rows.map Grid.ofRows
private theorem box27686_11_gram72_run0_eq : (box27686_11_gram68_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a39741a34191434371435154a1a471)) = box27686_11_gram72_run0 := by decide +kernel

private theorem box27686_11_gram72_run : box27686_11_gram68_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a39741a34191434371435154a1a471) = box27686_11_gram72_run0 :=
  box27686_11_gram72_run0_eq

def box27686_11_gram72 : Tree 12 := .close 12 0x987387a19871974087a39741a34191434371435154a1a471
private theorem box27686_11_gram72_checked : box27686_11_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram72_run (by decide +kernel)

def box27686_11_gram68 : Tree 12 := .split 3 0x547197417031 1 10 (42833702452090) box27686_11_gram69 box27686_11_gram72
private theorem box27686_11_gram68_checked : box27686_11_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram64_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram68_run box27686_11_gram68_left_eq box27686_11_gram68_right_eq box27686_11_gram69_checked box27686_11_gram72_checked

def box27686_11_gram64 : Tree 12 := .split 0 0x0 1 7 (-136074157382388) box27686_11_gram65 box27686_11_gram68
private theorem box27686_11_gram64_checked : box27686_11_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram64_run box27686_11_gram64_left_eq box27686_11_gram64_right_eq box27686_11_gram65_checked box27686_11_gram68_checked

def box27686_11_gram58 : Tree 12 := .split 0 0x0 3 7 (-10136038120407) box27686_11_gram59 box27686_11_gram64
private theorem box27686_11_gram58_checked : box27686_11_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram58_run box27686_11_gram58_left_eq box27686_11_gram58_right_eq box27686_11_gram59_checked box27686_11_gram64_checked

private theorem box27686_11_gram73_run : box27686_11_gram57_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram57_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram57_right

private def box27686_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram57_right 0 0 3 7 (-10136038120407) false).map Grid.toRows)
private def box27686_11_gram73_left : Option (Grid 12) := box27686_11_gram73_leftRows.map Grid.ofRows
private theorem box27686_11_gram73_left_eq : splitChild? row27686Orientation.signs box27686_11_gram57_right 0 0 3 7 (-10136038120407) false = box27686_11_gram73_left := by decide +kernel

private def box27686_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram57_right 0 0 3 7 (-10136038120407) true).map Grid.toRows)
private def box27686_11_gram73_right : Option (Grid 12) := box27686_11_gram73_rightRows.map Grid.ofRows
private theorem box27686_11_gram73_right_eq : splitChild? row27686Orientation.signs box27686_11_gram57_right 0 0 3 7 (-10136038120407) true = box27686_11_gram73_right := by decide +kernel

private theorem box27686_11_gram74_run : box27686_11_gram73_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram73_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram73_left

private def box27686_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram73_left 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram74_left : Option (Grid 12) := box27686_11_gram74_leftRows.map Grid.ofRows
private theorem box27686_11_gram74_left_eq : splitChild? row27686Orientation.signs box27686_11_gram73_left 0 0 1 7 (-136074157382388) false = box27686_11_gram74_left := by decide +kernel

private def box27686_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram73_left 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram74_right : Option (Grid 12) := box27686_11_gram74_rightRows.map Grid.ofRows
private theorem box27686_11_gram74_right_eq : splitChild? row27686Orientation.signs box27686_11_gram73_left 0 0 1 7 (-136074157382388) true = box27686_11_gram74_right := by decide +kernel

private def box27686_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram74_left.bind (run row27686Orientation.signs 18 0x98318793917380919831974091404031a9749173907343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_11_gram75_run0 : Option (Grid 12) := box27686_11_gram75_run0Rows.map Grid.ofRows
private theorem box27686_11_gram75_run0_eq : (box27686_11_gram74_left.bind (run row27686Orientation.signs 18 0x98318793917380919831974091404031a9749173907343714351974054a1a47197417031)) = box27686_11_gram75_run0 := by decide +kernel

private theorem box27686_11_gram75_run : box27686_11_gram74_left.bind (run row27686Orientation.signs 18 0x98318793917380919831974091404031a9749173907343714351974054a1a47197417031) = box27686_11_gram75_run0 :=
  box27686_11_gram75_run0_eq

private def box27686_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram75_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram75_left : Option (Grid 12) := box27686_11_gram75_leftRows.map Grid.ofRows
private theorem box27686_11_gram75_left_eq : splitChild? row27686Orientation.signs box27686_11_gram75_run0 0 0 1 10 (89453929917238) false = box27686_11_gram75_left := by decide +kernel

private def box27686_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram75_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram75_right : Option (Grid 12) := box27686_11_gram75_rightRows.map Grid.ofRows
private theorem box27686_11_gram75_right_eq : splitChild? row27686Orientation.signs box27686_11_gram75_run0 0 0 1 10 (89453929917238) true = box27686_11_gram75_right := by decide +kernel

private def box27686_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram75_left.bind (run row27686Orientation.signs 2 0x73a8a341))).map Grid.toRows)
private def box27686_11_gram76_run0 : Option (Grid 12) := box27686_11_gram76_run0Rows.map Grid.ofRows
private theorem box27686_11_gram76_run0_eq : (box27686_11_gram75_left.bind (run row27686Orientation.signs 2 0x73a8a341)) = box27686_11_gram76_run0 := by decide +kernel

private theorem box27686_11_gram76_run : box27686_11_gram75_left.bind (run row27686Orientation.signs 2 0x73a8a341) = box27686_11_gram76_run0 :=
  box27686_11_gram76_run0_eq

def box27686_11_gram76 : Tree 12 := .close 2 0x73a8a341
private theorem box27686_11_gram76_checked : box27686_11_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram76_run (by decide +kernel)

private def box27686_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram75_right.bind (run row27686Orientation.signs 16 0xa09790a470a4a094a9839073a341a04197a0a490a094a983a083a471a341a041))).map Grid.toRows)
private def box27686_11_gram77_run0 : Option (Grid 12) := box27686_11_gram77_run0Rows.map Grid.ofRows
private theorem box27686_11_gram77_run0_eq : (box27686_11_gram75_right.bind (run row27686Orientation.signs 16 0xa09790a470a4a094a9839073a341a04197a0a490a094a983a083a471a341a041)) = box27686_11_gram77_run0 := by decide +kernel

private theorem box27686_11_gram77_run : box27686_11_gram75_right.bind (run row27686Orientation.signs 16 0xa09790a470a4a094a9839073a341a04197a0a490a094a983a083a471a341a041) = box27686_11_gram77_run0 :=
  box27686_11_gram77_run0_eq

def box27686_11_gram77 : Tree 12 := .close 16 0xa09790a470a4a094a9839073a341a04197a0a490a094a983a083a471a341a041
private theorem box27686_11_gram77_checked : box27686_11_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram77_run (by decide +kernel)

def box27686_11_gram75 : Tree 12 := .split 18 0x98318793917380919831974091404031a9749173907343714351974054a1a47197417031 1 10 (89453929917238) box27686_11_gram76 box27686_11_gram77
private theorem box27686_11_gram75_checked : box27686_11_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram75_run box27686_11_gram75_left_eq box27686_11_gram75_right_eq box27686_11_gram76_checked box27686_11_gram77_checked

private def box27686_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram74_right.bind (run row27686Orientation.signs 13 0x809198319173974040314371a941437575a154a1a47197417031))).map Grid.toRows)
private def box27686_11_gram78_run0 : Option (Grid 12) := box27686_11_gram78_run0Rows.map Grid.ofRows
private theorem box27686_11_gram78_run0_eq : (box27686_11_gram74_right.bind (run row27686Orientation.signs 13 0x809198319173974040314371a941437575a154a1a47197417031)) = box27686_11_gram78_run0 := by decide +kernel

private theorem box27686_11_gram78_run : box27686_11_gram74_right.bind (run row27686Orientation.signs 13 0x809198319173974040314371a941437575a154a1a47197417031) = box27686_11_gram78_run0 :=
  box27686_11_gram78_run0_eq

private def box27686_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram78_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram78_left : Option (Grid 12) := box27686_11_gram78_leftRows.map Grid.ofRows
private theorem box27686_11_gram78_left_eq : splitChild? row27686Orientation.signs box27686_11_gram78_run0 0 0 1 10 (89453929917238) false = box27686_11_gram78_left := by decide +kernel

private def box27686_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram78_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram78_right : Option (Grid 12) := box27686_11_gram78_rightRows.map Grid.ofRows
private theorem box27686_11_gram78_right_eq : splitChild? row27686Orientation.signs box27686_11_gram78_run0 0 0 1 10 (89453929917238) true = box27686_11_gram78_right := by decide +kernel

private def box27686_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram78_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_11_gram79_run0 : Option (Grid 12) := box27686_11_gram79_run0Rows.map Grid.ofRows
private theorem box27686_11_gram79_run0_eq : (box27686_11_gram78_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_11_gram79_run0 := by decide +kernel

private theorem box27686_11_gram79_run : box27686_11_gram78_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_11_gram79_run0 :=
  box27686_11_gram79_run0_eq

def box27686_11_gram79 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_11_gram79_checked : box27686_11_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram79_run (by decide +kernel)

private def box27686_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram78_right.bind (run row27686Orientation.signs 19 0x81748493987397a187a1981087a380a3a983a083a341a041a490a940a983a083a471a341a041))).map Grid.toRows)
private def box27686_11_gram80_run0 : Option (Grid 12) := box27686_11_gram80_run0Rows.map Grid.ofRows
private theorem box27686_11_gram80_run0_eq : (box27686_11_gram78_right.bind (run row27686Orientation.signs 19 0x81748493987397a187a1981087a380a3a983a083a341a041a490a940a983a083a471a341a041)) = box27686_11_gram80_run0 := by decide +kernel

private theorem box27686_11_gram80_run : box27686_11_gram78_right.bind (run row27686Orientation.signs 19 0x81748493987397a187a1981087a380a3a983a083a341a041a490a940a983a083a471a341a041) = box27686_11_gram80_run0 :=
  box27686_11_gram80_run0_eq

def box27686_11_gram80 : Tree 12 := .close 19 0x81748493987397a187a1981087a380a3a983a083a341a041a490a940a983a083a471a341a041
private theorem box27686_11_gram80_checked : box27686_11_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram80_run (by decide +kernel)

def box27686_11_gram78 : Tree 12 := .split 13 0x809198319173974040314371a941437575a154a1a47197417031 1 10 (89453929917238) box27686_11_gram79 box27686_11_gram80
private theorem box27686_11_gram78_checked : box27686_11_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram74_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram78_run box27686_11_gram78_left_eq box27686_11_gram78_right_eq box27686_11_gram79_checked box27686_11_gram80_checked

def box27686_11_gram74 : Tree 12 := .split 0 0x0 1 7 (-136074157382388) box27686_11_gram75 box27686_11_gram78
private theorem box27686_11_gram74_checked : box27686_11_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram73_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram74_run box27686_11_gram74_left_eq box27686_11_gram74_right_eq box27686_11_gram75_checked box27686_11_gram78_checked

private theorem box27686_11_gram81_run : box27686_11_gram73_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram73_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram73_right

private def box27686_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram73_right 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram81_left : Option (Grid 12) := box27686_11_gram81_leftRows.map Grid.ofRows
private theorem box27686_11_gram81_left_eq : splitChild? row27686Orientation.signs box27686_11_gram73_right 0 0 1 7 (-136074157382388) false = box27686_11_gram81_left := by decide +kernel

private def box27686_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram73_right 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram81_right : Option (Grid 12) := box27686_11_gram81_rightRows.map Grid.ofRows
private theorem box27686_11_gram81_right_eq : splitChild? row27686Orientation.signs box27686_11_gram73_right 0 0 1 7 (-136074157382388) true = box27686_11_gram81_right := by decide +kernel

private def box27686_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram81_left.bind (run row27686Orientation.signs 11 0x91739740907340314371a94143709740a47197417031))).map Grid.toRows)
private def box27686_11_gram82_run0 : Option (Grid 12) := box27686_11_gram82_run0Rows.map Grid.ofRows
private theorem box27686_11_gram82_run0_eq : (box27686_11_gram81_left.bind (run row27686Orientation.signs 11 0x91739740907340314371a94143709740a47197417031)) = box27686_11_gram82_run0 := by decide +kernel

private theorem box27686_11_gram82_run : box27686_11_gram81_left.bind (run row27686Orientation.signs 11 0x91739740907340314371a94143709740a47197417031) = box27686_11_gram82_run0 :=
  box27686_11_gram82_run0_eq

private def box27686_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram82_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram82_left : Option (Grid 12) := box27686_11_gram82_leftRows.map Grid.ofRows
private theorem box27686_11_gram82_left_eq : splitChild? row27686Orientation.signs box27686_11_gram82_run0 0 0 1 10 (89453929917238) false = box27686_11_gram82_left := by decide +kernel

private def box27686_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram82_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram82_right : Option (Grid 12) := box27686_11_gram82_rightRows.map Grid.ofRows
private theorem box27686_11_gram82_right_eq : splitChild? row27686Orientation.signs box27686_11_gram82_run0 0 0 1 10 (89453929917238) true = box27686_11_gram82_right := by decide +kernel

private def box27686_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram82_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_11_gram83_run0 : Option (Grid 12) := box27686_11_gram83_run0Rows.map Grid.ofRows
private theorem box27686_11_gram83_run0_eq : (box27686_11_gram82_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_11_gram83_run0 := by decide +kernel

private theorem box27686_11_gram83_run : box27686_11_gram82_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_11_gram83_run0 :=
  box27686_11_gram83_run0_eq

def box27686_11_gram83 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_11_gram83_checked : box27686_11_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram83_run (by decide +kernel)

private def box27686_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram82_right.bind (run row27686Orientation.signs 21 0xa094a983a341a490987080a98793a98380739870a94087a38073a051a341a04187a3507375a1a471a341))).map Grid.toRows)
private def box27686_11_gram84_run0 : Option (Grid 12) := box27686_11_gram84_run0Rows.map Grid.ofRows
private theorem box27686_11_gram84_run0_eq : (box27686_11_gram82_right.bind (run row27686Orientation.signs 21 0xa094a983a341a490987080a98793a98380739870a94087a38073a051a341a04187a3507375a1a471a341)) = box27686_11_gram84_run0 := by decide +kernel

private theorem box27686_11_gram84_run : box27686_11_gram82_right.bind (run row27686Orientation.signs 21 0xa094a983a341a490987080a98793a98380739870a94087a38073a051a341a04187a3507375a1a471a341) = box27686_11_gram84_run0 :=
  box27686_11_gram84_run0_eq

def box27686_11_gram84 : Tree 12 := .close 21 0xa094a983a341a490987080a98793a98380739870a94087a38073a051a341a04187a3507375a1a471a341
private theorem box27686_11_gram84_checked : box27686_11_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram82_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram84_run (by decide +kernel)

def box27686_11_gram82 : Tree 12 := .split 11 0x91739740907340314371a94143709740a47197417031 1 10 (89453929917238) box27686_11_gram83 box27686_11_gram84
private theorem box27686_11_gram82_checked : box27686_11_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram81_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram82_run box27686_11_gram82_left_eq box27686_11_gram82_right_eq box27686_11_gram83_checked box27686_11_gram84_checked

private def box27686_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram81_right.bind (run row27686Orientation.signs 9 0x97409741403191434371435154a1a4717031))).map Grid.toRows)
private def box27686_11_gram85_run0 : Option (Grid 12) := box27686_11_gram85_run0Rows.map Grid.ofRows
private theorem box27686_11_gram85_run0_eq : (box27686_11_gram81_right.bind (run row27686Orientation.signs 9 0x97409741403191434371435154a1a4717031)) = box27686_11_gram85_run0 := by decide +kernel

private theorem box27686_11_gram85_run : box27686_11_gram81_right.bind (run row27686Orientation.signs 9 0x97409741403191434371435154a1a4717031) = box27686_11_gram85_run0 :=
  box27686_11_gram85_run0_eq

private def box27686_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram85_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram85_left : Option (Grid 12) := box27686_11_gram85_leftRows.map Grid.ofRows
private theorem box27686_11_gram85_left_eq : splitChild? row27686Orientation.signs box27686_11_gram85_run0 0 0 1 10 (89453929917238) false = box27686_11_gram85_left := by decide +kernel

private def box27686_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram85_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram85_right : Option (Grid 12) := box27686_11_gram85_rightRows.map Grid.ofRows
private theorem box27686_11_gram85_right_eq : splitChild? row27686Orientation.signs box27686_11_gram85_run0 0 0 1 10 (89453929917238) true = box27686_11_gram85_right := by decide +kernel

private def box27686_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram85_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_11_gram86_run0 : Option (Grid 12) := box27686_11_gram86_run0Rows.map Grid.ofRows
private theorem box27686_11_gram86_run0_eq : (box27686_11_gram85_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_11_gram86_run0 := by decide +kernel

private theorem box27686_11_gram86_run : box27686_11_gram85_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_11_gram86_run0 :=
  box27686_11_gram86_run0_eq

def box27686_11_gram86 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_11_gram86_checked : box27686_11_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram85_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram86_run (by decide +kernel)

private def box27686_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram85_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_11_gram87_run0 : Option (Grid 12) := box27686_11_gram87_run0Rows.map Grid.ofRows
private theorem box27686_11_gram87_run0_eq : (box27686_11_gram85_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_11_gram87_run0 := by decide +kernel

private theorem box27686_11_gram87_run : box27686_11_gram85_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_11_gram87_run0 :=
  box27686_11_gram87_run0_eq

private def box27686_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram87_run0 0 0 3 7 (1871769474066) false).map Grid.toRows)
private def box27686_11_gram87_left : Option (Grid 12) := box27686_11_gram87_leftRows.map Grid.ofRows
private theorem box27686_11_gram87_left_eq : splitChild? row27686Orientation.signs box27686_11_gram87_run0 0 0 3 7 (1871769474066) false = box27686_11_gram87_left := by decide +kernel

private def box27686_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram87_run0 0 0 3 7 (1871769474066) true).map Grid.toRows)
private def box27686_11_gram87_right : Option (Grid 12) := box27686_11_gram87_rightRows.map Grid.ofRows
private theorem box27686_11_gram87_right_eq : splitChild? row27686Orientation.signs box27686_11_gram87_run0 0 0 3 7 (1871769474066) true = box27686_11_gram87_right := by decide +kernel

private def box27686_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram87_left.bind (run row27686Orientation.signs 10 0x90749783987387a19871974087a39173a3717031))).map Grid.toRows)
private def box27686_11_gram88_run0 : Option (Grid 12) := box27686_11_gram88_run0Rows.map Grid.ofRows
private theorem box27686_11_gram88_run0_eq : (box27686_11_gram87_left.bind (run row27686Orientation.signs 10 0x90749783987387a19871974087a39173a3717031)) = box27686_11_gram88_run0 := by decide +kernel

private theorem box27686_11_gram88_run : box27686_11_gram87_left.bind (run row27686Orientation.signs 10 0x90749783987387a19871974087a39173a3717031) = box27686_11_gram88_run0 :=
  box27686_11_gram88_run0_eq

def box27686_11_gram88 : Tree 12 := .close 10 0x90749783987387a19871974087a39173a3717031
private theorem box27686_11_gram88_checked : box27686_11_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram88_run (by decide +kernel)

private def box27686_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram87_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871974087a39173a3717031))).map Grid.toRows)
private def box27686_11_gram89_run0 : Option (Grid 12) := box27686_11_gram89_run0Rows.map Grid.ofRows
private theorem box27686_11_gram89_run0_eq : (box27686_11_gram87_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871974087a39173a3717031)) = box27686_11_gram89_run0 := by decide +kernel

private theorem box27686_11_gram89_run : box27686_11_gram87_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871974087a39173a3717031) = box27686_11_gram89_run0 :=
  box27686_11_gram89_run0_eq

def box27686_11_gram89 : Tree 12 := .close 10 0x90749783987387a19871974087a39173a3717031
private theorem box27686_11_gram89_checked : box27686_11_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram89_run (by decide +kernel)

def box27686_11_gram87 : Tree 12 := .split 2 0xa341a471 3 7 (1871769474066) box27686_11_gram88 box27686_11_gram89
private theorem box27686_11_gram87_checked : box27686_11_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram85_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram87_run box27686_11_gram87_left_eq box27686_11_gram87_right_eq box27686_11_gram88_checked box27686_11_gram89_checked

def box27686_11_gram85 : Tree 12 := .split 9 0x97409741403191434371435154a1a4717031 1 10 (89453929917238) box27686_11_gram86 box27686_11_gram87
private theorem box27686_11_gram85_checked : box27686_11_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram81_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram85_run box27686_11_gram85_left_eq box27686_11_gram85_right_eq box27686_11_gram86_checked box27686_11_gram87_checked

def box27686_11_gram81 : Tree 12 := .split 0 0x0 1 7 (-136074157382388) box27686_11_gram82 box27686_11_gram85
private theorem box27686_11_gram81_checked : box27686_11_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram73_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram81_run box27686_11_gram81_left_eq box27686_11_gram81_right_eq box27686_11_gram82_checked box27686_11_gram85_checked

def box27686_11_gram73 : Tree 12 := .split 0 0x0 3 7 (-10136038120407) box27686_11_gram74 box27686_11_gram81
private theorem box27686_11_gram73_checked : box27686_11_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram73_run box27686_11_gram73_left_eq box27686_11_gram73_right_eq box27686_11_gram74_checked box27686_11_gram81_checked

def box27686_11_gram57 : Tree 12 := .split 0 0x0 1 10 (66143816184664) box27686_11_gram58 box27686_11_gram73
private theorem box27686_11_gram57_checked : box27686_11_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram57_run box27686_11_gram57_left_eq box27686_11_gram57_right_eq box27686_11_gram58_checked box27686_11_gram73_checked

def box27686_11_gram45 : Tree 12 := .split 0 0x0 1 7 (-159384271114962) box27686_11_gram46 box27686_11_gram57
private theorem box27686_11_gram45_checked : box27686_11_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram45_run box27686_11_gram45_left_eq box27686_11_gram45_right_eq box27686_11_gram46_checked box27686_11_gram57_checked

def box27686_11_gram23 : Tree 12 := .split 0 0x0 3 7 (-34151653309353) box27686_11_gram24 box27686_11_gram45
theorem box27686_11_gram23_checked : box27686_11_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram23_run box27686_11_gram23_left_eq box27686_11_gram23_right_eq box27686_11_gram24_checked box27686_11_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
