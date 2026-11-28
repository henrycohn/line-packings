module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.Bounds

/-! # Gram checks for row 12077 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_11_gram20_run : box12077_11_gram19_left.bind (run row12077Orientation.signs 0 0x0) = box12077_11_gram19_left :=
  run_from_zero row12077Orientation.signs 0 box12077_11_gram19_left

private def box12077_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram19_left 0 0 8 10 (-70274246969372) false).map Grid.toRows)
private def box12077_11_gram20_left : Option (Grid 12) := box12077_11_gram20_leftRows.map Grid.ofRows
private theorem box12077_11_gram20_left_eq : splitChild? row12077Orientation.signs box12077_11_gram19_left 0 0 8 10 (-70274246969372) false = box12077_11_gram20_left := by decide +kernel

private def box12077_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram19_left 0 0 8 10 (-70274246969372) true).map Grid.toRows)
private def box12077_11_gram20_right : Option (Grid 12) := box12077_11_gram20_rightRows.map Grid.ofRows
private theorem box12077_11_gram20_right_eq : splitChild? row12077Orientation.signs box12077_11_gram19_left 0 0 8 10 (-70274246969372) true = box12077_11_gram20_right := by decide +kernel

private def box12077_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram20_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_11_gram21_run0 : Option (Grid 12) := box12077_11_gram21_run0Rows.map Grid.ofRows
private theorem box12077_11_gram21_run0_eq : (box12077_11_gram20_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_11_gram21_run0 := by decide +kernel

private theorem box12077_11_gram21_run : box12077_11_gram20_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_11_gram21_run0 :=
  box12077_11_gram21_run0_eq

private def box12077_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram21_run0 0 0 10 11 (-185380471069631) false).map Grid.toRows)
private def box12077_11_gram21_left : Option (Grid 12) := box12077_11_gram21_leftRows.map Grid.ofRows
private theorem box12077_11_gram21_left_eq : splitChild? row12077Orientation.signs box12077_11_gram21_run0 0 0 10 11 (-185380471069631) false = box12077_11_gram21_left := by decide +kernel

private def box12077_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram21_run0 0 0 10 11 (-185380471069631) true).map Grid.toRows)
private def box12077_11_gram21_right : Option (Grid 12) := box12077_11_gram21_rightRows.map Grid.ofRows
private theorem box12077_11_gram21_right_eq : splitChild? row12077Orientation.signs box12077_11_gram21_run0 0 0 10 11 (-185380471069631) true = box12077_11_gram21_right := by decide +kernel

private def box12077_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram21_left.bind (run row12077Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box12077_11_gram22_run0 : Option (Grid 12) := box12077_11_gram22_run0Rows.map Grid.ofRows
private theorem box12077_11_gram22_run0_eq : (box12077_11_gram21_left.bind (run row12077Orientation.signs 1 0xa6b9)) = box12077_11_gram22_run0 := by decide +kernel

private theorem box12077_11_gram22_run : box12077_11_gram21_left.bind (run row12077Orientation.signs 1 0xa6b9) = box12077_11_gram22_run0 :=
  box12077_11_gram22_run0_eq

private def box12077_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram22_run0 0 0 8 10 (-92663385251509) false).map Grid.toRows)
private def box12077_11_gram22_left : Option (Grid 12) := box12077_11_gram22_leftRows.map Grid.ofRows
private theorem box12077_11_gram22_left_eq : splitChild? row12077Orientation.signs box12077_11_gram22_run0 0 0 8 10 (-92663385251509) false = box12077_11_gram22_left := by decide +kernel

private def box12077_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram22_run0 0 0 8 10 (-92663385251509) true).map Grid.toRows)
private def box12077_11_gram22_right : Option (Grid 12) := box12077_11_gram22_rightRows.map Grid.ofRows
private theorem box12077_11_gram22_right_eq : splitChild? row12077Orientation.signs box12077_11_gram22_run0 0 0 8 10 (-92663385251509) true = box12077_11_gram22_right := by decide +kernel

private def box12077_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram22_left.bind (run row12077Orientation.signs 5 0x97baa9b8a9b784a6a684))).map Grid.toRows)
private def box12077_11_gram23_run0 : Option (Grid 12) := box12077_11_gram23_run0Rows.map Grid.ofRows
private theorem box12077_11_gram23_run0_eq : (box12077_11_gram22_left.bind (run row12077Orientation.signs 5 0x97baa9b8a9b784a6a684)) = box12077_11_gram23_run0 := by decide +kernel

private theorem box12077_11_gram23_run : box12077_11_gram22_left.bind (run row12077Orientation.signs 5 0x97baa9b8a9b784a6a684) = box12077_11_gram23_run0 :=
  box12077_11_gram23_run0_eq

private def box12077_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram23_run0 0 0 10 11 (-196800792545669) false).map Grid.toRows)
private def box12077_11_gram23_left : Option (Grid 12) := box12077_11_gram23_leftRows.map Grid.ofRows
private theorem box12077_11_gram23_left_eq : splitChild? row12077Orientation.signs box12077_11_gram23_run0 0 0 10 11 (-196800792545669) false = box12077_11_gram23_left := by decide +kernel

private def box12077_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram23_run0 0 0 10 11 (-196800792545669) true).map Grid.toRows)
private def box12077_11_gram23_right : Option (Grid 12) := box12077_11_gram23_rightRows.map Grid.ofRows
private theorem box12077_11_gram23_right_eq : splitChild? row12077Orientation.signs box12077_11_gram23_run0 0 0 10 11 (-196800792545669) true = box12077_11_gram23_right := by decide +kernel

private def box12077_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram23_left.bind (run row12077Orientation.signs 25 0xa1b7b1a7b194a194917491838163617476b36130639893b8b3a793b663b8a3b7b3a797ba74baa9b8a3b8b4a8a9b7a3b7b3a7))).map Grid.toRows)
private def box12077_11_gram24_run0 : Option (Grid 12) := box12077_11_gram24_run0Rows.map Grid.ofRows
private theorem box12077_11_gram24_run0_eq : (box12077_11_gram23_left.bind (run row12077Orientation.signs 25 0xa1b7b1a7b194a194917491838163617476b36130639893b8b3a793b663b8a3b7b3a797ba74baa9b8a3b8b4a8a9b7a3b7b3a7)) = box12077_11_gram24_run0 := by decide +kernel

private theorem box12077_11_gram24_run : box12077_11_gram23_left.bind (run row12077Orientation.signs 25 0xa1b7b1a7b194a194917491838163617476b36130639893b8b3a793b663b8a3b7b3a797ba74baa9b8a3b8b4a8a9b7a3b7b3a7) = box12077_11_gram24_run0 :=
  box12077_11_gram24_run0_eq

def box12077_11_gram24 : Tree 12 := .close 25 0xa1b7b1a7b194a194917491838163617476b36130639893b8b3a793b663b8a3b7b3a797ba74baa9b8a3b8b4a8a9b7a3b7b3a7
private theorem box12077_11_gram24_checked : box12077_11_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram24_run (by decide +kernel)

private def box12077_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram23_right.bind (run row12077Orientation.signs 4 0xa6b9a9b8a3b7b3a7))).map Grid.toRows)
private def box12077_11_gram25_run0 : Option (Grid 12) := box12077_11_gram25_run0Rows.map Grid.ofRows
private theorem box12077_11_gram25_run0_eq : (box12077_11_gram23_right.bind (run row12077Orientation.signs 4 0xa6b9a9b8a3b7b3a7)) = box12077_11_gram25_run0 := by decide +kernel

private theorem box12077_11_gram25_run : box12077_11_gram23_right.bind (run row12077Orientation.signs 4 0xa6b9a9b8a3b7b3a7) = box12077_11_gram25_run0 :=
  box12077_11_gram25_run0_eq

private def box12077_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram25_run0 0 0 8 10 (-103857954392577) false).map Grid.toRows)
private def box12077_11_gram25_left : Option (Grid 12) := box12077_11_gram25_leftRows.map Grid.ofRows
private theorem box12077_11_gram25_left_eq : splitChild? row12077Orientation.signs box12077_11_gram25_run0 0 0 8 10 (-103857954392577) false = box12077_11_gram25_left := by decide +kernel

private def box12077_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram25_run0 0 0 8 10 (-103857954392577) true).map Grid.toRows)
private def box12077_11_gram25_right : Option (Grid 12) := box12077_11_gram25_rightRows.map Grid.ofRows
private theorem box12077_11_gram25_right_eq : splitChild? row12077Orientation.signs box12077_11_gram25_run0 0 0 8 10 (-103857954392577) true = box12077_11_gram25_right := by decide +kernel

private def box12077_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram25_left.bind (run row12077Orientation.signs 31 0xa19791a4a194917491322130321093b8b3a7a1972197729591a491a275a8a3b7b3a7a19793a6a295a1949184817397ba87ba74ba84b9b4a9a9b8a6b8a3b8))).map Grid.toRows)
private def box12077_11_gram26_run0 : Option (Grid 12) := box12077_11_gram26_run0Rows.map Grid.ofRows
private theorem box12077_11_gram26_run0_eq : (box12077_11_gram25_left.bind (run row12077Orientation.signs 31 0xa19791a4a194917491322130321093b8b3a7a1972197729591a491a275a8a3b7b3a7a19793a6a295a1949184817397ba87ba74ba84b9b4a9a9b8a6b8a3b8)) = box12077_11_gram26_run0 := by decide +kernel

private theorem box12077_11_gram26_run : box12077_11_gram25_left.bind (run row12077Orientation.signs 31 0xa19791a4a194917491322130321093b8b3a7a1972197729591a491a275a8a3b7b3a7a19793a6a295a1949184817397ba87ba74ba84b9b4a9a9b8a6b8a3b8) = box12077_11_gram26_run0 :=
  box12077_11_gram26_run0_eq

def box12077_11_gram26 : Tree 12 := .close 31 0xa19791a4a194917491322130321093b8b3a7a1972197729591a491a275a8a3b7b3a7a19793a6a295a1949184817397ba87ba74ba84b9b4a9a9b8a6b8a3b8
private theorem box12077_11_gram26_checked : box12077_11_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram26_run (by decide +kernel)

private def box12077_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram25_right.bind (run row12077Orientation.signs 20 0x9174913221303210219793a6729591a475a8a197a3879184817397ba87ba74ba84b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_11_gram27_run0 : Option (Grid 12) := box12077_11_gram27_run0Rows.map Grid.ofRows
private theorem box12077_11_gram27_run0_eq : (box12077_11_gram25_right.bind (run row12077Orientation.signs 20 0x9174913221303210219793a6729591a475a8a197a3879184817397ba87ba74ba84b9b4a9a9b8a6b8)) = box12077_11_gram27_run0 := by decide +kernel

private theorem box12077_11_gram27_run : box12077_11_gram25_right.bind (run row12077Orientation.signs 20 0x9174913221303210219793a6729591a475a8a197a3879184817397ba87ba74ba84b9b4a9a9b8a6b8) = box12077_11_gram27_run0 :=
  box12077_11_gram27_run0_eq

def box12077_11_gram27 : Tree 12 := .close 20 0x9174913221303210219793a6729591a475a8a197a3879184817397ba87ba74ba84b9b4a9a9b8a6b8
private theorem box12077_11_gram27_checked : box12077_11_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram27_run (by decide +kernel)

def box12077_11_gram25 : Tree 12 := .split 4 0xa6b9a9b8a3b7b3a7 8 10 (-103857954392577) box12077_11_gram26 box12077_11_gram27
private theorem box12077_11_gram25_checked : box12077_11_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram25_run box12077_11_gram25_left_eq box12077_11_gram25_right_eq box12077_11_gram26_checked box12077_11_gram27_checked

def box12077_11_gram23 : Tree 12 := .split 5 0x97baa9b8a9b784a6a684 10 11 (-196800792545669) box12077_11_gram24 box12077_11_gram25
private theorem box12077_11_gram23_checked : box12077_11_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram23_run box12077_11_gram23_left_eq box12077_11_gram23_right_eq box12077_11_gram24_checked box12077_11_gram25_checked

private def box12077_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram22_right.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_11_gram28_run0 : Option (Grid 12) := box12077_11_gram28_run0Rows.map Grid.ofRows
private theorem box12077_11_gram28_run0_eq : (box12077_11_gram22_right.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_11_gram28_run0 := by decide +kernel

private theorem box12077_11_gram28_run : box12077_11_gram22_right.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_11_gram28_run0 :=
  box12077_11_gram28_run0_eq

private def box12077_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram28_run0 0 0 10 11 (-196800792545669) false).map Grid.toRows)
private def box12077_11_gram28_left : Option (Grid 12) := box12077_11_gram28_leftRows.map Grid.ofRows
private theorem box12077_11_gram28_left_eq : splitChild? row12077Orientation.signs box12077_11_gram28_run0 0 0 10 11 (-196800792545669) false = box12077_11_gram28_left := by decide +kernel

private def box12077_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram28_run0 0 0 10 11 (-196800792545669) true).map Grid.toRows)
private def box12077_11_gram28_right : Option (Grid 12) := box12077_11_gram28_rightRows.map Grid.ofRows
private theorem box12077_11_gram28_right_eq : splitChild? row12077Orientation.signs box12077_11_gram28_run0 0 0 10 11 (-196800792545669) true = box12077_11_gram28_right := by decide +kernel

private def box12077_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram28_left.bind (run row12077Orientation.signs 4 0x87baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_11_gram29_run0 : Option (Grid 12) := box12077_11_gram29_run0Rows.map Grid.ofRows
private theorem box12077_11_gram29_run0_eq : (box12077_11_gram28_left.bind (run row12077Orientation.signs 4 0x87baa6b9a9b8a9b7)) = box12077_11_gram29_run0 := by decide +kernel

private theorem box12077_11_gram29_run : box12077_11_gram28_left.bind (run row12077Orientation.signs 4 0x87baa6b9a9b8a9b7) = box12077_11_gram29_run0 :=
  box12077_11_gram29_run0_eq

private def box12077_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram29_run0 0 0 8 10 (-81468816110441) false).map Grid.toRows)
private def box12077_11_gram29_left : Option (Grid 12) := box12077_11_gram29_leftRows.map Grid.ofRows
private theorem box12077_11_gram29_left_eq : splitChild? row12077Orientation.signs box12077_11_gram29_run0 0 0 8 10 (-81468816110441) false = box12077_11_gram29_left := by decide +kernel

private def box12077_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram29_run0 0 0 8 10 (-81468816110441) true).map Grid.toRows)
private def box12077_11_gram29_right : Option (Grid 12) := box12077_11_gram29_rightRows.map Grid.ofRows
private theorem box12077_11_gram29_right_eq : splitChild? row12077Orientation.signs box12077_11_gram29_run0 0 0 8 10 (-81468816110441) true = box12077_11_gram29_right := by decide +kernel

private def box12077_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram29_left.bind (run row12077Orientation.signs 11 0x974191a7a1949172729575a897ba87ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_11_gram30_run0 : Option (Grid 12) := box12077_11_gram30_run0Rows.map Grid.ofRows
private theorem box12077_11_gram30_run0_eq : (box12077_11_gram29_left.bind (run row12077Orientation.signs 11 0x974191a7a1949172729575a897ba87ba74bab4a9a9b8)) = box12077_11_gram30_run0 := by decide +kernel

private theorem box12077_11_gram30_run : box12077_11_gram29_left.bind (run row12077Orientation.signs 11 0x974191a7a1949172729575a897ba87ba74bab4a9a9b8) = box12077_11_gram30_run0 :=
  box12077_11_gram30_run0_eq

def box12077_11_gram30 : Tree 12 := .close 11 0x974191a7a1949172729575a897ba87ba74bab4a9a9b8
private theorem box12077_11_gram30_checked : box12077_11_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram30_run (by decide +kernel)

private def box12077_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram29_right.bind (run row12077Orientation.signs 17 0x71a6a19661a4a19461949174917276b8729591a497ba87ba74bab4a9a9b8a6b875a8))).map Grid.toRows)
private def box12077_11_gram31_run0 : Option (Grid 12) := box12077_11_gram31_run0Rows.map Grid.ofRows
private theorem box12077_11_gram31_run0_eq : (box12077_11_gram29_right.bind (run row12077Orientation.signs 17 0x71a6a19661a4a19461949174917276b8729591a497ba87ba74bab4a9a9b8a6b875a8)) = box12077_11_gram31_run0 := by decide +kernel

private theorem box12077_11_gram31_run : box12077_11_gram29_right.bind (run row12077Orientation.signs 17 0x71a6a19661a4a19461949174917276b8729591a497ba87ba74bab4a9a9b8a6b875a8) = box12077_11_gram31_run0 :=
  box12077_11_gram31_run0_eq

def box12077_11_gram31 : Tree 12 := .close 17 0x71a6a19661a4a19461949174917276b8729591a497ba87ba74bab4a9a9b8a6b875a8
private theorem box12077_11_gram31_checked : box12077_11_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram31_run (by decide +kernel)

def box12077_11_gram29 : Tree 12 := .split 4 0x87baa6b9a9b8a9b7 8 10 (-81468816110441) box12077_11_gram30 box12077_11_gram31
private theorem box12077_11_gram29_checked : box12077_11_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram29_run box12077_11_gram29_left_eq box12077_11_gram29_right_eq box12077_11_gram30_checked box12077_11_gram31_checked

private def box12077_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram28_right.bind (run row12077Orientation.signs 7 0x729576b875a897ba87baa6b9a9b8))).map Grid.toRows)
private def box12077_11_gram32_run0 : Option (Grid 12) := box12077_11_gram32_run0Rows.map Grid.ofRows
private theorem box12077_11_gram32_run0_eq : (box12077_11_gram28_right.bind (run row12077Orientation.signs 7 0x729576b875a897ba87baa6b9a9b8)) = box12077_11_gram32_run0 := by decide +kernel

private theorem box12077_11_gram32_run : box12077_11_gram28_right.bind (run row12077Orientation.signs 7 0x729576b875a897ba87baa6b9a9b8) = box12077_11_gram32_run0 :=
  box12077_11_gram32_run0_eq

private def box12077_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram32_run0 0 0 8 10 (-81468816110441) false).map Grid.toRows)
private def box12077_11_gram32_left : Option (Grid 12) := box12077_11_gram32_leftRows.map Grid.ofRows
private theorem box12077_11_gram32_left_eq : splitChild? row12077Orientation.signs box12077_11_gram32_run0 0 0 8 10 (-81468816110441) false = box12077_11_gram32_left := by decide +kernel

private def box12077_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram32_run0 0 0 8 10 (-81468816110441) true).map Grid.toRows)
private def box12077_11_gram32_right : Option (Grid 12) := box12077_11_gram32_rightRows.map Grid.ofRows
private theorem box12077_11_gram32_right_eq : splitChild? row12077Orientation.signs box12077_11_gram32_run0 0 0 8 10 (-81468816110441) true = box12077_11_gram32_right := by decide +kernel

private def box12077_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram32_left.bind (run row12077Orientation.signs 22 0x61b991b8b1a8a197b19681967196917661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_11_gram33_run0 : Option (Grid 12) := box12077_11_gram33_run0Rows.map Grid.ofRows
private theorem box12077_11_gram33_run0_eq : (box12077_11_gram32_left.bind (run row12077Orientation.signs 22 0x61b991b8b1a8a197b19681967196917661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8)) = box12077_11_gram33_run0 := by decide +kernel

private theorem box12077_11_gram33_run : box12077_11_gram32_left.bind (run row12077Orientation.signs 22 0x61b991b8b1a8a197b19681967196917661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8) = box12077_11_gram33_run0 :=
  box12077_11_gram33_run0_eq

def box12077_11_gram33 : Tree 12 := .close 22 0x61b991b8b1a8a197b19681967196917661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8
private theorem box12077_11_gram33_checked : box12077_11_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram33_run (by decide +kernel)

private def box12077_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram32_right.bind (run row12077Orientation.signs 7 0x31202197917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_11_gram34_run0 : Option (Grid 12) := box12077_11_gram34_run0Rows.map Grid.ofRows
private theorem box12077_11_gram34_run0_eq : (box12077_11_gram32_right.bind (run row12077Orientation.signs 7 0x31202197917497ba74bab4a9a9b8)) = box12077_11_gram34_run0 := by decide +kernel

private theorem box12077_11_gram34_run : box12077_11_gram32_right.bind (run row12077Orientation.signs 7 0x31202197917497ba74bab4a9a9b8) = box12077_11_gram34_run0 :=
  box12077_11_gram34_run0_eq

def box12077_11_gram34 : Tree 12 := .close 7 0x31202197917497ba74bab4a9a9b8
private theorem box12077_11_gram34_checked : box12077_11_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram34_run (by decide +kernel)

def box12077_11_gram32 : Tree 12 := .split 7 0x729576b875a897ba87baa6b9a9b8 8 10 (-81468816110441) box12077_11_gram33 box12077_11_gram34
private theorem box12077_11_gram32_checked : box12077_11_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram32_run box12077_11_gram32_left_eq box12077_11_gram32_right_eq box12077_11_gram33_checked box12077_11_gram34_checked

def box12077_11_gram28 : Tree 12 := .split 3 0xa9b797b887ba 10 11 (-196800792545669) box12077_11_gram29 box12077_11_gram32
private theorem box12077_11_gram28_checked : box12077_11_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram28_run box12077_11_gram28_left_eq box12077_11_gram28_right_eq box12077_11_gram29_checked box12077_11_gram32_checked

def box12077_11_gram22 : Tree 12 := .split 1 0xa6b9 8 10 (-92663385251509) box12077_11_gram23 box12077_11_gram28
private theorem box12077_11_gram22_checked : box12077_11_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram22_run box12077_11_gram22_left_eq box12077_11_gram22_right_eq box12077_11_gram23_checked box12077_11_gram28_checked

private theorem box12077_11_gram35_run : box12077_11_gram21_right.bind (run row12077Orientation.signs 0 0x0) = box12077_11_gram21_right :=
  run_from_zero row12077Orientation.signs 0 box12077_11_gram21_right

private def box12077_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram21_right 0 0 8 10 (-92663385251509) false).map Grid.toRows)
private def box12077_11_gram35_left : Option (Grid 12) := box12077_11_gram35_leftRows.map Grid.ofRows
private theorem box12077_11_gram35_left_eq : splitChild? row12077Orientation.signs box12077_11_gram21_right 0 0 8 10 (-92663385251509) false = box12077_11_gram35_left := by decide +kernel

private def box12077_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram21_right 0 0 8 10 (-92663385251509) true).map Grid.toRows)
private def box12077_11_gram35_right : Option (Grid 12) := box12077_11_gram35_rightRows.map Grid.ofRows
private theorem box12077_11_gram35_right_eq : splitChild? row12077Orientation.signs box12077_11_gram21_right 0 0 8 10 (-92663385251509) true = box12077_11_gram35_right := by decide +kernel

private def box12077_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285))).map Grid.toRows)
private def box12077_11_gram36_run0 : Option (Grid 12) := box12077_11_gram36_run0Rows.map Grid.ofRows
private theorem box12077_11_gram36_run0_eq : (box12077_11_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285)) = box12077_11_gram36_run0 := by decide +kernel

private theorem box12077_11_gram36_run : box12077_11_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285) = box12077_11_gram36_run0 :=
  box12077_11_gram36_run0_eq

private def box12077_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram36_run0 0 0 10 11 (-173960149593593) false).map Grid.toRows)
private def box12077_11_gram36_left : Option (Grid 12) := box12077_11_gram36_leftRows.map Grid.ofRows
private theorem box12077_11_gram36_left_eq : splitChild? row12077Orientation.signs box12077_11_gram36_run0 0 0 10 11 (-173960149593593) false = box12077_11_gram36_left := by decide +kernel

private def box12077_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram36_run0 0 0 10 11 (-173960149593593) true).map Grid.toRows)
private def box12077_11_gram36_right : Option (Grid 12) := box12077_11_gram36_rightRows.map Grid.ofRows
private theorem box12077_11_gram36_right_eq : splitChild? row12077Orientation.signs box12077_11_gram36_run0 0 0 10 11 (-173960149593593) true = box12077_11_gram36_right := by decide +kernel

private def box12077_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram36_left.bind (run row12077Orientation.signs 3 0x97ba87baa9b8))).map Grid.toRows)
private def box12077_11_gram37_run0 : Option (Grid 12) := box12077_11_gram37_run0Rows.map Grid.ofRows
private theorem box12077_11_gram37_run0_eq : (box12077_11_gram36_left.bind (run row12077Orientation.signs 3 0x97ba87baa9b8)) = box12077_11_gram37_run0 := by decide +kernel

private theorem box12077_11_gram37_run : box12077_11_gram36_left.bind (run row12077Orientation.signs 3 0x97ba87baa9b8) = box12077_11_gram37_run0 :=
  box12077_11_gram37_run0_eq

private def box12077_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram37_run0 0 0 8 10 (-103857954392577) false).map Grid.toRows)
private def box12077_11_gram37_left : Option (Grid 12) := box12077_11_gram37_leftRows.map Grid.ofRows
private theorem box12077_11_gram37_left_eq : splitChild? row12077Orientation.signs box12077_11_gram37_run0 0 0 8 10 (-103857954392577) false = box12077_11_gram37_left := by decide +kernel

private def box12077_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram37_run0 0 0 8 10 (-103857954392577) true).map Grid.toRows)
private def box12077_11_gram37_right : Option (Grid 12) := box12077_11_gram37_rightRows.map Grid.ofRows
private theorem box12077_11_gram37_right_eq : splitChild? row12077Orientation.signs box12077_11_gram37_run0 0 0 8 10 (-103857954392577) true = box12077_11_gram37_right := by decide +kernel

private def box12077_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram37_left.bind (run row12077Orientation.signs 25 0x312032a8219792b682b6b286b295a2958295729591a495b8b5a875a8b5a7a197a38782a6917297ba87ba72a9a9b8a6b875a8))).map Grid.toRows)
private def box12077_11_gram38_run0 : Option (Grid 12) := box12077_11_gram38_run0Rows.map Grid.ofRows
private theorem box12077_11_gram38_run0_eq : (box12077_11_gram37_left.bind (run row12077Orientation.signs 25 0x312032a8219792b682b6b286b295a2958295729591a495b8b5a875a8b5a7a197a38782a6917297ba87ba72a9a9b8a6b875a8)) = box12077_11_gram38_run0 := by decide +kernel

private theorem box12077_11_gram38_run : box12077_11_gram37_left.bind (run row12077Orientation.signs 25 0x312032a8219792b682b6b286b295a2958295729591a495b8b5a875a8b5a7a197a38782a6917297ba87ba72a9a9b8a6b875a8) = box12077_11_gram38_run0 :=
  box12077_11_gram38_run0_eq

def box12077_11_gram38 : Tree 12 := .close 25 0x312032a8219792b682b6b286b295a2958295729591a495b8b5a875a8b5a7a197a38782a6917297ba87ba72a9a9b8a6b875a8
private theorem box12077_11_gram38_checked : box12077_11_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram38_run (by decide +kernel)

private def box12077_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram37_right.bind (run row12077Orientation.signs 32 0x40314321402121304320321032a8219792b682b643a6b2864286b2958295729591a47194917240312130321095b8b5a875a863a8b5a7a1972197a38743a682a67295917297ba87ba74ba84b964b9b4a972a9a9b8a6b875a8))).map Grid.toRows)
private def box12077_11_gram39_run0 : Option (Grid 12) := box12077_11_gram39_run0Rows.map Grid.ofRows
private theorem box12077_11_gram39_run0_eq : (box12077_11_gram37_right.bind (run row12077Orientation.signs 32 0x40314321402121304320321032a8219792b682b643a6b2864286b2958295729591a47194917240312130321095b8b5a875a863a8b5a7a1972197a38743a682a67295917297ba87ba74ba84b964b9b4a972a9a9b8a6b875a8)) = box12077_11_gram39_run0 := by decide +kernel

private def box12077_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram39_run0.bind (run row12077Orientation.signs 12 0x40314321402121304320321032a8219792b682b643a6b286))).map Grid.toRows)
private def box12077_11_gram39_run32 : Option (Grid 12) := box12077_11_gram39_run32Rows.map Grid.ofRows
private theorem box12077_11_gram39_run32_eq : (box12077_11_gram39_run0.bind (run row12077Orientation.signs 12 0x40314321402121304320321032a8219792b682b643a6b286)) = box12077_11_gram39_run32 := by decide +kernel

private theorem box12077_11_gram39_run : box12077_11_gram37_right.bind (run row12077Orientation.signs 44 0x40314321402121304320321032a8219792b682b643a6b2864286b2958295729591a47194917240312130321095b8b5a875a863a8b5a7a1972197a38743a682a67295917297ba87ba74ba84b964b9b4a972a9a9b8a6b875a8) = box12077_11_gram39_run32 :=
  run_from_eq row12077Orientation.signs 32 12 0x40314321402121304320321032a8219792b682b643a6b2864286b2958295729591a47194917240312130321095b8b5a875a863a8b5a7a1972197a38743a682a67295917297ba87ba74ba84b964b9b4a972a9a9b8a6b875a8 box12077_11_gram39_run0_eq (box12077_11_gram39_run32_eq)

def box12077_11_gram39 : Tree 12 := .close 44 0x40314321402121304320321032a8219792b682b643a6b2864286b2958295729591a47194917240312130321095b8b5a875a863a8b5a7a1972197a38743a682a67295917297ba87ba74ba84b964b9b4a972a9a9b8a6b875a8
private theorem box12077_11_gram39_checked : box12077_11_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram39_run (by decide +kernel)

def box12077_11_gram37 : Tree 12 := .split 3 0x97ba87baa9b8 8 10 (-103857954392577) box12077_11_gram38 box12077_11_gram39
private theorem box12077_11_gram37_checked : box12077_11_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram37_run box12077_11_gram37_left_eq box12077_11_gram37_right_eq box12077_11_gram38_checked box12077_11_gram39_checked

private def box12077_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram36_right.bind (run row12077Orientation.signs 32 0x312021a932b8a1b7b3a7b1a7a385b194a194719491a2536221303210219792b682b6b2957295a285a19491722130321072a9219792b6b286b2958295729595b865b8b5a8b5a7658275a8a38782a697ba87ba74bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_11_gram40_run0 : Option (Grid 12) := box12077_11_gram40_run0Rows.map Grid.ofRows
private theorem box12077_11_gram40_run0_eq : (box12077_11_gram36_right.bind (run row12077Orientation.signs 32 0x312021a932b8a1b7b3a7b1a7a385b194a194719491a2536221303210219792b682b6b2957295a285a19491722130321072a9219792b6b286b2958295729595b865b8b5a8b5a7658275a8a38782a697ba87ba74bab4a9a9b8a6b8)) = box12077_11_gram40_run0 := by decide +kernel

private def box12077_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram40_run0.bind (run row12077Orientation.signs 13 0x312021a932b8a1b7b3a7b1a7a385b194a194719491a253622130))).map Grid.toRows)
private def box12077_11_gram40_run32 : Option (Grid 12) := box12077_11_gram40_run32Rows.map Grid.ofRows
private theorem box12077_11_gram40_run32_eq : (box12077_11_gram40_run0.bind (run row12077Orientation.signs 13 0x312021a932b8a1b7b3a7b1a7a385b194a194719491a253622130)) = box12077_11_gram40_run32 := by decide +kernel

private theorem box12077_11_gram40_run : box12077_11_gram36_right.bind (run row12077Orientation.signs 45 0x312021a932b8a1b7b3a7b1a7a385b194a194719491a2536221303210219792b682b6b2957295a285a19491722130321072a9219792b6b286b2958295729595b865b8b5a8b5a7658275a8a38782a697ba87ba74bab4a9a9b8a6b8) = box12077_11_gram40_run32 :=
  run_from_eq row12077Orientation.signs 32 13 0x312021a932b8a1b7b3a7b1a7a385b194a194719491a2536221303210219792b682b6b2957295a285a19491722130321072a9219792b6b286b2958295729595b865b8b5a8b5a7658275a8a38782a697ba87ba74bab4a9a9b8a6b8 box12077_11_gram40_run0_eq (box12077_11_gram40_run32_eq)

def box12077_11_gram40 : Tree 12 := .close 45 0x312021a932b8a1b7b3a7b1a7a385b194a194719491a2536221303210219792b682b6b2957295a285a19491722130321072a9219792b6b286b2958295729595b865b8b5a8b5a7658275a8a38782a697ba87ba74bab4a9a9b8a6b8
private theorem box12077_11_gram40_checked : box12077_11_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram40_run (by decide +kernel)

def box12077_11_gram36 : Tree 12 := .split 3 0xa6b9a9b8a285 10 11 (-173960149593593) box12077_11_gram37 box12077_11_gram40
private theorem box12077_11_gram36_checked : box12077_11_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram36_run box12077_11_gram36_left_eq box12077_11_gram36_right_eq box12077_11_gram37_checked box12077_11_gram40_checked

private def box12077_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram35_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085))).map Grid.toRows)
private def box12077_11_gram41_run0 : Option (Grid 12) := box12077_11_gram41_run0Rows.map Grid.ofRows
private theorem box12077_11_gram41_run0_eq : (box12077_11_gram35_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085)) = box12077_11_gram41_run0 := by decide +kernel

private theorem box12077_11_gram41_run : box12077_11_gram35_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085) = box12077_11_gram41_run0 :=
  box12077_11_gram41_run0_eq

private def box12077_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram41_run0 0 0 10 11 (-173960149593593) false).map Grid.toRows)
private def box12077_11_gram41_left : Option (Grid 12) := box12077_11_gram41_leftRows.map Grid.ofRows
private theorem box12077_11_gram41_left_eq : splitChild? row12077Orientation.signs box12077_11_gram41_run0 0 0 10 11 (-173960149593593) false = box12077_11_gram41_left := by decide +kernel

private def box12077_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram41_run0 0 0 10 11 (-173960149593593) true).map Grid.toRows)
private def box12077_11_gram41_right : Option (Grid 12) := box12077_11_gram41_rightRows.map Grid.ofRows
private theorem box12077_11_gram41_right_eq : splitChild? row12077Orientation.signs box12077_11_gram41_run0 0 0 10 11 (-173960149593593) true = box12077_11_gram41_right := by decide +kernel

private def box12077_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram41_left.bind (run row12077Orientation.signs 32 0x423132602150513021304210321043ba51b921b9b1a9a3b863b853b8b3a860a8a1b7b3a7b1a791a7b194a1947194a364b173a07380735062403151a0432043baa3b863b860a8b3a791a7a1947194a364a06470648073917240317230213043207064603240313260432060a8a06440314320a0b7b2864286b08470644031431065b882b682a6b295829572958265403165b995b8b5a8b5a743a676b875a8a38797ba87ba74ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_11_gram42_run0 : Option (Grid 12) := box12077_11_gram42_run0Rows.map Grid.ofRows
private theorem box12077_11_gram42_run0_eq : (box12077_11_gram41_left.bind (run row12077Orientation.signs 32 0x423132602150513021304210321043ba51b921b9b1a9a3b863b853b8b3a860a8a1b7b3a7b1a791a7b194a1947194a364b173a07380735062403151a0432043baa3b863b860a8b3a791a7a1947194a364a06470648073917240317230213043207064603240313260432060a8a06440314320a0b7b2864286b08470644031431065b882b682a6b295829572958265403165b995b8b5a8b5a743a676b875a8a38797ba87ba74ba84b964b9b4a9a9b8a6b8)) = box12077_11_gram42_run0 := by decide +kernel

private def box12077_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram42_run0.bind (run row12077Orientation.signs 32 0x423132602150513021304210321043ba51b921b9b1a9a3b863b853b8b3a860a8a1b7b3a7b1a791a7b194a1947194a364b173a07380735062403151a0432043baa3b863b860a8b3a791a7a1947194a364a06470648073917240317230213043207064603240313260432060a8a0644031))).map Grid.toRows)
private def box12077_11_gram42_run32 : Option (Grid 12) := box12077_11_gram42_run32Rows.map Grid.ofRows
private theorem box12077_11_gram42_run32_eq : (box12077_11_gram42_run0.bind (run row12077Orientation.signs 32 0x423132602150513021304210321043ba51b921b9b1a9a3b863b853b8b3a860a8a1b7b3a7b1a791a7b194a1947194a364b173a07380735062403151a0432043baa3b863b860a8b3a791a7a1947194a364a06470648073917240317230213043207064603240313260432060a8a0644031)) = box12077_11_gram42_run32 := by decide +kernel

private def box12077_11_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram42_run32.bind (run row12077Orientation.signs 24 0x423132602150513021304210321043ba51b921b9b1a9a3b863b853b8b3a860a8a1b7b3a7b1a791a7b194a1947194a364))).map Grid.toRows)
private def box12077_11_gram42_run64 : Option (Grid 12) := box12077_11_gram42_run64Rows.map Grid.ofRows
private theorem box12077_11_gram42_run64_eq : (box12077_11_gram42_run32.bind (run row12077Orientation.signs 24 0x423132602150513021304210321043ba51b921b9b1a9a3b863b853b8b3a860a8a1b7b3a7b1a791a7b194a1947194a364)) = box12077_11_gram42_run64 := by decide +kernel

private theorem box12077_11_gram42_run : box12077_11_gram41_left.bind (run row12077Orientation.signs 88 0x423132602150513021304210321043ba51b921b9b1a9a3b863b853b8b3a860a8a1b7b3a7b1a791a7b194a1947194a364b173a07380735062403151a0432043baa3b863b860a8b3a791a7a1947194a364a06470648073917240317230213043207064603240313260432060a8a06440314320a0b7b2864286b08470644031431065b882b682a6b295829572958265403165b995b8b5a8b5a743a676b875a8a38797ba87ba74ba84b964b9b4a9a9b8a6b8) = box12077_11_gram42_run64 :=
  run_from_eq row12077Orientation.signs 32 56 0x423132602150513021304210321043ba51b921b9b1a9a3b863b853b8b3a860a8a1b7b3a7b1a791a7b194a1947194a364b173a07380735062403151a0432043baa3b863b860a8b3a791a7a1947194a364a06470648073917240317230213043207064603240313260432060a8a06440314320a0b7b2864286b08470644031431065b882b682a6b295829572958265403165b995b8b5a8b5a743a676b875a8a38797ba87ba74ba84b964b9b4a9a9b8a6b8 box12077_11_gram42_run0_eq (run_from_eq row12077Orientation.signs 32 24 0x423132602150513021304210321043ba51b921b9b1a9a3b863b853b8b3a860a8a1b7b3a7b1a791a7b194a1947194a364b173a07380735062403151a0432043baa3b863b860a8b3a791a7a1947194a364a06470648073917240317230213043207064603240313260432060a8a0644031 box12077_11_gram42_run32_eq (box12077_11_gram42_run64_eq))

def box12077_11_gram42 : Tree 12 := .close 88 0x423132602150513021304210321043ba51b921b9b1a9a3b863b853b8b3a860a8a1b7b3a7b1a791a7b194a1947194a364b173a07380735062403151a0432043baa3b863b860a8b3a791a7a1947194a364a06470648073917240317230213043207064603240313260432060a8a06440314320a0b7b2864286b08470644031431065b882b682a6b295829572958265403165b995b8b5a8b5a743a676b875a8a38797ba87ba74ba84b964b9b4a9a9b8a6b8
private theorem box12077_11_gram42_checked : box12077_11_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram42_run (by decide +kernel)

private def box12077_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram41_right.bind (run row12077Orientation.signs 32 0x30747483407370434031432070644031432042b6b286b29582958265403165b995b8b5a8b5a743a676a875a863a8a3874296a37687ba74ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_11_gram43_run0 : Option (Grid 12) := box12077_11_gram43_run0Rows.map Grid.ofRows
private theorem box12077_11_gram43_run0_eq : (box12077_11_gram41_right.bind (run row12077Orientation.signs 32 0x30747483407370434031432070644031432042b6b286b29582958265403165b995b8b5a8b5a743a676a875a863a8a3874296a37687ba74ba84b964b9b4a9a9b8a6b8)) = box12077_11_gram43_run0 := by decide +kernel

private def box12077_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram43_run0.bind (run row12077Orientation.signs 1 0x3074))).map Grid.toRows)
private def box12077_11_gram43_run32 : Option (Grid 12) := box12077_11_gram43_run32Rows.map Grid.ofRows
private theorem box12077_11_gram43_run32_eq : (box12077_11_gram43_run0.bind (run row12077Orientation.signs 1 0x3074)) = box12077_11_gram43_run32 := by decide +kernel

private theorem box12077_11_gram43_run : box12077_11_gram41_right.bind (run row12077Orientation.signs 33 0x30747483407370434031432070644031432042b6b286b29582958265403165b995b8b5a8b5a743a676a875a863a8a3874296a37687ba74ba84b964b9b4a9a9b8a6b8) = box12077_11_gram43_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0x30747483407370434031432070644031432042b6b286b29582958265403165b995b8b5a8b5a743a676a875a863a8a3874296a37687ba74ba84b964b9b4a9a9b8a6b8 box12077_11_gram43_run0_eq (box12077_11_gram43_run32_eq)

def box12077_11_gram43 : Tree 12 := .close 33 0x30747483407370434031432070644031432042b6b286b29582958265403165b995b8b5a8b5a743a676a875a863a8a3874296a37687ba74ba84b964b9b4a9a9b8a6b8
private theorem box12077_11_gram43_checked : box12077_11_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram43_run (by decide +kernel)

def box12077_11_gram41 : Tree 12 := .split 3 0xa6b9a9b8a085 10 11 (-173960149593593) box12077_11_gram42 box12077_11_gram43
private theorem box12077_11_gram41_checked : box12077_11_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram41_run box12077_11_gram41_left_eq box12077_11_gram41_right_eq box12077_11_gram42_checked box12077_11_gram43_checked

def box12077_11_gram35 : Tree 12 := .split 0 0x0 8 10 (-92663385251509) box12077_11_gram36 box12077_11_gram41
private theorem box12077_11_gram35_checked : box12077_11_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram35_run box12077_11_gram35_left_eq box12077_11_gram35_right_eq box12077_11_gram36_checked box12077_11_gram41_checked

def box12077_11_gram21 : Tree 12 := .split 1 0xa285 10 11 (-185380471069631) box12077_11_gram22 box12077_11_gram35
private theorem box12077_11_gram21_checked : box12077_11_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram21_run box12077_11_gram21_left_eq box12077_11_gram21_right_eq box12077_11_gram22_checked box12077_11_gram35_checked

private theorem box12077_11_gram44_run : box12077_11_gram20_right.bind (run row12077Orientation.signs 0 0x0) = box12077_11_gram20_right :=
  run_from_zero row12077Orientation.signs 0 box12077_11_gram20_right

private def box12077_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram20_right 0 0 10 11 (-185380471069631) false).map Grid.toRows)
private def box12077_11_gram44_left : Option (Grid 12) := box12077_11_gram44_leftRows.map Grid.ofRows
private theorem box12077_11_gram44_left_eq : splitChild? row12077Orientation.signs box12077_11_gram20_right 0 0 10 11 (-185380471069631) false = box12077_11_gram44_left := by decide +kernel

private def box12077_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram20_right 0 0 10 11 (-185380471069631) true).map Grid.toRows)
private def box12077_11_gram44_right : Option (Grid 12) := box12077_11_gram44_rightRows.map Grid.ofRows
private theorem box12077_11_gram44_right_eq : splitChild? row12077Orientation.signs box12077_11_gram20_right 0 0 10 11 (-185380471069631) true = box12077_11_gram44_right := by decide +kernel

private theorem box12077_11_gram45_run : box12077_11_gram44_left.bind (run row12077Orientation.signs 0 0x0) = box12077_11_gram44_left :=
  run_from_zero row12077Orientation.signs 0 box12077_11_gram44_left

private def box12077_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram44_left 0 0 8 10 (-47885108687235) false).map Grid.toRows)
private def box12077_11_gram45_left : Option (Grid 12) := box12077_11_gram45_leftRows.map Grid.ofRows
private theorem box12077_11_gram45_left_eq : splitChild? row12077Orientation.signs box12077_11_gram44_left 0 0 8 10 (-47885108687235) false = box12077_11_gram45_left := by decide +kernel

private def box12077_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram44_left 0 0 8 10 (-47885108687235) true).map Grid.toRows)
private def box12077_11_gram45_right : Option (Grid 12) := box12077_11_gram45_rightRows.map Grid.ofRows
private theorem box12077_11_gram45_right_eq : splitChild? row12077Orientation.signs box12077_11_gram44_left 0 0 8 10 (-47885108687235) true = box12077_11_gram45_right := by decide +kernel

private def box12077_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram45_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_11_gram46_run0 : Option (Grid 12) := box12077_11_gram46_run0Rows.map Grid.ofRows
private theorem box12077_11_gram46_run0_eq : (box12077_11_gram45_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_11_gram46_run0 := by decide +kernel

private theorem box12077_11_gram46_run : box12077_11_gram45_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_11_gram46_run0 :=
  box12077_11_gram46_run0_eq

private def box12077_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram46_run0 0 0 10 11 (-196800792545669) false).map Grid.toRows)
private def box12077_11_gram46_left : Option (Grid 12) := box12077_11_gram46_leftRows.map Grid.ofRows
private theorem box12077_11_gram46_left_eq : splitChild? row12077Orientation.signs box12077_11_gram46_run0 0 0 10 11 (-196800792545669) false = box12077_11_gram46_left := by decide +kernel

private def box12077_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram46_run0 0 0 10 11 (-196800792545669) true).map Grid.toRows)
private def box12077_11_gram46_right : Option (Grid 12) := box12077_11_gram46_rightRows.map Grid.ofRows
private theorem box12077_11_gram46_right_eq : splitChild? row12077Orientation.signs box12077_11_gram46_run0 0 0 10 11 (-196800792545669) true = box12077_11_gram46_right := by decide +kernel

private def box12077_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram46_left.bind (run row12077Orientation.signs 9 0x729576a875a891a497ba87baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_11_gram47_run0 : Option (Grid 12) := box12077_11_gram47_run0Rows.map Grid.ofRows
private theorem box12077_11_gram47_run0_eq : (box12077_11_gram46_left.bind (run row12077Orientation.signs 9 0x729576a875a891a497ba87baa6b9a9b8a9b7)) = box12077_11_gram47_run0 := by decide +kernel

private theorem box12077_11_gram47_run : box12077_11_gram46_left.bind (run row12077Orientation.signs 9 0x729576a875a891a497ba87baa6b9a9b8a9b7) = box12077_11_gram47_run0 :=
  box12077_11_gram47_run0_eq

private def box12077_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram47_run0 0 0 8 10 (-59079677828304) false).map Grid.toRows)
private def box12077_11_gram47_left : Option (Grid 12) := box12077_11_gram47_leftRows.map Grid.ofRows
private theorem box12077_11_gram47_left_eq : splitChild? row12077Orientation.signs box12077_11_gram47_run0 0 0 8 10 (-59079677828304) false = box12077_11_gram47_left := by decide +kernel

private def box12077_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram47_run0 0 0 8 10 (-59079677828304) true).map Grid.toRows)
private def box12077_11_gram47_right : Option (Grid 12) := box12077_11_gram47_rightRows.map Grid.ofRows
private theorem box12077_11_gram47_right_eq : splitChild? row12077Orientation.signs box12077_11_gram47_run0 0 0 8 10 (-59079677828304) true = box12077_11_gram47_right := by decide +kernel

private def box12077_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram47_left.bind (run row12077Orientation.signs 13 0x61a76197a19661a4a19461949174917297ba74bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_11_gram48_run0 : Option (Grid 12) := box12077_11_gram48_run0Rows.map Grid.ofRows
private theorem box12077_11_gram48_run0_eq : (box12077_11_gram47_left.bind (run row12077Orientation.signs 13 0x61a76197a19661a4a19461949174917297ba74bab4a9a9b8a6b8)) = box12077_11_gram48_run0 := by decide +kernel

private theorem box12077_11_gram48_run : box12077_11_gram47_left.bind (run row12077Orientation.signs 13 0x61a76197a19661a4a19461949174917297ba74bab4a9a9b8a6b8) = box12077_11_gram48_run0 :=
  box12077_11_gram48_run0_eq

def box12077_11_gram48 : Tree 12 := .close 13 0x61a76197a19661a4a19461949174917297ba74bab4a9a9b8a6b8
private theorem box12077_11_gram48_checked : box12077_11_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram48_run (by decide +kernel)

private def box12077_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram47_right.bind (run row12077Orientation.signs 15 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8))).map Grid.toRows)
private def box12077_11_gram49_run0 : Option (Grid 12) := box12077_11_gram49_run0Rows.map Grid.ofRows
private theorem box12077_11_gram49_run0_eq : (box12077_11_gram47_right.bind (run row12077Orientation.signs 15 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8)) = box12077_11_gram49_run0 := by decide +kernel

private theorem box12077_11_gram49_run : box12077_11_gram47_right.bind (run row12077Orientation.signs 15 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8) = box12077_11_gram49_run0 :=
  box12077_11_gram49_run0_eq

def box12077_11_gram49 : Tree 12 := .close 15 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8
private theorem box12077_11_gram49_checked : box12077_11_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram49_run (by decide +kernel)

def box12077_11_gram47 : Tree 12 := .split 9 0x729576a875a891a497ba87baa6b9a9b8a9b7 8 10 (-59079677828304) box12077_11_gram48 box12077_11_gram49
private theorem box12077_11_gram47_checked : box12077_11_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram47_run box12077_11_gram47_left_eq box12077_11_gram47_right_eq box12077_11_gram48_checked box12077_11_gram49_checked

private def box12077_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram46_right.bind (run row12077Orientation.signs 10 0x312021977295917475a891a497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_11_gram50_run0 : Option (Grid 12) := box12077_11_gram50_run0Rows.map Grid.ofRows
private theorem box12077_11_gram50_run0_eq : (box12077_11_gram46_right.bind (run row12077Orientation.signs 10 0x312021977295917475a891a497ba74bab4a9a9b8)) = box12077_11_gram50_run0 := by decide +kernel

private theorem box12077_11_gram50_run : box12077_11_gram46_right.bind (run row12077Orientation.signs 10 0x312021977295917475a891a497ba74bab4a9a9b8) = box12077_11_gram50_run0 :=
  box12077_11_gram50_run0_eq

def box12077_11_gram50 : Tree 12 := .close 10 0x312021977295917475a891a497ba74bab4a9a9b8
private theorem box12077_11_gram50_checked : box12077_11_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram50_run (by decide +kernel)

def box12077_11_gram46 : Tree 12 := .split 3 0xa9b797b887ba 10 11 (-196800792545669) box12077_11_gram47 box12077_11_gram50
private theorem box12077_11_gram46_checked : box12077_11_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram46_run box12077_11_gram46_left_eq box12077_11_gram46_right_eq box12077_11_gram47_checked box12077_11_gram50_checked

private def box12077_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram45_right.bind (run row12077Orientation.signs 4 0x97b8a96487baa6b8))).map Grid.toRows)
private def box12077_11_gram51_run0 : Option (Grid 12) := box12077_11_gram51_run0Rows.map Grid.ofRows
private theorem box12077_11_gram51_run0_eq : (box12077_11_gram45_right.bind (run row12077Orientation.signs 4 0x97b8a96487baa6b8)) = box12077_11_gram51_run0 := by decide +kernel

private theorem box12077_11_gram51_run : box12077_11_gram45_right.bind (run row12077Orientation.signs 4 0x97b8a96487baa6b8) = box12077_11_gram51_run0 :=
  box12077_11_gram51_run0_eq

private def box12077_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram51_run0 0 0 10 11 (-196800792545669) false).map Grid.toRows)
private def box12077_11_gram51_left : Option (Grid 12) := box12077_11_gram51_leftRows.map Grid.ofRows
private theorem box12077_11_gram51_left_eq : splitChild? row12077Orientation.signs box12077_11_gram51_run0 0 0 10 11 (-196800792545669) false = box12077_11_gram51_left := by decide +kernel

private def box12077_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram51_run0 0 0 10 11 (-196800792545669) true).map Grid.toRows)
private def box12077_11_gram51_right : Option (Grid 12) := box12077_11_gram51_rightRows.map Grid.ofRows
private theorem box12077_11_gram51_right_eq : splitChild? row12077Orientation.signs box12077_11_gram51_run0 0 0 10 11 (-196800792545669) true = box12077_11_gram51_right := by decide +kernel

private def box12077_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram51_left.bind (run row12077Orientation.signs 19 0x61bab1a761a7b1a4a194917297bab4a9a9b8a986729597b8a6b876b875a887baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_11_gram52_run0 : Option (Grid 12) := box12077_11_gram52_run0Rows.map Grid.ofRows
private theorem box12077_11_gram52_run0_eq : (box12077_11_gram51_left.bind (run row12077Orientation.signs 19 0x61bab1a761a7b1a4a194917297bab4a9a9b8a986729597b8a6b876b875a887baa6b9a9b8a9b7)) = box12077_11_gram52_run0 := by decide +kernel

private theorem box12077_11_gram52_run : box12077_11_gram51_left.bind (run row12077Orientation.signs 19 0x61bab1a761a7b1a4a194917297bab4a9a9b8a986729597b8a6b876b875a887baa6b9a9b8a9b7) = box12077_11_gram52_run0 :=
  box12077_11_gram52_run0_eq

def box12077_11_gram52 : Tree 12 := .close 19 0x61bab1a761a7b1a4a194917297bab4a9a9b8a986729597b8a6b876b875a887baa6b9a9b8a9b7
private theorem box12077_11_gram52_checked : box12077_11_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram52_run (by decide +kernel)

private def box12077_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram51_right.bind (run row12077Orientation.signs 17 0x91b7b1a791a7b1a4a194917297bab4a9a9b8a986729597b8a6b875a887baa6b9a9b8))).map Grid.toRows)
private def box12077_11_gram53_run0 : Option (Grid 12) := box12077_11_gram53_run0Rows.map Grid.ofRows
private theorem box12077_11_gram53_run0_eq : (box12077_11_gram51_right.bind (run row12077Orientation.signs 17 0x91b7b1a791a7b1a4a194917297bab4a9a9b8a986729597b8a6b875a887baa6b9a9b8)) = box12077_11_gram53_run0 := by decide +kernel

private theorem box12077_11_gram53_run : box12077_11_gram51_right.bind (run row12077Orientation.signs 17 0x91b7b1a791a7b1a4a194917297bab4a9a9b8a986729597b8a6b875a887baa6b9a9b8) = box12077_11_gram53_run0 :=
  box12077_11_gram53_run0_eq

def box12077_11_gram53 : Tree 12 := .close 17 0x91b7b1a791a7b1a4a194917297bab4a9a9b8a986729597b8a6b875a887baa6b9a9b8
private theorem box12077_11_gram53_checked : box12077_11_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram53_run (by decide +kernel)

def box12077_11_gram51 : Tree 12 := .split 4 0x97b8a96487baa6b8 10 11 (-196800792545669) box12077_11_gram52 box12077_11_gram53
private theorem box12077_11_gram51_checked : box12077_11_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram51_run box12077_11_gram51_left_eq box12077_11_gram51_right_eq box12077_11_gram52_checked box12077_11_gram53_checked

def box12077_11_gram45 : Tree 12 := .split 0 0x0 8 10 (-47885108687235) box12077_11_gram46 box12077_11_gram51
private theorem box12077_11_gram45_checked : box12077_11_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram45_run box12077_11_gram45_left_eq box12077_11_gram45_right_eq box12077_11_gram46_checked box12077_11_gram51_checked

private def box12077_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram44_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8))).map Grid.toRows)
private def box12077_11_gram54_run0 : Option (Grid 12) := box12077_11_gram54_run0Rows.map Grid.ofRows
private theorem box12077_11_gram54_run0_eq : (box12077_11_gram44_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8)) = box12077_11_gram54_run0 := by decide +kernel

private theorem box12077_11_gram54_run : box12077_11_gram44_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8) = box12077_11_gram54_run0 :=
  box12077_11_gram54_run0_eq

private def box12077_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram54_run0 0 0 8 10 (-47885108687235) false).map Grid.toRows)
private def box12077_11_gram54_left : Option (Grid 12) := box12077_11_gram54_leftRows.map Grid.ofRows
private theorem box12077_11_gram54_left_eq : splitChild? row12077Orientation.signs box12077_11_gram54_run0 0 0 8 10 (-47885108687235) false = box12077_11_gram54_left := by decide +kernel

private def box12077_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram54_run0 0 0 8 10 (-47885108687235) true).map Grid.toRows)
private def box12077_11_gram54_right : Option (Grid 12) := box12077_11_gram54_rightRows.map Grid.ofRows
private theorem box12077_11_gram54_right_eq : splitChild? row12077Orientation.signs box12077_11_gram54_run0 0 0 8 10 (-47885108687235) true = box12077_11_gram54_right := by decide +kernel

private def box12077_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram54_left.bind (run row12077Orientation.signs 4 0x75a887baa6b9a9b8))).map Grid.toRows)
private def box12077_11_gram55_run0 : Option (Grid 12) := box12077_11_gram55_run0Rows.map Grid.ofRows
private theorem box12077_11_gram55_run0_eq : (box12077_11_gram54_left.bind (run row12077Orientation.signs 4 0x75a887baa6b9a9b8)) = box12077_11_gram55_run0 := by decide +kernel

private theorem box12077_11_gram55_run : box12077_11_gram54_left.bind (run row12077Orientation.signs 4 0x75a887baa6b9a9b8) = box12077_11_gram55_run0 :=
  box12077_11_gram55_run0_eq

private def box12077_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram55_run0 0 0 10 11 (-173960149593593) false).map Grid.toRows)
private def box12077_11_gram55_left : Option (Grid 12) := box12077_11_gram55_leftRows.map Grid.ofRows
private theorem box12077_11_gram55_left_eq : splitChild? row12077Orientation.signs box12077_11_gram55_run0 0 0 10 11 (-173960149593593) false = box12077_11_gram55_left := by decide +kernel

private def box12077_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram55_run0 0 0 10 11 (-173960149593593) true).map Grid.toRows)
private def box12077_11_gram55_right : Option (Grid 12) := box12077_11_gram55_rightRows.map Grid.ofRows
private theorem box12077_11_gram55_right_eq : splitChild? row12077Orientation.signs box12077_11_gram55_run0 0 0 10 11 (-173960149593593) true = box12077_11_gram55_right := by decide +kernel

private def box12077_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram55_left.bind (run row12077Orientation.signs 9 0x312021977295917491a497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_11_gram56_run0 : Option (Grid 12) := box12077_11_gram56_run0Rows.map Grid.ofRows
private theorem box12077_11_gram56_run0_eq : (box12077_11_gram55_left.bind (run row12077Orientation.signs 9 0x312021977295917491a497ba74bab4a9a9b8)) = box12077_11_gram56_run0 := by decide +kernel

private theorem box12077_11_gram56_run : box12077_11_gram55_left.bind (run row12077Orientation.signs 9 0x312021977295917491a497ba74bab4a9a9b8) = box12077_11_gram56_run0 :=
  box12077_11_gram56_run0_eq

def box12077_11_gram56 : Tree 12 := .close 9 0x312021977295917491a497ba74bab4a9a9b8
private theorem box12077_11_gram56_checked : box12077_11_gram56.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram56_run (by decide +kernel)

private def box12077_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram55_right.bind (run row12077Orientation.signs 19 0x61a4a1946194917461749172613074ba76a863a8a387b4a6729591a497ba87bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_11_gram57_run0 : Option (Grid 12) := box12077_11_gram57_run0Rows.map Grid.ofRows
private theorem box12077_11_gram57_run0_eq : (box12077_11_gram55_right.bind (run row12077Orientation.signs 19 0x61a4a1946194917461749172613074ba76a863a8a387b4a6729591a497ba87bab4a9a9b8a6b8)) = box12077_11_gram57_run0 := by decide +kernel

private theorem box12077_11_gram57_run : box12077_11_gram55_right.bind (run row12077Orientation.signs 19 0x61a4a1946194917461749172613074ba76a863a8a387b4a6729591a497ba87bab4a9a9b8a6b8) = box12077_11_gram57_run0 :=
  box12077_11_gram57_run0_eq

def box12077_11_gram57 : Tree 12 := .close 19 0x61a4a1946194917461749172613074ba76a863a8a387b4a6729591a497ba87bab4a9a9b8a6b8
private theorem box12077_11_gram57_checked : box12077_11_gram57.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram57_run (by decide +kernel)

def box12077_11_gram55 : Tree 12 := .split 4 0x75a887baa6b9a9b8 10 11 (-173960149593593) box12077_11_gram56 box12077_11_gram57
private theorem box12077_11_gram55_checked : box12077_11_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram55_run box12077_11_gram55_left_eq box12077_11_gram55_right_eq box12077_11_gram56_checked box12077_11_gram57_checked

private def box12077_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram54_right.bind (run row12077Orientation.signs 32 0x304143a640a6a0636032a041403163a8a3b743a6a19491722130b3a863a8a3b772957263326097baa9b875a8b3a863a860a8b3a7a38787a6a98687baa6b876b8a085a083))).map Grid.toRows)
private def box12077_11_gram58_run0 : Option (Grid 12) := box12077_11_gram58_run0Rows.map Grid.ofRows
private theorem box12077_11_gram58_run0_eq : (box12077_11_gram54_right.bind (run row12077Orientation.signs 32 0x304143a640a6a0636032a041403163a8a3b743a6a19491722130b3a863a8a3b772957263326097baa9b875a8b3a863a860a8b3a7a38787a6a98687baa6b876b8a085a083)) = box12077_11_gram58_run0 := by decide +kernel

private def box12077_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram58_run0.bind (run row12077Orientation.signs 2 0x304143a6))).map Grid.toRows)
private def box12077_11_gram58_run32 : Option (Grid 12) := box12077_11_gram58_run32Rows.map Grid.ofRows
private theorem box12077_11_gram58_run32_eq : (box12077_11_gram58_run0.bind (run row12077Orientation.signs 2 0x304143a6)) = box12077_11_gram58_run32 := by decide +kernel

private theorem box12077_11_gram58_run : box12077_11_gram54_right.bind (run row12077Orientation.signs 34 0x304143a640a6a0636032a041403163a8a3b743a6a19491722130b3a863a8a3b772957263326097baa9b875a8b3a863a860a8b3a7a38787a6a98687baa6b876b8a085a083) = box12077_11_gram58_run32 :=
  run_from_eq row12077Orientation.signs 32 2 0x304143a640a6a0636032a041403163a8a3b743a6a19491722130b3a863a8a3b772957263326097baa9b875a8b3a863a860a8b3a7a38787a6a98687baa6b876b8a085a083 box12077_11_gram58_run0_eq (box12077_11_gram58_run32_eq)

def box12077_11_gram58 : Tree 12 := .close 34 0x304143a640a6a0636032a041403163a8a3b743a6a19491722130b3a863a8a3b772957263326097baa9b875a8b3a863a860a8b3a7a38787a6a98687baa6b876b8a085a083
private theorem box12077_11_gram58_checked : box12077_11_gram58.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram58_run (by decide +kernel)

def box12077_11_gram54 : Tree 12 := .split 3 0x87baa6b9a9b8 8 10 (-47885108687235) box12077_11_gram55 box12077_11_gram58
private theorem box12077_11_gram54_checked : box12077_11_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram54_run box12077_11_gram54_left_eq box12077_11_gram54_right_eq box12077_11_gram55_checked box12077_11_gram58_checked

def box12077_11_gram44 : Tree 12 := .split 0 0x0 10 11 (-185380471069631) box12077_11_gram45 box12077_11_gram54
private theorem box12077_11_gram44_checked : box12077_11_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram44_run box12077_11_gram44_left_eq box12077_11_gram44_right_eq box12077_11_gram45_checked box12077_11_gram54_checked

def box12077_11_gram20 : Tree 12 := .split 0 0x0 8 10 (-70274246969372) box12077_11_gram21 box12077_11_gram44
theorem box12077_11_gram20_checked : box12077_11_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram20_run box12077_11_gram20_left_eq box12077_11_gram20_right_eq box12077_11_gram21_checked box12077_11_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
