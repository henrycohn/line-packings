module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.Bounds

/-! # Gram checks for row 12077 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_10_gram20_run : box12077_10_gram19_left.bind (run row12077Orientation.signs 0 0x0) = box12077_10_gram19_left :=
  run_from_zero row12077Orientation.signs 0 box12077_10_gram19_left

private def box12077_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram19_left 0 0 8 10 (-69685450903132) false).map Grid.toRows)
private def box12077_10_gram20_left : Option (Grid 12) := box12077_10_gram20_leftRows.map Grid.ofRows
private theorem box12077_10_gram20_left_eq : splitChild? row12077Orientation.signs box12077_10_gram19_left 0 0 8 10 (-69685450903132) false = box12077_10_gram20_left := by decide +kernel

private def box12077_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram19_left 0 0 8 10 (-69685450903132) true).map Grid.toRows)
private def box12077_10_gram20_right : Option (Grid 12) := box12077_10_gram20_rightRows.map Grid.ofRows
private theorem box12077_10_gram20_right_eq : splitChild? row12077Orientation.signs box12077_10_gram19_left 0 0 8 10 (-69685450903132) true = box12077_10_gram20_right := by decide +kernel

private theorem box12077_10_gram21_run : box12077_10_gram20_left.bind (run row12077Orientation.signs 0 0x0) = box12077_10_gram20_left :=
  run_from_zero row12077Orientation.signs 0 box12077_10_gram20_left

private def box12077_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram20_left 0 0 10 11 (-184920933208459) false).map Grid.toRows)
private def box12077_10_gram21_left : Option (Grid 12) := box12077_10_gram21_leftRows.map Grid.ofRows
private theorem box12077_10_gram21_left_eq : splitChild? row12077Orientation.signs box12077_10_gram20_left 0 0 10 11 (-184920933208459) false = box12077_10_gram21_left := by decide +kernel

private def box12077_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram20_left 0 0 10 11 (-184920933208459) true).map Grid.toRows)
private def box12077_10_gram21_right : Option (Grid 12) := box12077_10_gram21_rightRows.map Grid.ofRows
private theorem box12077_10_gram21_right_eq : splitChild? row12077Orientation.signs box12077_10_gram20_left 0 0 10 11 (-184920933208459) true = box12077_10_gram21_right := by decide +kernel

private def box12077_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram21_left.bind (run row12077Orientation.signs 2 0xa6b9a9b7))).map Grid.toRows)
private def box12077_10_gram22_run0 : Option (Grid 12) := box12077_10_gram22_run0Rows.map Grid.ofRows
private theorem box12077_10_gram22_run0_eq : (box12077_10_gram21_left.bind (run row12077Orientation.signs 2 0xa6b9a9b7)) = box12077_10_gram22_run0 := by decide +kernel

private theorem box12077_10_gram22_run : box12077_10_gram21_left.bind (run row12077Orientation.signs 2 0xa6b9a9b7) = box12077_10_gram22_run0 :=
  box12077_10_gram22_run0_eq

private def box12077_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram22_run0 0 0 8 10 (-92325316922573) false).map Grid.toRows)
private def box12077_10_gram22_left : Option (Grid 12) := box12077_10_gram22_leftRows.map Grid.ofRows
private theorem box12077_10_gram22_left_eq : splitChild? row12077Orientation.signs box12077_10_gram22_run0 0 0 8 10 (-92325316922573) false = box12077_10_gram22_left := by decide +kernel

private def box12077_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram22_run0 0 0 8 10 (-92325316922573) true).map Grid.toRows)
private def box12077_10_gram22_right : Option (Grid 12) := box12077_10_gram22_rightRows.map Grid.ofRows
private theorem box12077_10_gram22_right_eq : splitChild? row12077Orientation.signs box12077_10_gram22_run0 0 0 8 10 (-92325316922573) true = box12077_10_gram22_right := by decide +kernel

private def box12077_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram22_left.bind (run row12077Orientation.signs 6 0x97baa9b8a3b884a6a285a684))).map Grid.toRows)
private def box12077_10_gram23_run0 : Option (Grid 12) := box12077_10_gram23_run0Rows.map Grid.ofRows
private theorem box12077_10_gram23_run0_eq : (box12077_10_gram22_left.bind (run row12077Orientation.signs 6 0x97baa9b8a3b884a6a285a684)) = box12077_10_gram23_run0 := by decide +kernel

private theorem box12077_10_gram23_run : box12077_10_gram22_left.bind (run row12077Orientation.signs 6 0x97baa9b8a3b884a6a285a684) = box12077_10_gram23_run0 :=
  box12077_10_gram23_run0_eq

private def box12077_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram23_run0 0 0 10 11 (-196386305661617) false).map Grid.toRows)
private def box12077_10_gram23_left : Option (Grid 12) := box12077_10_gram23_leftRows.map Grid.ofRows
private theorem box12077_10_gram23_left_eq : splitChild? row12077Orientation.signs box12077_10_gram23_run0 0 0 10 11 (-196386305661617) false = box12077_10_gram23_left := by decide +kernel

private def box12077_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram23_run0 0 0 10 11 (-196386305661617) true).map Grid.toRows)
private def box12077_10_gram23_right : Option (Grid 12) := box12077_10_gram23_rightRows.map Grid.ofRows
private theorem box12077_10_gram23_right_eq : splitChild? row12077Orientation.signs box12077_10_gram23_run0 0 0 10 11 (-196386305661617) true = box12077_10_gram23_right := by decide +kernel

private def box12077_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram23_left.bind (run row12077Orientation.signs 26 0xa1b7b1a7b194a19491749183816361746130639893b8b3a793b676b863b8a3b7b3a797ba87ba74baa9b8a3b8b4a8a9b7a3b7b3a7))).map Grid.toRows)
private def box12077_10_gram24_run0 : Option (Grid 12) := box12077_10_gram24_run0Rows.map Grid.ofRows
private theorem box12077_10_gram24_run0_eq : (box12077_10_gram23_left.bind (run row12077Orientation.signs 26 0xa1b7b1a7b194a19491749183816361746130639893b8b3a793b676b863b8a3b7b3a797ba87ba74baa9b8a3b8b4a8a9b7a3b7b3a7)) = box12077_10_gram24_run0 := by decide +kernel

private theorem box12077_10_gram24_run : box12077_10_gram23_left.bind (run row12077Orientation.signs 26 0xa1b7b1a7b194a19491749183816361746130639893b8b3a793b676b863b8a3b7b3a797ba87ba74baa9b8a3b8b4a8a9b7a3b7b3a7) = box12077_10_gram24_run0 :=
  box12077_10_gram24_run0_eq

def box12077_10_gram24 : Tree 12 := .close 26 0xa1b7b1a7b194a19491749183816361746130639893b8b3a793b676b863b8a3b7b3a797ba87ba74baa9b8a3b8b4a8a9b7a3b7b3a7
private theorem box12077_10_gram24_checked : box12077_10_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram24_run (by decide +kernel)

private def box12077_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram23_right.bind (run row12077Orientation.signs 18 0x603232604031a3b7b3a743a660844031a6b8a3b7b3a743a697ba87baa6b984b9b4a9a9b8))).map Grid.toRows)
private def box12077_10_gram25_run0 : Option (Grid 12) := box12077_10_gram25_run0Rows.map Grid.ofRows
private theorem box12077_10_gram25_run0_eq : (box12077_10_gram23_right.bind (run row12077Orientation.signs 18 0x603232604031a3b7b3a743a660844031a6b8a3b7b3a743a697ba87baa6b984b9b4a9a9b8)) = box12077_10_gram25_run0 := by decide +kernel

private theorem box12077_10_gram25_run : box12077_10_gram23_right.bind (run row12077Orientation.signs 18 0x603232604031a3b7b3a743a660844031a6b8a3b7b3a743a697ba87baa6b984b9b4a9a9b8) = box12077_10_gram25_run0 :=
  box12077_10_gram25_run0_eq

private def box12077_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram25_run0 0 0 8 10 (-103645249932293) false).map Grid.toRows)
private def box12077_10_gram25_left : Option (Grid 12) := box12077_10_gram25_leftRows.map Grid.ofRows
private theorem box12077_10_gram25_left_eq : splitChild? row12077Orientation.signs box12077_10_gram25_run0 0 0 8 10 (-103645249932293) false = box12077_10_gram25_left := by decide +kernel

private def box12077_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram25_run0 0 0 8 10 (-103645249932293) true).map Grid.toRows)
private def box12077_10_gram25_right : Option (Grid 12) := box12077_10_gram25_rightRows.map Grid.ofRows
private theorem box12077_10_gram25_right_eq : splitChild? row12077Orientation.signs box12077_10_gram25_run0 0 0 8 10 (-103645249932293) true = box12077_10_gram25_right := by decide +kernel

private def box12077_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram25_left.bind (run row12077Orientation.signs 32 0x63212130321061a921a963986198a1b7b1a791a791a4b194a19471948193b17391a261a261302130321093b863b8b3a7a197219793a6a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b8a3b875a882a6a285))).map Grid.toRows)
private def box12077_10_gram26_run0 : Option (Grid 12) := box12077_10_gram26_run0Rows.map Grid.ofRows
private theorem box12077_10_gram26_run0_eq : (box12077_10_gram25_left.bind (run row12077Orientation.signs 32 0x63212130321061a921a963986198a1b7b1a791a791a4b194a19471948193b17391a261a261302130321093b863b8b3a7a197219793a6a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b8a3b875a882a6a285)) = box12077_10_gram26_run0 := by decide +kernel

private def box12077_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram26_run0.bind (run row12077Orientation.signs 15 0x63212130321061a921a963986198a1b7b1a791a791a4b194a19471948193))).map Grid.toRows)
private def box12077_10_gram26_run32 : Option (Grid 12) := box12077_10_gram26_run32Rows.map Grid.ofRows
private theorem box12077_10_gram26_run32_eq : (box12077_10_gram26_run0.bind (run row12077Orientation.signs 15 0x63212130321061a921a963986198a1b7b1a791a791a4b194a19471948193)) = box12077_10_gram26_run32 := by decide +kernel

private theorem box12077_10_gram26_run : box12077_10_gram25_left.bind (run row12077Orientation.signs 47 0x63212130321061a921a963986198a1b7b1a791a791a4b194a19471948193b17391a261a261302130321093b863b8b3a7a197219793a6a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b8a3b875a882a6a285) = box12077_10_gram26_run32 :=
  run_from_eq row12077Orientation.signs 32 15 0x63212130321061a921a963986198a1b7b1a791a791a4b194a19471948193b17391a261a261302130321093b863b8b3a7a197219793a6a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b8a3b875a882a6a285 box12077_10_gram26_run0_eq (box12077_10_gram26_run32_eq)

def box12077_10_gram26 : Tree 12 := .close 47 0x63212130321061a921a963986198a1b7b1a791a791a4b194a19471948193b17391a261a261302130321093b863b8b3a7a197219793a6a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b8a3b875a882a6a285
private theorem box12077_10_gram26_checked : box12077_10_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram26_run (by decide +kernel)

private def box12077_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram25_right.bind (run row12077Orientation.signs 26 0x2041423140314321213043203210219743a6729591a4403175a8a197a38743a64286917297ba87ba64b9b4a972a9a9b8a6b882a6))).map Grid.toRows)
private def box12077_10_gram27_run0 : Option (Grid 12) := box12077_10_gram27_run0Rows.map Grid.ofRows
private theorem box12077_10_gram27_run0_eq : (box12077_10_gram25_right.bind (run row12077Orientation.signs 26 0x2041423140314321213043203210219743a6729591a4403175a8a197a38743a64286917297ba87ba64b9b4a972a9a9b8a6b882a6)) = box12077_10_gram27_run0 := by decide +kernel

private theorem box12077_10_gram27_run : box12077_10_gram25_right.bind (run row12077Orientation.signs 26 0x2041423140314321213043203210219743a6729591a4403175a8a197a38743a64286917297ba87ba64b9b4a972a9a9b8a6b882a6) = box12077_10_gram27_run0 :=
  box12077_10_gram27_run0_eq

def box12077_10_gram27 : Tree 12 := .close 26 0x2041423140314321213043203210219743a6729591a4403175a8a197a38743a64286917297ba87ba64b9b4a972a9a9b8a6b882a6
private theorem box12077_10_gram27_checked : box12077_10_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram27_run (by decide +kernel)

def box12077_10_gram25 : Tree 12 := .split 18 0x603232604031a3b7b3a743a660844031a6b8a3b7b3a743a697ba87baa6b984b9b4a9a9b8 8 10 (-103645249932293) box12077_10_gram26 box12077_10_gram27
private theorem box12077_10_gram25_checked : box12077_10_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram25_run box12077_10_gram25_left_eq box12077_10_gram25_right_eq box12077_10_gram26_checked box12077_10_gram27_checked

def box12077_10_gram23 : Tree 12 := .split 6 0x97baa9b8a3b884a6a285a684 10 11 (-196386305661617) box12077_10_gram24 box12077_10_gram25
private theorem box12077_10_gram23_checked : box12077_10_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram23_run box12077_10_gram23_left_eq box12077_10_gram23_right_eq box12077_10_gram24_checked box12077_10_gram25_checked

private def box12077_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram22_right.bind (run row12077Orientation.signs 2 0x97b887ba))).map Grid.toRows)
private def box12077_10_gram28_run0 : Option (Grid 12) := box12077_10_gram28_run0Rows.map Grid.ofRows
private theorem box12077_10_gram28_run0_eq : (box12077_10_gram22_right.bind (run row12077Orientation.signs 2 0x97b887ba)) = box12077_10_gram28_run0 := by decide +kernel

private theorem box12077_10_gram28_run : box12077_10_gram22_right.bind (run row12077Orientation.signs 2 0x97b887ba) = box12077_10_gram28_run0 :=
  box12077_10_gram28_run0_eq

private def box12077_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram28_run0 0 0 10 11 (-196386305661617) false).map Grid.toRows)
private def box12077_10_gram28_left : Option (Grid 12) := box12077_10_gram28_leftRows.map Grid.ofRows
private theorem box12077_10_gram28_left_eq : splitChild? row12077Orientation.signs box12077_10_gram28_run0 0 0 10 11 (-196386305661617) false = box12077_10_gram28_left := by decide +kernel

private def box12077_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram28_run0 0 0 10 11 (-196386305661617) true).map Grid.toRows)
private def box12077_10_gram28_right : Option (Grid 12) := box12077_10_gram28_rightRows.map Grid.ofRows
private theorem box12077_10_gram28_right_eq : splitChild? row12077Orientation.signs box12077_10_gram28_run0 0 0 10 11 (-196386305661617) true = box12077_10_gram28_right := by decide +kernel

private def box12077_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram28_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_10_gram29_run0 : Option (Grid 12) := box12077_10_gram29_run0Rows.map Grid.ofRows
private theorem box12077_10_gram29_run0_eq : (box12077_10_gram28_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a9b7)) = box12077_10_gram29_run0 := by decide +kernel

private theorem box12077_10_gram29_run : box12077_10_gram28_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a9b7) = box12077_10_gram29_run0 :=
  box12077_10_gram29_run0_eq

private def box12077_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram29_run0 0 0 8 10 (-81005383912853) false).map Grid.toRows)
private def box12077_10_gram29_left : Option (Grid 12) := box12077_10_gram29_leftRows.map Grid.ofRows
private theorem box12077_10_gram29_left_eq : splitChild? row12077Orientation.signs box12077_10_gram29_run0 0 0 8 10 (-81005383912853) false = box12077_10_gram29_left := by decide +kernel

private def box12077_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram29_run0 0 0 8 10 (-81005383912853) true).map Grid.toRows)
private def box12077_10_gram29_right : Option (Grid 12) := box12077_10_gram29_rightRows.map Grid.ofRows
private theorem box12077_10_gram29_right_eq : splitChild? row12077Orientation.signs box12077_10_gram29_run0 0 0 8 10 (-81005383912853) true = box12077_10_gram29_right := by decide +kernel

private def box12077_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram29_left.bind (run row12077Orientation.signs 16 0x41a6a19661a4a194619491849174817397ba87ba74ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_10_gram30_run0 : Option (Grid 12) := box12077_10_gram30_run0Rows.map Grid.ofRows
private theorem box12077_10_gram30_run0_eq : (box12077_10_gram29_left.bind (run row12077Orientation.signs 16 0x41a6a19661a4a194619491849174817397ba87ba74ba84b964b9b4a9a9b8a6b8)) = box12077_10_gram30_run0 := by decide +kernel

private theorem box12077_10_gram30_run : box12077_10_gram29_left.bind (run row12077Orientation.signs 16 0x41a6a19661a4a194619491849174817397ba87ba74ba84b964b9b4a9a9b8a6b8) = box12077_10_gram30_run0 :=
  box12077_10_gram30_run0_eq

def box12077_10_gram30 : Tree 12 := .close 16 0x41a6a19661a4a194619491849174817397ba87ba74ba84b964b9b4a9a9b8a6b8
private theorem box12077_10_gram30_checked : box12077_10_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram30_run (by decide +kernel)

private def box12077_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram29_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_10_gram31_run0 : Option (Grid 12) := box12077_10_gram31_run0Rows.map Grid.ofRows
private theorem box12077_10_gram31_run0_eq : (box12077_10_gram29_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8)) = box12077_10_gram31_run0 := by decide +kernel

private theorem box12077_10_gram31_run : box12077_10_gram29_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8) = box12077_10_gram31_run0 :=
  box12077_10_gram31_run0_eq

def box12077_10_gram31 : Tree 12 := .close 9 0x312021977295917497ba74bab4a9a9b875a8
private theorem box12077_10_gram31_checked : box12077_10_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram31_run (by decide +kernel)

def box12077_10_gram29 : Tree 12 := .split 3 0xa6b9a9b8a9b7 8 10 (-81005383912853) box12077_10_gram30 box12077_10_gram31
private theorem box12077_10_gram29_checked : box12077_10_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram29_run box12077_10_gram29_left_eq box12077_10_gram29_right_eq box12077_10_gram30_checked box12077_10_gram31_checked

private def box12077_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram28_right.bind (run row12077Orientation.signs 7 0x729576b875a897ba87baa6b9a9b8))).map Grid.toRows)
private def box12077_10_gram32_run0 : Option (Grid 12) := box12077_10_gram32_run0Rows.map Grid.ofRows
private theorem box12077_10_gram32_run0_eq : (box12077_10_gram28_right.bind (run row12077Orientation.signs 7 0x729576b875a897ba87baa6b9a9b8)) = box12077_10_gram32_run0 := by decide +kernel

private theorem box12077_10_gram32_run : box12077_10_gram28_right.bind (run row12077Orientation.signs 7 0x729576b875a897ba87baa6b9a9b8) = box12077_10_gram32_run0 :=
  box12077_10_gram32_run0_eq

private def box12077_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram32_run0 0 0 8 10 (-81005383912853) false).map Grid.toRows)
private def box12077_10_gram32_left : Option (Grid 12) := box12077_10_gram32_leftRows.map Grid.ofRows
private theorem box12077_10_gram32_left_eq : splitChild? row12077Orientation.signs box12077_10_gram32_run0 0 0 8 10 (-81005383912853) false = box12077_10_gram32_left := by decide +kernel

private def box12077_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram32_run0 0 0 8 10 (-81005383912853) true).map Grid.toRows)
private def box12077_10_gram32_right : Option (Grid 12) := box12077_10_gram32_rightRows.map Grid.ofRows
private theorem box12077_10_gram32_right_eq : splitChild? row12077Orientation.signs box12077_10_gram32_run0 0 0 8 10 (-81005383912853) true = box12077_10_gram32_right := by decide +kernel

private def box12077_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram32_left.bind (run row12077Orientation.signs 15 0x71a6a19661a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b8a285))).map Grid.toRows)
private def box12077_10_gram33_run0 : Option (Grid 12) := box12077_10_gram33_run0Rows.map Grid.ofRows
private theorem box12077_10_gram33_run0_eq : (box12077_10_gram32_left.bind (run row12077Orientation.signs 15 0x71a6a19661a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b8a285)) = box12077_10_gram33_run0 := by decide +kernel

private theorem box12077_10_gram33_run : box12077_10_gram32_left.bind (run row12077Orientation.signs 15 0x71a6a19661a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b8a285) = box12077_10_gram33_run0 :=
  box12077_10_gram33_run0_eq

def box12077_10_gram33 : Tree 12 := .close 15 0x71a6a19661a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b8a285
private theorem box12077_10_gram33_checked : box12077_10_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram33_run (by decide +kernel)

private def box12077_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram32_right.bind (run row12077Orientation.signs 14 0xa197a196917661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_10_gram34_run0 : Option (Grid 12) := box12077_10_gram34_run0Rows.map Grid.ofRows
private theorem box12077_10_gram34_run0_eq : (box12077_10_gram32_right.bind (run row12077Orientation.signs 14 0xa197a196917661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8)) = box12077_10_gram34_run0 := by decide +kernel

private theorem box12077_10_gram34_run : box12077_10_gram32_right.bind (run row12077Orientation.signs 14 0xa197a196917661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8) = box12077_10_gram34_run0 :=
  box12077_10_gram34_run0_eq

def box12077_10_gram34 : Tree 12 := .close 14 0xa197a196917661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8
private theorem box12077_10_gram34_checked : box12077_10_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram34_run (by decide +kernel)

def box12077_10_gram32 : Tree 12 := .split 7 0x729576b875a897ba87baa6b9a9b8 8 10 (-81005383912853) box12077_10_gram33 box12077_10_gram34
private theorem box12077_10_gram32_checked : box12077_10_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram32_run box12077_10_gram32_left_eq box12077_10_gram32_right_eq box12077_10_gram33_checked box12077_10_gram34_checked

def box12077_10_gram28 : Tree 12 := .split 2 0x97b887ba 10 11 (-196386305661617) box12077_10_gram29 box12077_10_gram32
private theorem box12077_10_gram28_checked : box12077_10_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram28_run box12077_10_gram28_left_eq box12077_10_gram28_right_eq box12077_10_gram29_checked box12077_10_gram32_checked

def box12077_10_gram22 : Tree 12 := .split 2 0xa6b9a9b7 8 10 (-92325316922573) box12077_10_gram23 box12077_10_gram28
private theorem box12077_10_gram22_checked : box12077_10_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram22_run box12077_10_gram22_left_eq box12077_10_gram22_right_eq box12077_10_gram23_checked box12077_10_gram28_checked

private theorem box12077_10_gram35_run : box12077_10_gram21_right.bind (run row12077Orientation.signs 0 0x0) = box12077_10_gram21_right :=
  run_from_zero row12077Orientation.signs 0 box12077_10_gram21_right

private def box12077_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram21_right 0 0 8 10 (-92325316922573) false).map Grid.toRows)
private def box12077_10_gram35_left : Option (Grid 12) := box12077_10_gram35_leftRows.map Grid.ofRows
private theorem box12077_10_gram35_left_eq : splitChild? row12077Orientation.signs box12077_10_gram21_right 0 0 8 10 (-92325316922573) false = box12077_10_gram35_left := by decide +kernel

private def box12077_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram21_right 0 0 8 10 (-92325316922573) true).map Grid.toRows)
private def box12077_10_gram35_right : Option (Grid 12) := box12077_10_gram35_rightRows.map Grid.ofRows
private theorem box12077_10_gram35_right_eq : splitChild? row12077Orientation.signs box12077_10_gram21_right 0 0 8 10 (-92325316922573) true = box12077_10_gram35_right := by decide +kernel

private def box12077_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285))).map Grid.toRows)
private def box12077_10_gram36_run0 : Option (Grid 12) := box12077_10_gram36_run0Rows.map Grid.ofRows
private theorem box12077_10_gram36_run0_eq : (box12077_10_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285)) = box12077_10_gram36_run0 := by decide +kernel

private theorem box12077_10_gram36_run : box12077_10_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285) = box12077_10_gram36_run0 :=
  box12077_10_gram36_run0_eq

private def box12077_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram36_run0 0 0 10 11 (-173455560755301) false).map Grid.toRows)
private def box12077_10_gram36_left : Option (Grid 12) := box12077_10_gram36_leftRows.map Grid.ofRows
private theorem box12077_10_gram36_left_eq : splitChild? row12077Orientation.signs box12077_10_gram36_run0 0 0 10 11 (-173455560755301) false = box12077_10_gram36_left := by decide +kernel

private def box12077_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram36_run0 0 0 10 11 (-173455560755301) true).map Grid.toRows)
private def box12077_10_gram36_right : Option (Grid 12) := box12077_10_gram36_rightRows.map Grid.ofRows
private theorem box12077_10_gram36_right_eq : splitChild? row12077Orientation.signs box12077_10_gram36_run0 0 0 10 11 (-173455560755301) true = box12077_10_gram36_right := by decide +kernel

private def box12077_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram36_left.bind (run row12077Orientation.signs 4 0x403197ba87baa6b8))).map Grid.toRows)
private def box12077_10_gram37_run0 : Option (Grid 12) := box12077_10_gram37_run0Rows.map Grid.ofRows
private theorem box12077_10_gram37_run0_eq : (box12077_10_gram36_left.bind (run row12077Orientation.signs 4 0x403197ba87baa6b8)) = box12077_10_gram37_run0 := by decide +kernel

private theorem box12077_10_gram37_run : box12077_10_gram36_left.bind (run row12077Orientation.signs 4 0x403197ba87baa6b8) = box12077_10_gram37_run0 :=
  box12077_10_gram37_run0_eq

private def box12077_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram37_run0 0 0 8 10 (-103645249932293) false).map Grid.toRows)
private def box12077_10_gram37_left : Option (Grid 12) := box12077_10_gram37_leftRows.map Grid.ofRows
private theorem box12077_10_gram37_left_eq : splitChild? row12077Orientation.signs box12077_10_gram37_run0 0 0 8 10 (-103645249932293) false = box12077_10_gram37_left := by decide +kernel

private def box12077_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram37_run0 0 0 8 10 (-103645249932293) true).map Grid.toRows)
private def box12077_10_gram37_right : Option (Grid 12) := box12077_10_gram37_rightRows.map Grid.ofRows
private theorem box12077_10_gram37_right_eq : splitChild? row12077Orientation.signs box12077_10_gram37_run0 0 0 8 10 (-103645249932293) true = box12077_10_gram37_right := by decide +kernel

private def box12077_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram37_left.bind (run row12077Orientation.signs 32 0x61b86198b1a791a781a7a1976197b1a6b1a491a461a4a1947194617491a261a221306120321076b8a1972197a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b875a882a6a285))).map Grid.toRows)
private def box12077_10_gram38_run0 : Option (Grid 12) := box12077_10_gram38_run0Rows.map Grid.ofRows
private theorem box12077_10_gram38_run0_eq : (box12077_10_gram37_left.bind (run row12077Orientation.signs 32 0x61b86198b1a791a781a7a1976197b1a6b1a491a461a4a1947194617491a261a221306120321076b8a1972197a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b875a882a6a285)) = box12077_10_gram38_run0 := by decide +kernel

private def box12077_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram38_run0.bind (run row12077Orientation.signs 9 0x61b86198b1a791a781a7a1976197b1a6b1a4))).map Grid.toRows)
private def box12077_10_gram38_run32 : Option (Grid 12) := box12077_10_gram38_run32Rows.map Grid.ofRows
private theorem box12077_10_gram38_run32_eq : (box12077_10_gram38_run0.bind (run row12077Orientation.signs 9 0x61b86198b1a791a781a7a1976197b1a6b1a4)) = box12077_10_gram38_run32 := by decide +kernel

private theorem box12077_10_gram38_run : box12077_10_gram37_left.bind (run row12077Orientation.signs 41 0x61b86198b1a791a781a7a1976197b1a6b1a491a461a4a1947194617491a261a221306120321076b8a1972197a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b875a882a6a285) = box12077_10_gram38_run32 :=
  run_from_eq row12077Orientation.signs 32 9 0x61b86198b1a791a781a7a1976197b1a6b1a491a461a4a1947194617491a261a221306120321076b8a1972197a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b875a882a6a285 box12077_10_gram38_run0_eq (box12077_10_gram38_run32_eq)

def box12077_10_gram38 : Tree 12 := .close 41 0x61b86198b1a791a781a7a1976197b1a6b1a491a461a4a1947194617491a261a221306120321076b8a1972197a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b875a882a6a285
private theorem box12077_10_gram38_checked : box12077_10_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram38_run (by decide +kernel)

private def box12077_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram37_right.bind (run row12077Orientation.signs 17 0x312032a8219792b682b6b295729591a495b8b5a8b5a7a197a38797ba87baa9b875a8))).map Grid.toRows)
private def box12077_10_gram39_run0 : Option (Grid 12) := box12077_10_gram39_run0Rows.map Grid.ofRows
private theorem box12077_10_gram39_run0_eq : (box12077_10_gram37_right.bind (run row12077Orientation.signs 17 0x312032a8219792b682b6b295729591a495b8b5a8b5a7a197a38797ba87baa9b875a8)) = box12077_10_gram39_run0 := by decide +kernel

private theorem box12077_10_gram39_run : box12077_10_gram37_right.bind (run row12077Orientation.signs 17 0x312032a8219792b682b6b295729591a495b8b5a8b5a7a197a38797ba87baa9b875a8) = box12077_10_gram39_run0 :=
  box12077_10_gram39_run0_eq

def box12077_10_gram39 : Tree 12 := .close 17 0x312032a8219792b682b6b295729591a495b8b5a8b5a7a197a38797ba87baa9b875a8
private theorem box12077_10_gram39_checked : box12077_10_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram39_run (by decide +kernel)

def box12077_10_gram37 : Tree 12 := .split 4 0x403197ba87baa6b8 8 10 (-103645249932293) box12077_10_gram38 box12077_10_gram39
private theorem box12077_10_gram37_checked : box12077_10_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram37_run box12077_10_gram37_left_eq box12077_10_gram37_right_eq box12077_10_gram38_checked box12077_10_gram39_checked

private def box12077_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram36_right.bind (run row12077Orientation.signs 32 0x6532321021a953b8a1b7b3a7b1a791a7a385a285b194a1945392b132913221303210219792b6b286b29582957295917275a995b865b8b5a8b5a793a67295a685b173658275a8b3a7a38782a6a37697ba87bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_10_gram40_run0 : Option (Grid 12) := box12077_10_gram40_run0Rows.map Grid.ofRows
private theorem box12077_10_gram40_run0_eq : (box12077_10_gram36_right.bind (run row12077Orientation.signs 32 0x6532321021a953b8a1b7b3a7b1a791a7a385a285b194a1945392b132913221303210219792b6b286b29582957295917275a995b865b8b5a8b5a793a67295a685b173658275a8b3a7a38782a6a37697ba87bab4a9a9b8a6b8)) = box12077_10_gram40_run0 := by decide +kernel

private def box12077_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram40_run0.bind (run row12077Orientation.signs 12 0x6532321021a953b8a1b7b3a7b1a791a7a385a285b194a194))).map Grid.toRows)
private def box12077_10_gram40_run32 : Option (Grid 12) := box12077_10_gram40_run32Rows.map Grid.ofRows
private theorem box12077_10_gram40_run32_eq : (box12077_10_gram40_run0.bind (run row12077Orientation.signs 12 0x6532321021a953b8a1b7b3a7b1a791a7a385a285b194a194)) = box12077_10_gram40_run32 := by decide +kernel

private theorem box12077_10_gram40_run : box12077_10_gram36_right.bind (run row12077Orientation.signs 44 0x6532321021a953b8a1b7b3a7b1a791a7a385a285b194a1945392b132913221303210219792b6b286b29582957295917275a995b865b8b5a8b5a793a67295a685b173658275a8b3a7a38782a6a37697ba87bab4a9a9b8a6b8) = box12077_10_gram40_run32 :=
  run_from_eq row12077Orientation.signs 32 12 0x6532321021a953b8a1b7b3a7b1a791a7a385a285b194a1945392b132913221303210219792b6b286b29582957295917275a995b865b8b5a8b5a793a67295a685b173658275a8b3a7a38782a6a37697ba87bab4a9a9b8a6b8 box12077_10_gram40_run0_eq (box12077_10_gram40_run32_eq)

def box12077_10_gram40 : Tree 12 := .close 44 0x6532321021a953b8a1b7b3a7b1a791a7a385a285b194a1945392b132913221303210219792b6b286b29582957295917275a995b865b8b5a8b5a793a67295a685b173658275a8b3a7a38782a6a37697ba87bab4a9a9b8a6b8
private theorem box12077_10_gram40_checked : box12077_10_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram40_run (by decide +kernel)

def box12077_10_gram36 : Tree 12 := .split 3 0xa6b9a9b8a285 10 11 (-173455560755301) box12077_10_gram37 box12077_10_gram40
private theorem box12077_10_gram36_checked : box12077_10_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram36_run box12077_10_gram36_left_eq box12077_10_gram36_right_eq box12077_10_gram37_checked box12077_10_gram40_checked

private def box12077_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram35_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_10_gram41_run0 : Option (Grid 12) := box12077_10_gram41_run0Rows.map Grid.ofRows
private theorem box12077_10_gram41_run0_eq : (box12077_10_gram35_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_10_gram41_run0 := by decide +kernel

private theorem box12077_10_gram41_run : box12077_10_gram35_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_10_gram41_run0 :=
  box12077_10_gram41_run0_eq

private def box12077_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram41_run0 0 0 10 11 (-173455560755301) false).map Grid.toRows)
private def box12077_10_gram41_left : Option (Grid 12) := box12077_10_gram41_leftRows.map Grid.ofRows
private theorem box12077_10_gram41_left_eq : splitChild? row12077Orientation.signs box12077_10_gram41_run0 0 0 10 11 (-173455560755301) false = box12077_10_gram41_left := by decide +kernel

private def box12077_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram41_run0 0 0 10 11 (-173455560755301) true).map Grid.toRows)
private def box12077_10_gram41_right : Option (Grid 12) := box12077_10_gram41_rightRows.map Grid.ofRows
private theorem box12077_10_gram41_right_eq : splitChild? row12077Orientation.signs box12077_10_gram41_run0 0 0 10 11 (-173455560755301) true = box12077_10_gram41_right := by decide +kernel

private def box12077_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram41_left.bind (run row12077Orientation.signs 32 0xa3b8b3a7a3644320a3b863a8b3a7a3644031432042864031432082b64286b29582958265403165b995b8b5a8b5a743a675a8a38787ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_10_gram42_run0 : Option (Grid 12) := box12077_10_gram42_run0Rows.map Grid.ofRows
private theorem box12077_10_gram42_run0_eq : (box12077_10_gram41_left.bind (run row12077Orientation.signs 32 0xa3b8b3a7a3644320a3b863a8b3a7a3644031432042864031432082b64286b29582958265403165b995b8b5a8b5a743a675a8a38787ba84b964b9b4a9a9b8a6b8)) = box12077_10_gram42_run0 := by decide +kernel

private theorem box12077_10_gram42_run : box12077_10_gram41_left.bind (run row12077Orientation.signs 32 0xa3b8b3a7a3644320a3b863a8b3a7a3644031432042864031432082b64286b29582958265403165b995b8b5a8b5a743a675a8a38787ba84b964b9b4a9a9b8a6b8) = box12077_10_gram42_run0 :=
  box12077_10_gram42_run0_eq

def box12077_10_gram42 : Tree 12 := .close 32 0xa3b8b3a7a3644320a3b863a8b3a7a3644031432042864031432082b64286b29582958265403165b995b8b5a8b5a743a675a8a38787ba84b964b9b4a9a9b8a6b8
private theorem box12077_10_gram42_checked : box12077_10_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram42_run (by decide +kernel)

private def box12077_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram41_right.bind (run row12077Orientation.signs 28 0x432043baa3b8b3a7a3644031432042b6b286b29582958265403195b865b8b5a8b5a743a665a375a863a853a8a387a37687bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_10_gram43_run0 : Option (Grid 12) := box12077_10_gram43_run0Rows.map Grid.ofRows
private theorem box12077_10_gram43_run0_eq : (box12077_10_gram41_right.bind (run row12077Orientation.signs 28 0x432043baa3b8b3a7a3644031432042b6b286b29582958265403195b865b8b5a8b5a743a665a375a863a853a8a387a37687bab4a9a9b8a6b8)) = box12077_10_gram43_run0 := by decide +kernel

private theorem box12077_10_gram43_run : box12077_10_gram41_right.bind (run row12077Orientation.signs 28 0x432043baa3b8b3a7a3644031432042b6b286b29582958265403195b865b8b5a8b5a743a665a375a863a853a8a387a37687bab4a9a9b8a6b8) = box12077_10_gram43_run0 :=
  box12077_10_gram43_run0_eq

def box12077_10_gram43 : Tree 12 := .close 28 0x432043baa3b8b3a7a3644031432042b6b286b29582958265403195b865b8b5a8b5a743a665a375a863a853a8a387a37687bab4a9a9b8a6b8
private theorem box12077_10_gram43_checked : box12077_10_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram43_run (by decide +kernel)

def box12077_10_gram41 : Tree 12 := .split 2 0xa6b9a9b8 10 11 (-173455560755301) box12077_10_gram42 box12077_10_gram43
private theorem box12077_10_gram41_checked : box12077_10_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram41_run box12077_10_gram41_left_eq box12077_10_gram41_right_eq box12077_10_gram42_checked box12077_10_gram43_checked

def box12077_10_gram35 : Tree 12 := .split 0 0x0 8 10 (-92325316922573) box12077_10_gram36 box12077_10_gram41
private theorem box12077_10_gram35_checked : box12077_10_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram35_run box12077_10_gram35_left_eq box12077_10_gram35_right_eq box12077_10_gram36_checked box12077_10_gram41_checked

def box12077_10_gram21 : Tree 12 := .split 0 0x0 10 11 (-184920933208459) box12077_10_gram22 box12077_10_gram35
private theorem box12077_10_gram21_checked : box12077_10_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram21_run box12077_10_gram21_left_eq box12077_10_gram21_right_eq box12077_10_gram22_checked box12077_10_gram35_checked

private theorem box12077_10_gram44_run : box12077_10_gram20_right.bind (run row12077Orientation.signs 0 0x0) = box12077_10_gram20_right :=
  run_from_zero row12077Orientation.signs 0 box12077_10_gram20_right

private def box12077_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram20_right 0 0 10 11 (-184920933208459) false).map Grid.toRows)
private def box12077_10_gram44_left : Option (Grid 12) := box12077_10_gram44_leftRows.map Grid.ofRows
private theorem box12077_10_gram44_left_eq : splitChild? row12077Orientation.signs box12077_10_gram20_right 0 0 10 11 (-184920933208459) false = box12077_10_gram44_left := by decide +kernel

private def box12077_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram20_right 0 0 10 11 (-184920933208459) true).map Grid.toRows)
private def box12077_10_gram44_right : Option (Grid 12) := box12077_10_gram44_rightRows.map Grid.ofRows
private theorem box12077_10_gram44_right_eq : splitChild? row12077Orientation.signs box12077_10_gram20_right 0 0 10 11 (-184920933208459) true = box12077_10_gram44_right := by decide +kernel

private theorem box12077_10_gram45_run : box12077_10_gram44_left.bind (run row12077Orientation.signs 0 0x0) = box12077_10_gram44_left :=
  run_from_zero row12077Orientation.signs 0 box12077_10_gram44_left

private def box12077_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram44_left 0 0 8 10 (-47045584883691) false).map Grid.toRows)
private def box12077_10_gram45_left : Option (Grid 12) := box12077_10_gram45_leftRows.map Grid.ofRows
private theorem box12077_10_gram45_left_eq : splitChild? row12077Orientation.signs box12077_10_gram44_left 0 0 8 10 (-47045584883691) false = box12077_10_gram45_left := by decide +kernel

private def box12077_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram44_left 0 0 8 10 (-47045584883691) true).map Grid.toRows)
private def box12077_10_gram45_right : Option (Grid 12) := box12077_10_gram45_rightRows.map Grid.ofRows
private theorem box12077_10_gram45_right_eq : splitChild? row12077Orientation.signs box12077_10_gram44_left 0 0 8 10 (-47045584883691) true = box12077_10_gram45_right := by decide +kernel

private def box12077_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram45_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_10_gram46_run0 : Option (Grid 12) := box12077_10_gram46_run0Rows.map Grid.ofRows
private theorem box12077_10_gram46_run0_eq : (box12077_10_gram45_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_10_gram46_run0 := by decide +kernel

private theorem box12077_10_gram46_run : box12077_10_gram45_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_10_gram46_run0 :=
  box12077_10_gram46_run0_eq

private def box12077_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram46_run0 0 0 10 11 (-196386305661617) false).map Grid.toRows)
private def box12077_10_gram46_left : Option (Grid 12) := box12077_10_gram46_leftRows.map Grid.ofRows
private theorem box12077_10_gram46_left_eq : splitChild? row12077Orientation.signs box12077_10_gram46_run0 0 0 10 11 (-196386305661617) false = box12077_10_gram46_left := by decide +kernel

private def box12077_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram46_run0 0 0 10 11 (-196386305661617) true).map Grid.toRows)
private def box12077_10_gram46_right : Option (Grid 12) := box12077_10_gram46_rightRows.map Grid.ofRows
private theorem box12077_10_gram46_right_eq : splitChild? row12077Orientation.signs box12077_10_gram46_run0 0 0 10 11 (-196386305661617) true = box12077_10_gram46_right := by decide +kernel

private def box12077_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram46_left.bind (run row12077Orientation.signs 12 0x312021977295917475a891a497ba87ba74bab4a9a9b8a9b7))).map Grid.toRows)
private def box12077_10_gram47_run0 : Option (Grid 12) := box12077_10_gram47_run0Rows.map Grid.ofRows
private theorem box12077_10_gram47_run0_eq : (box12077_10_gram46_left.bind (run row12077Orientation.signs 12 0x312021977295917475a891a497ba87ba74bab4a9a9b8a9b7)) = box12077_10_gram47_run0 := by decide +kernel

private theorem box12077_10_gram47_run : box12077_10_gram46_left.bind (run row12077Orientation.signs 12 0x312021977295917475a891a497ba87ba74bab4a9a9b8a9b7) = box12077_10_gram47_run0 :=
  box12077_10_gram47_run0_eq

def box12077_10_gram47 : Tree 12 := .close 12 0x312021977295917475a891a497ba87ba74bab4a9a9b8a9b7
private theorem box12077_10_gram47_checked : box12077_10_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram47_run (by decide +kernel)

private def box12077_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram46_right.bind (run row12077Orientation.signs 10 0x312021977295917475a891a497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_10_gram48_run0 : Option (Grid 12) := box12077_10_gram48_run0Rows.map Grid.ofRows
private theorem box12077_10_gram48_run0_eq : (box12077_10_gram46_right.bind (run row12077Orientation.signs 10 0x312021977295917475a891a497ba74bab4a9a9b8)) = box12077_10_gram48_run0 := by decide +kernel

private theorem box12077_10_gram48_run : box12077_10_gram46_right.bind (run row12077Orientation.signs 10 0x312021977295917475a891a497ba74bab4a9a9b8) = box12077_10_gram48_run0 :=
  box12077_10_gram48_run0_eq

def box12077_10_gram48 : Tree 12 := .close 10 0x312021977295917475a891a497ba74bab4a9a9b8
private theorem box12077_10_gram48_checked : box12077_10_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram48_run (by decide +kernel)

def box12077_10_gram46 : Tree 12 := .split 3 0xa9b797b887ba 10 11 (-196386305661617) box12077_10_gram47 box12077_10_gram48
private theorem box12077_10_gram46_checked : box12077_10_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram46_run box12077_10_gram46_left_eq box12077_10_gram46_right_eq box12077_10_gram47_checked box12077_10_gram48_checked

private def box12077_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram45_right.bind (run row12077Orientation.signs 4 0x97b8a96487baa6b8))).map Grid.toRows)
private def box12077_10_gram49_run0 : Option (Grid 12) := box12077_10_gram49_run0Rows.map Grid.ofRows
private theorem box12077_10_gram49_run0_eq : (box12077_10_gram45_right.bind (run row12077Orientation.signs 4 0x97b8a96487baa6b8)) = box12077_10_gram49_run0 := by decide +kernel

private theorem box12077_10_gram49_run : box12077_10_gram45_right.bind (run row12077Orientation.signs 4 0x97b8a96487baa6b8) = box12077_10_gram49_run0 :=
  box12077_10_gram49_run0_eq

private def box12077_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram49_run0 0 0 10 11 (-196386305661617) false).map Grid.toRows)
private def box12077_10_gram49_left : Option (Grid 12) := box12077_10_gram49_leftRows.map Grid.ofRows
private theorem box12077_10_gram49_left_eq : splitChild? row12077Orientation.signs box12077_10_gram49_run0 0 0 10 11 (-196386305661617) false = box12077_10_gram49_left := by decide +kernel

private def box12077_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram49_run0 0 0 10 11 (-196386305661617) true).map Grid.toRows)
private def box12077_10_gram49_right : Option (Grid 12) := box12077_10_gram49_rightRows.map Grid.ofRows
private theorem box12077_10_gram49_right_eq : splitChild? row12077Orientation.signs box12077_10_gram49_run0 0 0 10 11 (-196386305661617) true = box12077_10_gram49_right := by decide +kernel

private def box12077_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram49_left.bind (run row12077Orientation.signs 22 0x61a9619891b781b7b1a761a7b1a4a194917297bab4a9a9b876a8a986729597b8a6b875a887baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_10_gram50_run0 : Option (Grid 12) := box12077_10_gram50_run0Rows.map Grid.ofRows
private theorem box12077_10_gram50_run0_eq : (box12077_10_gram49_left.bind (run row12077Orientation.signs 22 0x61a9619891b781b7b1a761a7b1a4a194917297bab4a9a9b876a8a986729597b8a6b875a887baa6b9a9b8a9b7)) = box12077_10_gram50_run0 := by decide +kernel

private theorem box12077_10_gram50_run : box12077_10_gram49_left.bind (run row12077Orientation.signs 22 0x61a9619891b781b7b1a761a7b1a4a194917297bab4a9a9b876a8a986729597b8a6b875a887baa6b9a9b8a9b7) = box12077_10_gram50_run0 :=
  box12077_10_gram50_run0_eq

def box12077_10_gram50 : Tree 12 := .close 22 0x61a9619891b781b7b1a761a7b1a4a194917297bab4a9a9b876a8a986729597b8a6b875a887baa6b9a9b8a9b7
private theorem box12077_10_gram50_checked : box12077_10_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram50_run (by decide +kernel)

private def box12077_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram49_right.bind (run row12077Orientation.signs 24 0xb1a7b1a6b1a4a19461749172613097ba74bab4a9a9b876a863a8a3b7b4a6a9867295a6b875a8b3a8a38787baa6b9a9b8))).map Grid.toRows)
private def box12077_10_gram51_run0 : Option (Grid 12) := box12077_10_gram51_run0Rows.map Grid.ofRows
private theorem box12077_10_gram51_run0_eq : (box12077_10_gram49_right.bind (run row12077Orientation.signs 24 0xb1a7b1a6b1a4a19461749172613097ba74bab4a9a9b876a863a8a3b7b4a6a9867295a6b875a8b3a8a38787baa6b9a9b8)) = box12077_10_gram51_run0 := by decide +kernel

private theorem box12077_10_gram51_run : box12077_10_gram49_right.bind (run row12077Orientation.signs 24 0xb1a7b1a6b1a4a19461749172613097ba74bab4a9a9b876a863a8a3b7b4a6a9867295a6b875a8b3a8a38787baa6b9a9b8) = box12077_10_gram51_run0 :=
  box12077_10_gram51_run0_eq

def box12077_10_gram51 : Tree 12 := .close 24 0xb1a7b1a6b1a4a19461749172613097ba74bab4a9a9b876a863a8a3b7b4a6a9867295a6b875a8b3a8a38787baa6b9a9b8
private theorem box12077_10_gram51_checked : box12077_10_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram51_run (by decide +kernel)

def box12077_10_gram49 : Tree 12 := .split 4 0x97b8a96487baa6b8 10 11 (-196386305661617) box12077_10_gram50 box12077_10_gram51
private theorem box12077_10_gram49_checked : box12077_10_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram49_run box12077_10_gram49_left_eq box12077_10_gram49_right_eq box12077_10_gram50_checked box12077_10_gram51_checked

def box12077_10_gram45 : Tree 12 := .split 0 0x0 8 10 (-47045584883691) box12077_10_gram46 box12077_10_gram49
private theorem box12077_10_gram45_checked : box12077_10_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram45_run box12077_10_gram45_left_eq box12077_10_gram45_right_eq box12077_10_gram46_checked box12077_10_gram49_checked

private def box12077_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram44_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_10_gram52_run0 : Option (Grid 12) := box12077_10_gram52_run0Rows.map Grid.ofRows
private theorem box12077_10_gram52_run0_eq : (box12077_10_gram44_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_10_gram52_run0 := by decide +kernel

private theorem box12077_10_gram52_run : box12077_10_gram44_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_10_gram52_run0 :=
  box12077_10_gram52_run0_eq

private def box12077_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram52_run0 0 0 8 10 (-47045584883691) false).map Grid.toRows)
private def box12077_10_gram52_left : Option (Grid 12) := box12077_10_gram52_leftRows.map Grid.ofRows
private theorem box12077_10_gram52_left_eq : splitChild? row12077Orientation.signs box12077_10_gram52_run0 0 0 8 10 (-47045584883691) false = box12077_10_gram52_left := by decide +kernel

private def box12077_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram52_run0 0 0 8 10 (-47045584883691) true).map Grid.toRows)
private def box12077_10_gram52_right : Option (Grid 12) := box12077_10_gram52_rightRows.map Grid.ofRows
private theorem box12077_10_gram52_right_eq : splitChild? row12077Orientation.signs box12077_10_gram52_run0 0 0 8 10 (-47045584883691) true = box12077_10_gram52_right := by decide +kernel

private def box12077_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram52_left.bind (run row12077Orientation.signs 6 0xa6b875a891a487baa6b9a9b8))).map Grid.toRows)
private def box12077_10_gram53_run0 : Option (Grid 12) := box12077_10_gram53_run0Rows.map Grid.ofRows
private theorem box12077_10_gram53_run0_eq : (box12077_10_gram52_left.bind (run row12077Orientation.signs 6 0xa6b875a891a487baa6b9a9b8)) = box12077_10_gram53_run0 := by decide +kernel

private theorem box12077_10_gram53_run : box12077_10_gram52_left.bind (run row12077Orientation.signs 6 0xa6b875a891a487baa6b9a9b8) = box12077_10_gram53_run0 :=
  box12077_10_gram53_run0_eq

private def box12077_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram53_run0 0 0 10 11 (-173455560755301) false).map Grid.toRows)
private def box12077_10_gram53_left : Option (Grid 12) := box12077_10_gram53_leftRows.map Grid.ofRows
private theorem box12077_10_gram53_left_eq : splitChild? row12077Orientation.signs box12077_10_gram53_run0 0 0 10 11 (-173455560755301) false = box12077_10_gram53_left := by decide +kernel

private def box12077_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram53_run0 0 0 10 11 (-173455560755301) true).map Grid.toRows)
private def box12077_10_gram53_right : Option (Grid 12) := box12077_10_gram53_rightRows.map Grid.ofRows
private theorem box12077_10_gram53_right_eq : splitChild? row12077Orientation.signs box12077_10_gram53_run0 0 0 10 11 (-173455560755301) true = box12077_10_gram53_right := by decide +kernel

private def box12077_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram53_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b8b4a6))).map Grid.toRows)
private def box12077_10_gram54_run0 : Option (Grid 12) := box12077_10_gram54_run0Rows.map Grid.ofRows
private theorem box12077_10_gram54_run0_eq : (box12077_10_gram53_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b8b4a6)) = box12077_10_gram54_run0 := by decide +kernel

private theorem box12077_10_gram54_run : box12077_10_gram53_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b8b4a6) = box12077_10_gram54_run0 :=
  box12077_10_gram54_run0_eq

def box12077_10_gram54 : Tree 12 := .close 9 0x312021977295917497ba74bab4a9a9b8b4a6
private theorem box12077_10_gram54_checked : box12077_10_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram54_run (by decide +kernel)

private def box12077_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram53_right.bind (run row12077Orientation.signs 14 0x619491746174613074ba76a863a8a387b4a697ba87bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_10_gram55_run0 : Option (Grid 12) := box12077_10_gram55_run0Rows.map Grid.ofRows
private theorem box12077_10_gram55_run0_eq : (box12077_10_gram53_right.bind (run row12077Orientation.signs 14 0x619491746174613074ba76a863a8a387b4a697ba87bab4a9a9b8a6b8)) = box12077_10_gram55_run0 := by decide +kernel

private theorem box12077_10_gram55_run : box12077_10_gram53_right.bind (run row12077Orientation.signs 14 0x619491746174613074ba76a863a8a387b4a697ba87bab4a9a9b8a6b8) = box12077_10_gram55_run0 :=
  box12077_10_gram55_run0_eq

def box12077_10_gram55 : Tree 12 := .close 14 0x619491746174613074ba76a863a8a387b4a697ba87bab4a9a9b8a6b8
private theorem box12077_10_gram55_checked : box12077_10_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram55_run (by decide +kernel)

def box12077_10_gram53 : Tree 12 := .split 6 0xa6b875a891a487baa6b9a9b8 10 11 (-173455560755301) box12077_10_gram54 box12077_10_gram55
private theorem box12077_10_gram53_checked : box12077_10_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram53_run box12077_10_gram53_left_eq box12077_10_gram53_right_eq box12077_10_gram54_checked box12077_10_gram55_checked

private def box12077_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram52_right.bind (run row12077Orientation.signs 29 0xa064a0636032a04140313260431063a8a3b743a6a19491724031b3a863a8a3b7b3a743a6729597baa9b875a8b3a8a38787a6a98687baa6b8a085))).map Grid.toRows)
private def box12077_10_gram56_run0 : Option (Grid 12) := box12077_10_gram56_run0Rows.map Grid.ofRows
private theorem box12077_10_gram56_run0_eq : (box12077_10_gram52_right.bind (run row12077Orientation.signs 29 0xa064a0636032a04140313260431063a8a3b743a6a19491724031b3a863a8a3b7b3a743a6729597baa9b875a8b3a8a38787a6a98687baa6b8a085)) = box12077_10_gram56_run0 := by decide +kernel

private theorem box12077_10_gram56_run : box12077_10_gram52_right.bind (run row12077Orientation.signs 29 0xa064a0636032a04140313260431063a8a3b743a6a19491724031b3a863a8a3b7b3a743a6729597baa9b875a8b3a8a38787a6a98687baa6b8a085) = box12077_10_gram56_run0 :=
  box12077_10_gram56_run0_eq

def box12077_10_gram56 : Tree 12 := .close 29 0xa064a0636032a04140313260431063a8a3b743a6a19491724031b3a863a8a3b7b3a743a6729597baa9b875a8b3a8a38787a6a98687baa6b8a085
private theorem box12077_10_gram56_checked : box12077_10_gram56.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram56_run (by decide +kernel)

def box12077_10_gram52 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-47045584883691) box12077_10_gram53 box12077_10_gram56
private theorem box12077_10_gram52_checked : box12077_10_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram52_run box12077_10_gram52_left_eq box12077_10_gram52_right_eq box12077_10_gram53_checked box12077_10_gram56_checked

def box12077_10_gram44 : Tree 12 := .split 0 0x0 10 11 (-184920933208459) box12077_10_gram45 box12077_10_gram52
private theorem box12077_10_gram44_checked : box12077_10_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram44_run box12077_10_gram44_left_eq box12077_10_gram44_right_eq box12077_10_gram45_checked box12077_10_gram52_checked

def box12077_10_gram20 : Tree 12 := .split 0 0x0 8 10 (-69685450903132) box12077_10_gram21 box12077_10_gram44
theorem box12077_10_gram20_checked : box12077_10_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram20_run box12077_10_gram20_left_eq box12077_10_gram20_right_eq box12077_10_gram21_checked box12077_10_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
