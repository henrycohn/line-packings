module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box09.Bounds

/-! # Gram checks for row 12077 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_9_gram19_run : box12077_9_gram1_right.bind (run row12077Orientation.signs 0 0x0) = box12077_9_gram1_right :=
  run_from_zero row12077Orientation.signs 0 box12077_9_gram1_right

private def box12077_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram1_right 0 0 10 11 (-161441033371360) false).map Grid.toRows)
private def box12077_9_gram19_left : Option (Grid 12) := box12077_9_gram19_leftRows.map Grid.ofRows
private theorem box12077_9_gram19_left_eq : splitChild? row12077Orientation.signs box12077_9_gram1_right 0 0 10 11 (-161441033371360) false = box12077_9_gram19_left := by decide +kernel

private def box12077_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram1_right 0 0 10 11 (-161441033371360) true).map Grid.toRows)
private def box12077_9_gram19_right : Option (Grid 12) := box12077_9_gram19_rightRows.map Grid.ofRows
private theorem box12077_9_gram19_right_eq : splitChild? row12077Orientation.signs box12077_9_gram1_right 0 0 10 11 (-161441033371360) true = box12077_9_gram19_right := by decide +kernel

private theorem box12077_9_gram20_run : box12077_9_gram19_left.bind (run row12077Orientation.signs 0 0x0) = box12077_9_gram19_left :=
  run_from_zero row12077Orientation.signs 0 box12077_9_gram19_left

private def box12077_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram19_left 0 0 8 10 (-69094882116934) false).map Grid.toRows)
private def box12077_9_gram20_left : Option (Grid 12) := box12077_9_gram20_leftRows.map Grid.ofRows
private theorem box12077_9_gram20_left_eq : splitChild? row12077Orientation.signs box12077_9_gram19_left 0 0 8 10 (-69094882116934) false = box12077_9_gram20_left := by decide +kernel

private def box12077_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram19_left 0 0 8 10 (-69094882116934) true).map Grid.toRows)
private def box12077_9_gram20_right : Option (Grid 12) := box12077_9_gram20_rightRows.map Grid.ofRows
private theorem box12077_9_gram20_right_eq : splitChild? row12077Orientation.signs box12077_9_gram19_left 0 0 8 10 (-69094882116934) true = box12077_9_gram20_right := by decide +kernel

private theorem box12077_9_gram21_run : box12077_9_gram20_left.bind (run row12077Orientation.signs 0 0x0) = box12077_9_gram20_left :=
  run_from_zero row12077Orientation.signs 0 box12077_9_gram20_left

private def box12077_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram20_left 0 0 10 11 (-184461637789601) false).map Grid.toRows)
private def box12077_9_gram21_left : Option (Grid 12) := box12077_9_gram21_leftRows.map Grid.ofRows
private theorem box12077_9_gram21_left_eq : splitChild? row12077Orientation.signs box12077_9_gram20_left 0 0 10 11 (-184461637789601) false = box12077_9_gram21_left := by decide +kernel

private def box12077_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram20_left 0 0 10 11 (-184461637789601) true).map Grid.toRows)
private def box12077_9_gram21_right : Option (Grid 12) := box12077_9_gram21_rightRows.map Grid.ofRows
private theorem box12077_9_gram21_right_eq : splitChild? row12077Orientation.signs box12077_9_gram20_left 0 0 10 11 (-184461637789601) true = box12077_9_gram21_right := by decide +kernel

private def box12077_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram21_left.bind (run row12077Orientation.signs 1 0xa6b8))).map Grid.toRows)
private def box12077_9_gram22_run0 : Option (Grid 12) := box12077_9_gram22_run0Rows.map Grid.ofRows
private theorem box12077_9_gram22_run0_eq : (box12077_9_gram21_left.bind (run row12077Orientation.signs 1 0xa6b8)) = box12077_9_gram22_run0 := by decide +kernel

private theorem box12077_9_gram22_run : box12077_9_gram21_left.bind (run row12077Orientation.signs 1 0xa6b8) = box12077_9_gram22_run0 :=
  box12077_9_gram22_run0_eq

private def box12077_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram22_run0 0 0 8 10 (-91983619744444) false).map Grid.toRows)
private def box12077_9_gram22_left : Option (Grid 12) := box12077_9_gram22_leftRows.map Grid.ofRows
private theorem box12077_9_gram22_left_eq : splitChild? row12077Orientation.signs box12077_9_gram22_run0 0 0 8 10 (-91983619744444) false = box12077_9_gram22_left := by decide +kernel

private def box12077_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram22_run0 0 0 8 10 (-91983619744444) true).map Grid.toRows)
private def box12077_9_gram22_right : Option (Grid 12) := box12077_9_gram22_rightRows.map Grid.ofRows
private theorem box12077_9_gram22_right_eq : splitChild? row12077Orientation.signs box12077_9_gram22_run0 0 0 8 10 (-91983619744444) true = box12077_9_gram22_right := by decide +kernel

private def box12077_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram22_left.bind (run row12077Orientation.signs 7 0x97baa9b7a3b7b3a7a9b8a3b884a6))).map Grid.toRows)
private def box12077_9_gram23_run0 : Option (Grid 12) := box12077_9_gram23_run0Rows.map Grid.ofRows
private theorem box12077_9_gram23_run0_eq : (box12077_9_gram22_left.bind (run row12077Orientation.signs 7 0x97baa9b7a3b7b3a7a9b8a3b884a6)) = box12077_9_gram23_run0 := by decide +kernel

private theorem box12077_9_gram23_run : box12077_9_gram22_left.bind (run row12077Orientation.signs 7 0x97baa9b7a3b7b3a7a9b8a3b884a6) = box12077_9_gram23_run0 :=
  box12077_9_gram23_run0_eq

private def box12077_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram23_run0 0 0 10 11 (-195971939998721) false).map Grid.toRows)
private def box12077_9_gram23_left : Option (Grid 12) := box12077_9_gram23_leftRows.map Grid.ofRows
private theorem box12077_9_gram23_left_eq : splitChild? row12077Orientation.signs box12077_9_gram23_run0 0 0 10 11 (-195971939998721) false = box12077_9_gram23_left := by decide +kernel

private def box12077_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram23_run0 0 0 10 11 (-195971939998721) true).map Grid.toRows)
private def box12077_9_gram23_right : Option (Grid 12) := box12077_9_gram23_rightRows.map Grid.ofRows
private theorem box12077_9_gram23_right_eq : splitChild? row12077Orientation.signs box12077_9_gram23_run0 0 0 10 11 (-195971939998721) true = box12077_9_gram23_right := by decide +kernel

private def box12077_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram23_left.bind (run row12077Orientation.signs 26 0xb1a7b194a194719491749183816361746130639893b8b3a793b676b863b8a3b7b3a797ba87ba74baa9b8a3b8b4a8a9b7a3b7b3a7))).map Grid.toRows)
private def box12077_9_gram24_run0 : Option (Grid 12) := box12077_9_gram24_run0Rows.map Grid.ofRows
private theorem box12077_9_gram24_run0_eq : (box12077_9_gram23_left.bind (run row12077Orientation.signs 26 0xb1a7b194a194719491749183816361746130639893b8b3a793b676b863b8a3b7b3a797ba87ba74baa9b8a3b8b4a8a9b7a3b7b3a7)) = box12077_9_gram24_run0 := by decide +kernel

private theorem box12077_9_gram24_run : box12077_9_gram23_left.bind (run row12077Orientation.signs 26 0xb1a7b194a194719491749183816361746130639893b8b3a793b676b863b8a3b7b3a797ba87ba74baa9b8a3b8b4a8a9b7a3b7b3a7) = box12077_9_gram24_run0 :=
  box12077_9_gram24_run0_eq

def box12077_9_gram24 : Tree 12 := .close 26 0xb1a7b194a194719491749183816361746130639893b8b3a793b676b863b8a3b7b3a797ba87ba74baa9b8a3b8b4a8a9b7a3b7b3a7
private theorem box12077_9_gram24_checked : box12077_9_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram24_run (by decide +kernel)

private def box12077_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram23_right.bind (run row12077Orientation.signs 15 0x6032326061306084b1734031b3a743a6a6b897ba87baa6b984b9b4a9a9b8))).map Grid.toRows)
private def box12077_9_gram25_run0 : Option (Grid 12) := box12077_9_gram25_run0Rows.map Grid.ofRows
private theorem box12077_9_gram25_run0_eq : (box12077_9_gram23_right.bind (run row12077Orientation.signs 15 0x6032326061306084b1734031b3a743a6a6b897ba87baa6b984b9b4a9a9b8)) = box12077_9_gram25_run0 := by decide +kernel

private theorem box12077_9_gram25_run : box12077_9_gram23_right.bind (run row12077Orientation.signs 15 0x6032326061306084b1734031b3a743a6a6b897ba87baa6b984b9b4a9a9b8) = box12077_9_gram25_run0 :=
  box12077_9_gram25_run0_eq

private def box12077_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram25_run0 0 0 8 10 (-103427988558199) false).map Grid.toRows)
private def box12077_9_gram25_left : Option (Grid 12) := box12077_9_gram25_leftRows.map Grid.ofRows
private theorem box12077_9_gram25_left_eq : splitChild? row12077Orientation.signs box12077_9_gram25_run0 0 0 8 10 (-103427988558199) false = box12077_9_gram25_left := by decide +kernel

private def box12077_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram25_run0 0 0 8 10 (-103427988558199) true).map Grid.toRows)
private def box12077_9_gram25_right : Option (Grid 12) := box12077_9_gram25_rightRows.map Grid.ofRows
private theorem box12077_9_gram25_right_eq : splitChild? row12077Orientation.signs box12077_9_gram25_run0 0 0 8 10 (-103427988558199) true = box12077_9_gram25_right := by decide +kernel

private def box12077_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram25_left.bind (run row12077Orientation.signs 32 0x619891a781a7a197619791a461a4a194617491a261a261302130321076b863b8b3a7a1972197a387a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b8a3b875a8))).map Grid.toRows)
private def box12077_9_gram26_run0 : Option (Grid 12) := box12077_9_gram26_run0Rows.map Grid.ofRows
private theorem box12077_9_gram26_run0_eq : (box12077_9_gram25_left.bind (run row12077Orientation.signs 32 0x619891a781a7a197619791a461a4a194617491a261a261302130321076b863b8b3a7a1972197a387a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b8a3b875a8)) = box12077_9_gram26_run0 := by decide +kernel

private def box12077_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram26_run0.bind (run row12077Orientation.signs 6 0x619891a781a7a197619791a4))).map Grid.toRows)
private def box12077_9_gram26_run32 : Option (Grid 12) := box12077_9_gram26_run32Rows.map Grid.ofRows
private theorem box12077_9_gram26_run32_eq : (box12077_9_gram26_run0.bind (run row12077Orientation.signs 6 0x619891a781a7a197619791a4)) = box12077_9_gram26_run32 := by decide +kernel

private theorem box12077_9_gram26_run : box12077_9_gram25_left.bind (run row12077Orientation.signs 38 0x619891a781a7a197619791a461a4a194617491a261a261302130321076b863b8b3a7a1972197a387a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b8a3b875a8) = box12077_9_gram26_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0x619891a781a7a197619791a461a4a194617491a261a261302130321076b863b8b3a7a1972197a387a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b8a3b875a8 box12077_9_gram26_run0_eq (box12077_9_gram26_run32_eq)

def box12077_9_gram26 : Tree 12 := .close 38 0x619891a781a7a197619791a461a4a194617491a261a261302130321076b863b8b3a7a1972197a387a2957295a285a19491846084817397ba87ba74ba84b964b975a9b4a9a9b8a6b8a3b875a8
private theorem box12077_9_gram26_checked : box12077_9_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram26_run (by decide +kernel)

private def box12077_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram25_right.bind (run row12077Orientation.signs 21 0xb1a8a19781b691a6b196b18661a4b194a1948194619491849174817397ba74ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_9_gram27_run0 : Option (Grid 12) := box12077_9_gram27_run0Rows.map Grid.ofRows
private theorem box12077_9_gram27_run0_eq : (box12077_9_gram25_right.bind (run row12077Orientation.signs 21 0xb1a8a19781b691a6b196b18661a4b194a1948194619491849174817397ba74ba84b964b9b4a9a9b8a6b8)) = box12077_9_gram27_run0 := by decide +kernel

private theorem box12077_9_gram27_run : box12077_9_gram25_right.bind (run row12077Orientation.signs 21 0xb1a8a19781b691a6b196b18661a4b194a1948194619491849174817397ba74ba84b964b9b4a9a9b8a6b8) = box12077_9_gram27_run0 :=
  box12077_9_gram27_run0_eq

def box12077_9_gram27 : Tree 12 := .close 21 0xb1a8a19781b691a6b196b18661a4b194a1948194619491849174817397ba74ba84b964b9b4a9a9b8a6b8
private theorem box12077_9_gram27_checked : box12077_9_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram27_run (by decide +kernel)

def box12077_9_gram25 : Tree 12 := .split 15 0x6032326061306084b1734031b3a743a6a6b897ba87baa6b984b9b4a9a9b8 8 10 (-103427988558199) box12077_9_gram26 box12077_9_gram27
private theorem box12077_9_gram25_checked : box12077_9_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram25_run box12077_9_gram25_left_eq box12077_9_gram25_right_eq box12077_9_gram26_checked box12077_9_gram27_checked

def box12077_9_gram23 : Tree 12 := .split 7 0x97baa9b7a3b7b3a7a9b8a3b884a6 10 11 (-195971939998721) box12077_9_gram24 box12077_9_gram25
private theorem box12077_9_gram23_checked : box12077_9_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram23_run box12077_9_gram23_left_eq box12077_9_gram23_right_eq box12077_9_gram24_checked box12077_9_gram25_checked

private def box12077_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram22_right.bind (run row12077Orientation.signs 3 0x97b8a9b787ba))).map Grid.toRows)
private def box12077_9_gram28_run0 : Option (Grid 12) := box12077_9_gram28_run0Rows.map Grid.ofRows
private theorem box12077_9_gram28_run0_eq : (box12077_9_gram22_right.bind (run row12077Orientation.signs 3 0x97b8a9b787ba)) = box12077_9_gram28_run0 := by decide +kernel

private theorem box12077_9_gram28_run : box12077_9_gram22_right.bind (run row12077Orientation.signs 3 0x97b8a9b787ba) = box12077_9_gram28_run0 :=
  box12077_9_gram28_run0_eq

private def box12077_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram28_run0 0 0 10 11 (-195971939998721) false).map Grid.toRows)
private def box12077_9_gram28_left : Option (Grid 12) := box12077_9_gram28_leftRows.map Grid.ofRows
private theorem box12077_9_gram28_left_eq : splitChild? row12077Orientation.signs box12077_9_gram28_run0 0 0 10 11 (-195971939998721) false = box12077_9_gram28_left := by decide +kernel

private def box12077_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram28_run0 0 0 10 11 (-195971939998721) true).map Grid.toRows)
private def box12077_9_gram28_right : Option (Grid 12) := box12077_9_gram28_rightRows.map Grid.ofRows
private theorem box12077_9_gram28_right_eq : splitChild? row12077Orientation.signs box12077_9_gram28_run0 0 0 10 11 (-195971939998721) true = box12077_9_gram28_right := by decide +kernel

private def box12077_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram28_left.bind (run row12077Orientation.signs 7 0x729575a897ba87baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_9_gram29_run0 : Option (Grid 12) := box12077_9_gram29_run0Rows.map Grid.ofRows
private theorem box12077_9_gram29_run0_eq : (box12077_9_gram28_left.bind (run row12077Orientation.signs 7 0x729575a897ba87baa6b9a9b8a9b7)) = box12077_9_gram29_run0 := by decide +kernel

private theorem box12077_9_gram29_run : box12077_9_gram28_left.bind (run row12077Orientation.signs 7 0x729575a897ba87baa6b9a9b8a9b7) = box12077_9_gram29_run0 :=
  box12077_9_gram29_run0_eq

private def box12077_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram29_run0 0 0 8 10 (-80539250930689) false).map Grid.toRows)
private def box12077_9_gram29_left : Option (Grid 12) := box12077_9_gram29_leftRows.map Grid.ofRows
private theorem box12077_9_gram29_left_eq : splitChild? row12077Orientation.signs box12077_9_gram29_run0 0 0 8 10 (-80539250930689) false = box12077_9_gram29_left := by decide +kernel

private def box12077_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram29_run0 0 0 8 10 (-80539250930689) true).map Grid.toRows)
private def box12077_9_gram29_right : Option (Grid 12) := box12077_9_gram29_rightRows.map Grid.ofRows
private theorem box12077_9_gram29_right_eq : splitChild? row12077Orientation.signs box12077_9_gram29_run0 0 0 8 10 (-80539250930689) true = box12077_9_gram29_right := by decide +kernel

private def box12077_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram29_left.bind (run row12077Orientation.signs 15 0x41a6a19661a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b8a285))).map Grid.toRows)
private def box12077_9_gram30_run0 : Option (Grid 12) := box12077_9_gram30_run0Rows.map Grid.ofRows
private theorem box12077_9_gram30_run0_eq : (box12077_9_gram29_left.bind (run row12077Orientation.signs 15 0x41a6a19661a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b8a285)) = box12077_9_gram30_run0 := by decide +kernel

private theorem box12077_9_gram30_run : box12077_9_gram29_left.bind (run row12077Orientation.signs 15 0x41a6a19661a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b8a285) = box12077_9_gram30_run0 :=
  box12077_9_gram30_run0_eq

def box12077_9_gram30 : Tree 12 := .close 15 0x41a6a19661a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b8a285
private theorem box12077_9_gram30_checked : box12077_9_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram30_run (by decide +kernel)

private def box12077_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram29_right.bind (run row12077Orientation.signs 20 0x61b991b8b1a8a197b196819661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_9_gram31_run0 : Option (Grid 12) := box12077_9_gram31_run0Rows.map Grid.ofRows
private theorem box12077_9_gram31_run0_eq : (box12077_9_gram29_right.bind (run row12077Orientation.signs 20 0x61b991b8b1a8a197b196819661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8)) = box12077_9_gram31_run0 := by decide +kernel

private theorem box12077_9_gram31_run : box12077_9_gram29_right.bind (run row12077Orientation.signs 20 0x61b991b8b1a8a197b196819661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8) = box12077_9_gram31_run0 :=
  box12077_9_gram31_run0_eq

def box12077_9_gram31 : Tree 12 := .close 20 0x61b991b8b1a8a197b196819661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8
private theorem box12077_9_gram31_checked : box12077_9_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram31_run (by decide +kernel)

def box12077_9_gram29 : Tree 12 := .split 7 0x729575a897ba87baa6b9a9b8a9b7 8 10 (-80539250930689) box12077_9_gram30 box12077_9_gram31
private theorem box12077_9_gram29_checked : box12077_9_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram29_run box12077_9_gram29_left_eq box12077_9_gram29_right_eq box12077_9_gram30_checked box12077_9_gram31_checked

private def box12077_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram28_right.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8))).map Grid.toRows)
private def box12077_9_gram32_run0 : Option (Grid 12) := box12077_9_gram32_run0Rows.map Grid.ofRows
private theorem box12077_9_gram32_run0_eq : (box12077_9_gram28_right.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8)) = box12077_9_gram32_run0 := by decide +kernel

private theorem box12077_9_gram32_run : box12077_9_gram28_right.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8) = box12077_9_gram32_run0 :=
  box12077_9_gram32_run0_eq

private def box12077_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram32_run0 0 0 8 10 (-80539250930689) false).map Grid.toRows)
private def box12077_9_gram32_left : Option (Grid 12) := box12077_9_gram32_leftRows.map Grid.ofRows
private theorem box12077_9_gram32_left_eq : splitChild? row12077Orientation.signs box12077_9_gram32_run0 0 0 8 10 (-80539250930689) false = box12077_9_gram32_left := by decide +kernel

private def box12077_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram32_run0 0 0 8 10 (-80539250930689) true).map Grid.toRows)
private def box12077_9_gram32_right : Option (Grid 12) := box12077_9_gram32_rightRows.map Grid.ofRows
private theorem box12077_9_gram32_right_eq : splitChild? row12077Orientation.signs box12077_9_gram32_run0 0 0 8 10 (-80539250930689) true = box12077_9_gram32_right := by decide +kernel

private def box12077_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram32_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8))).map Grid.toRows)
private def box12077_9_gram33_run0 : Option (Grid 12) := box12077_9_gram33_run0Rows.map Grid.ofRows
private theorem box12077_9_gram33_run0_eq : (box12077_9_gram32_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8)) = box12077_9_gram33_run0 := by decide +kernel

private theorem box12077_9_gram33_run : box12077_9_gram32_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8) = box12077_9_gram33_run0 :=
  box12077_9_gram33_run0_eq

def box12077_9_gram33 : Tree 12 := .close 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8
private theorem box12077_9_gram33_checked : box12077_9_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram33_run (by decide +kernel)

private def box12077_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram32_right.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8))).map Grid.toRows)
private def box12077_9_gram34_run0 : Option (Grid 12) := box12077_9_gram34_run0Rows.map Grid.ofRows
private theorem box12077_9_gram34_run0_eq : (box12077_9_gram32_right.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8)) = box12077_9_gram34_run0 := by decide +kernel

private theorem box12077_9_gram34_run : box12077_9_gram32_right.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8) = box12077_9_gram34_run0 :=
  box12077_9_gram34_run0_eq

def box12077_9_gram34 : Tree 12 := .close 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8
private theorem box12077_9_gram34_checked : box12077_9_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram34_run (by decide +kernel)

def box12077_9_gram32 : Tree 12 := .split 4 0x76b887baa6b9a9b8 8 10 (-80539250930689) box12077_9_gram33 box12077_9_gram34
private theorem box12077_9_gram32_checked : box12077_9_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram32_run box12077_9_gram32_left_eq box12077_9_gram32_right_eq box12077_9_gram33_checked box12077_9_gram34_checked

def box12077_9_gram28 : Tree 12 := .split 3 0x97b8a9b787ba 10 11 (-195971939998721) box12077_9_gram29 box12077_9_gram32
private theorem box12077_9_gram28_checked : box12077_9_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram28_run box12077_9_gram28_left_eq box12077_9_gram28_right_eq box12077_9_gram29_checked box12077_9_gram32_checked

def box12077_9_gram22 : Tree 12 := .split 1 0xa6b8 8 10 (-91983619744444) box12077_9_gram23 box12077_9_gram28
private theorem box12077_9_gram22_checked : box12077_9_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram22_run box12077_9_gram22_left_eq box12077_9_gram22_right_eq box12077_9_gram23_checked box12077_9_gram28_checked

private theorem box12077_9_gram35_run : box12077_9_gram21_right.bind (run row12077Orientation.signs 0 0x0) = box12077_9_gram21_right :=
  run_from_zero row12077Orientation.signs 0 box12077_9_gram21_right

private def box12077_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram21_right 0 0 8 10 (-91983619744444) false).map Grid.toRows)
private def box12077_9_gram35_left : Option (Grid 12) := box12077_9_gram35_leftRows.map Grid.ofRows
private theorem box12077_9_gram35_left_eq : splitChild? row12077Orientation.signs box12077_9_gram21_right 0 0 8 10 (-91983619744444) false = box12077_9_gram35_left := by decide +kernel

private def box12077_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram21_right 0 0 8 10 (-91983619744444) true).map Grid.toRows)
private def box12077_9_gram35_right : Option (Grid 12) := box12077_9_gram35_rightRows.map Grid.ofRows
private theorem box12077_9_gram35_right_eq : splitChild? row12077Orientation.signs box12077_9_gram21_right 0 0 8 10 (-91983619744444) true = box12077_9_gram35_right := by decide +kernel

private def box12077_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram35_left.bind (run row12077Orientation.signs 4 0x97baa6b9a9b8a285))).map Grid.toRows)
private def box12077_9_gram36_run0 : Option (Grid 12) := box12077_9_gram36_run0Rows.map Grid.ofRows
private theorem box12077_9_gram36_run0_eq : (box12077_9_gram35_left.bind (run row12077Orientation.signs 4 0x97baa6b9a9b8a285)) = box12077_9_gram36_run0 := by decide +kernel

private theorem box12077_9_gram36_run : box12077_9_gram35_left.bind (run row12077Orientation.signs 4 0x97baa6b9a9b8a285) = box12077_9_gram36_run0 :=
  box12077_9_gram36_run0_eq

private def box12077_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram36_run0 0 0 10 11 (-172951335580481) false).map Grid.toRows)
private def box12077_9_gram36_left : Option (Grid 12) := box12077_9_gram36_leftRows.map Grid.ofRows
private theorem box12077_9_gram36_left_eq : splitChild? row12077Orientation.signs box12077_9_gram36_run0 0 0 10 11 (-172951335580481) false = box12077_9_gram36_left := by decide +kernel

private def box12077_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram36_run0 0 0 10 11 (-172951335580481) true).map Grid.toRows)
private def box12077_9_gram36_right : Option (Grid 12) := box12077_9_gram36_rightRows.map Grid.ofRows
private theorem box12077_9_gram36_right_eq : splitChild? row12077Orientation.signs box12077_9_gram36_run0 0 0 10 11 (-172951335580481) true = box12077_9_gram36_right := by decide +kernel

private def box12077_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram36_left.bind (run row12077Orientation.signs 3 0x82a687baa6b8))).map Grid.toRows)
private def box12077_9_gram37_run0 : Option (Grid 12) := box12077_9_gram37_run0Rows.map Grid.ofRows
private theorem box12077_9_gram37_run0_eq : (box12077_9_gram36_left.bind (run row12077Orientation.signs 3 0x82a687baa6b8)) = box12077_9_gram37_run0 := by decide +kernel

private theorem box12077_9_gram37_run : box12077_9_gram36_left.bind (run row12077Orientation.signs 3 0x82a687baa6b8) = box12077_9_gram37_run0 :=
  box12077_9_gram37_run0_eq

private def box12077_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram37_run0 0 0 8 10 (-103427988558199) false).map Grid.toRows)
private def box12077_9_gram37_left : Option (Grid 12) := box12077_9_gram37_leftRows.map Grid.ofRows
private theorem box12077_9_gram37_left_eq : splitChild? row12077Orientation.signs box12077_9_gram37_run0 0 0 8 10 (-103427988558199) false = box12077_9_gram37_left := by decide +kernel

private def box12077_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram37_run0 0 0 8 10 (-103427988558199) true).map Grid.toRows)
private def box12077_9_gram37_right : Option (Grid 12) := box12077_9_gram37_rightRows.map Grid.ofRows
private theorem box12077_9_gram37_right_eq : splitChild? row12077Orientation.signs box12077_9_gram37_run0 0 0 8 10 (-103427988558199) true = box12077_9_gram37_right := by decide +kernel

private def box12077_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram37_left.bind (run row12077Orientation.signs 32 0x618481746174816461838173816361a27192729192712130321076b832a82197a38782a6a2957295a1949184817397ba87ba74ba84b975a9b4a9a9b8a6b8a3b875a8))).map Grid.toRows)
private def box12077_9_gram38_run0 : Option (Grid 12) := box12077_9_gram38_run0Rows.map Grid.ofRows
private theorem box12077_9_gram38_run0_eq : (box12077_9_gram37_left.bind (run row12077Orientation.signs 32 0x618481746174816461838173816361a27192729192712130321076b832a82197a38782a6a2957295a1949184817397ba87ba74ba84b975a9b4a9a9b8a6b8a3b875a8)) = box12077_9_gram38_run0 := by decide +kernel

private def box12077_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram38_run0.bind (run row12077Orientation.signs 1 0x6184))).map Grid.toRows)
private def box12077_9_gram38_run32 : Option (Grid 12) := box12077_9_gram38_run32Rows.map Grid.ofRows
private theorem box12077_9_gram38_run32_eq : (box12077_9_gram38_run0.bind (run row12077Orientation.signs 1 0x6184)) = box12077_9_gram38_run32 := by decide +kernel

private theorem box12077_9_gram38_run : box12077_9_gram37_left.bind (run row12077Orientation.signs 33 0x618481746174816461838173816361a27192729192712130321076b832a82197a38782a6a2957295a1949184817397ba87ba74ba84b975a9b4a9a9b8a6b8a3b875a8) = box12077_9_gram38_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0x618481746174816461838173816361a27192729192712130321076b832a82197a38782a6a2957295a1949184817397ba87ba74ba84b975a9b4a9a9b8a6b8a3b875a8 box12077_9_gram38_run0_eq (box12077_9_gram38_run32_eq)

def box12077_9_gram38 : Tree 12 := .close 33 0x618481746174816461838173816361a27192729192712130321076b832a82197a38782a6a2957295a1949184817397ba87ba74ba84b975a9b4a9a9b8a6b8a3b875a8
private theorem box12077_9_gram38_checked : box12077_9_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram38_run (by decide +kernel)

private def box12077_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram37_right.bind (run row12077Orientation.signs 18 0x21a6a196a28561a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b872a882a6a285))).map Grid.toRows)
private def box12077_9_gram39_run0 : Option (Grid 12) := box12077_9_gram39_run0Rows.map Grid.ofRows
private theorem box12077_9_gram39_run0_eq : (box12077_9_gram37_right.bind (run row12077Orientation.signs 18 0x21a6a196a28561a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b872a882a6a285)) = box12077_9_gram39_run0 := by decide +kernel

private theorem box12077_9_gram39_run : box12077_9_gram37_right.bind (run row12077Orientation.signs 18 0x21a6a196a28561a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b872a882a6a285) = box12077_9_gram39_run0 :=
  box12077_9_gram39_run0_eq

def box12077_9_gram39 : Tree 12 := .close 18 0x21a6a196a28561a4a19461949174917297ba74ba64b9b4a972a9a9b8a6b872a882a6a285
private theorem box12077_9_gram39_checked : box12077_9_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram39_run (by decide +kernel)

def box12077_9_gram37 : Tree 12 := .split 3 0x82a687baa6b8 8 10 (-103427988558199) box12077_9_gram38 box12077_9_gram39
private theorem box12077_9_gram37_checked : box12077_9_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram37_run box12077_9_gram37_left_eq box12077_9_gram37_right_eq box12077_9_gram38_checked box12077_9_gram39_checked

private def box12077_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram36_right.bind (run row12077Orientation.signs 32 0x31a7a197a38787a5a385a194719491747583875353929382913221303210219792b682b6b286b29582957295938591722130321075a995b8b5a8b5a7219792b6b286729575a853a8a38782a697ba87ba74bab4a972a9a9b8a6b8))).map Grid.toRows)
private def box12077_9_gram40_run0 : Option (Grid 12) := box12077_9_gram40_run0Rows.map Grid.ofRows
private theorem box12077_9_gram40_run0_eq : (box12077_9_gram36_right.bind (run row12077Orientation.signs 32 0x31a7a197a38787a5a385a194719491747583875353929382913221303210219792b682b6b286b29582957295938591722130321075a995b8b5a8b5a7219792b6b286729575a853a8a38782a697ba87ba74bab4a972a9a9b8a6b8)) = box12077_9_gram40_run0 := by decide +kernel

private def box12077_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram40_run0.bind (run row12077Orientation.signs 13 0x31a7a197a38787a5a385a1947194917475838753539293829132))).map Grid.toRows)
private def box12077_9_gram40_run32 : Option (Grid 12) := box12077_9_gram40_run32Rows.map Grid.ofRows
private theorem box12077_9_gram40_run32_eq : (box12077_9_gram40_run0.bind (run row12077Orientation.signs 13 0x31a7a197a38787a5a385a1947194917475838753539293829132)) = box12077_9_gram40_run32 := by decide +kernel

private theorem box12077_9_gram40_run : box12077_9_gram36_right.bind (run row12077Orientation.signs 45 0x31a7a197a38787a5a385a194719491747583875353929382913221303210219792b682b6b286b29582957295938591722130321075a995b8b5a8b5a7219792b6b286729575a853a8a38782a697ba87ba74bab4a972a9a9b8a6b8) = box12077_9_gram40_run32 :=
  run_from_eq row12077Orientation.signs 32 13 0x31a7a197a38787a5a385a194719491747583875353929382913221303210219792b682b6b286b29582957295938591722130321075a995b8b5a8b5a7219792b6b286729575a853a8a38782a697ba87ba74bab4a972a9a9b8a6b8 box12077_9_gram40_run0_eq (box12077_9_gram40_run32_eq)

def box12077_9_gram40 : Tree 12 := .close 45 0x31a7a197a38787a5a385a194719491747583875353929382913221303210219792b682b6b286b29582957295938591722130321075a995b8b5a8b5a7219792b6b286729575a853a8a38782a697ba87ba74bab4a972a9a9b8a6b8
private theorem box12077_9_gram40_checked : box12077_9_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram40_run (by decide +kernel)

def box12077_9_gram36 : Tree 12 := .split 4 0x97baa6b9a9b8a285 10 11 (-172951335580481) box12077_9_gram37 box12077_9_gram40
private theorem box12077_9_gram36_checked : box12077_9_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram36_run box12077_9_gram36_left_eq box12077_9_gram36_right_eq box12077_9_gram37_checked box12077_9_gram40_checked

private def box12077_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram35_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_9_gram41_run0 : Option (Grid 12) := box12077_9_gram41_run0Rows.map Grid.ofRows
private theorem box12077_9_gram41_run0_eq : (box12077_9_gram35_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_9_gram41_run0 := by decide +kernel

private theorem box12077_9_gram41_run : box12077_9_gram35_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_9_gram41_run0 :=
  box12077_9_gram41_run0_eq

private def box12077_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram41_run0 0 0 10 11 (-172951335580481) false).map Grid.toRows)
private def box12077_9_gram41_left : Option (Grid 12) := box12077_9_gram41_leftRows.map Grid.ofRows
private theorem box12077_9_gram41_left_eq : splitChild? row12077Orientation.signs box12077_9_gram41_run0 0 0 10 11 (-172951335580481) false = box12077_9_gram41_left := by decide +kernel

private def box12077_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram41_run0 0 0 10 11 (-172951335580481) true).map Grid.toRows)
private def box12077_9_gram41_right : Option (Grid 12) := box12077_9_gram41_rightRows.map Grid.ofRows
private theorem box12077_9_gram41_right_eq : splitChild? row12077Orientation.signs box12077_9_gram41_run0 0 0 10 11 (-172951335580481) true = box12077_9_gram41_right := by decide +kernel

private def box12077_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram41_left.bind (run row12077Orientation.signs 28 0x974191a7a19471949172723092b6b286b2958295729582657064403165b995b8b5a8b5a743a676a875a8a38797ba87ba74bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_9_gram42_run0 : Option (Grid 12) := box12077_9_gram42_run0Rows.map Grid.ofRows
private theorem box12077_9_gram42_run0_eq : (box12077_9_gram41_left.bind (run row12077Orientation.signs 28 0x974191a7a19471949172723092b6b286b2958295729582657064403165b995b8b5a8b5a743a676a875a8a38797ba87ba74bab4a9a9b8a6b8)) = box12077_9_gram42_run0 := by decide +kernel

private theorem box12077_9_gram42_run : box12077_9_gram41_left.bind (run row12077Orientation.signs 28 0x974191a7a19471949172723092b6b286b2958295729582657064403165b995b8b5a8b5a743a676a875a8a38797ba87ba74bab4a9a9b8a6b8) = box12077_9_gram42_run0 :=
  box12077_9_gram42_run0_eq

def box12077_9_gram42 : Tree 12 := .close 28 0x974191a7a19471949172723092b6b286b2958295729582657064403165b995b8b5a8b5a743a676a875a8a38797ba87ba74bab4a9a9b8a6b8
private theorem box12077_9_gram42_checked : box12077_9_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram42_run (by decide +kernel)

private def box12077_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram41_right.bind (run row12077Orientation.signs 32 0x9174748391727230213043203210219792b642b6b286b2958295729582657064403195b865b8b5a8b5a743a6a37665a376a875a863a853a8a38797ba87ba74ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_9_gram43_run0 : Option (Grid 12) := box12077_9_gram43_run0Rows.map Grid.ofRows
private theorem box12077_9_gram43_run0_eq : (box12077_9_gram41_right.bind (run row12077Orientation.signs 32 0x9174748391727230213043203210219792b642b6b286b2958295729582657064403195b865b8b5a8b5a743a6a37665a376a875a863a853a8a38797ba87ba74ba84b964b9b4a9a9b8a6b8)) = box12077_9_gram43_run0 := by decide +kernel

private def box12077_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram43_run0.bind (run row12077Orientation.signs 5 0x91747483917272302130))).map Grid.toRows)
private def box12077_9_gram43_run32 : Option (Grid 12) := box12077_9_gram43_run32Rows.map Grid.ofRows
private theorem box12077_9_gram43_run32_eq : (box12077_9_gram43_run0.bind (run row12077Orientation.signs 5 0x91747483917272302130)) = box12077_9_gram43_run32 := by decide +kernel

private theorem box12077_9_gram43_run : box12077_9_gram41_right.bind (run row12077Orientation.signs 37 0x9174748391727230213043203210219792b642b6b286b2958295729582657064403195b865b8b5a8b5a743a6a37665a376a875a863a853a8a38797ba87ba74ba84b964b9b4a9a9b8a6b8) = box12077_9_gram43_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0x9174748391727230213043203210219792b642b6b286b2958295729582657064403195b865b8b5a8b5a743a6a37665a376a875a863a853a8a38797ba87ba74ba84b964b9b4a9a9b8a6b8 box12077_9_gram43_run0_eq (box12077_9_gram43_run32_eq)

def box12077_9_gram43 : Tree 12 := .close 37 0x9174748391727230213043203210219792b642b6b286b2958295729582657064403195b865b8b5a8b5a743a6a37665a376a875a863a853a8a38797ba87ba74ba84b964b9b4a9a9b8a6b8
private theorem box12077_9_gram43_checked : box12077_9_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram43_run (by decide +kernel)

def box12077_9_gram41 : Tree 12 := .split 2 0xa6b9a9b8 10 11 (-172951335580481) box12077_9_gram42 box12077_9_gram43
private theorem box12077_9_gram41_checked : box12077_9_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram41_run box12077_9_gram41_left_eq box12077_9_gram41_right_eq box12077_9_gram42_checked box12077_9_gram43_checked

def box12077_9_gram35 : Tree 12 := .split 0 0x0 8 10 (-91983619744444) box12077_9_gram36 box12077_9_gram41
private theorem box12077_9_gram35_checked : box12077_9_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram35_run box12077_9_gram35_left_eq box12077_9_gram35_right_eq box12077_9_gram36_checked box12077_9_gram41_checked

def box12077_9_gram21 : Tree 12 := .split 0 0x0 10 11 (-184461637789601) box12077_9_gram22 box12077_9_gram35
private theorem box12077_9_gram21_checked : box12077_9_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram21_run box12077_9_gram21_left_eq box12077_9_gram21_right_eq box12077_9_gram22_checked box12077_9_gram35_checked

private theorem box12077_9_gram44_run : box12077_9_gram20_right.bind (run row12077Orientation.signs 0 0x0) = box12077_9_gram20_right :=
  run_from_zero row12077Orientation.signs 0 box12077_9_gram20_right

private def box12077_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram20_right 0 0 10 11 (-184461637789601) false).map Grid.toRows)
private def box12077_9_gram44_left : Option (Grid 12) := box12077_9_gram44_leftRows.map Grid.ofRows
private theorem box12077_9_gram44_left_eq : splitChild? row12077Orientation.signs box12077_9_gram20_right 0 0 10 11 (-184461637789601) false = box12077_9_gram44_left := by decide +kernel

private def box12077_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram20_right 0 0 10 11 (-184461637789601) true).map Grid.toRows)
private def box12077_9_gram44_right : Option (Grid 12) := box12077_9_gram44_rightRows.map Grid.ofRows
private theorem box12077_9_gram44_right_eq : splitChild? row12077Orientation.signs box12077_9_gram20_right 0 0 10 11 (-184461637789601) true = box12077_9_gram44_right := by decide +kernel

private theorem box12077_9_gram45_run : box12077_9_gram44_left.bind (run row12077Orientation.signs 0 0x0) = box12077_9_gram44_left :=
  run_from_zero row12077Orientation.signs 0 box12077_9_gram44_left

private def box12077_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram44_left 0 0 8 10 (-46206144489424) false).map Grid.toRows)
private def box12077_9_gram45_left : Option (Grid 12) := box12077_9_gram45_leftRows.map Grid.ofRows
private theorem box12077_9_gram45_left_eq : splitChild? row12077Orientation.signs box12077_9_gram44_left 0 0 8 10 (-46206144489424) false = box12077_9_gram45_left := by decide +kernel

private def box12077_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram44_left 0 0 8 10 (-46206144489424) true).map Grid.toRows)
private def box12077_9_gram45_right : Option (Grid 12) := box12077_9_gram45_rightRows.map Grid.ofRows
private theorem box12077_9_gram45_right_eq : splitChild? row12077Orientation.signs box12077_9_gram44_left 0 0 8 10 (-46206144489424) true = box12077_9_gram45_right := by decide +kernel

private def box12077_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram45_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_9_gram46_run0 : Option (Grid 12) := box12077_9_gram46_run0Rows.map Grid.ofRows
private theorem box12077_9_gram46_run0_eq : (box12077_9_gram45_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_9_gram46_run0 := by decide +kernel

private theorem box12077_9_gram46_run : box12077_9_gram45_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_9_gram46_run0 :=
  box12077_9_gram46_run0_eq

private def box12077_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram46_run0 0 0 10 11 (-195971939998721) false).map Grid.toRows)
private def box12077_9_gram46_left : Option (Grid 12) := box12077_9_gram46_leftRows.map Grid.ofRows
private theorem box12077_9_gram46_left_eq : splitChild? row12077Orientation.signs box12077_9_gram46_run0 0 0 10 11 (-195971939998721) false = box12077_9_gram46_left := by decide +kernel

private def box12077_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram46_run0 0 0 10 11 (-195971939998721) true).map Grid.toRows)
private def box12077_9_gram46_right : Option (Grid 12) := box12077_9_gram46_rightRows.map Grid.ofRows
private theorem box12077_9_gram46_right_eq : splitChild? row12077Orientation.signs box12077_9_gram46_run0 0 0 10 11 (-195971939998721) true = box12077_9_gram46_right := by decide +kernel

private def box12077_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram46_left.bind (run row12077Orientation.signs 11 0x312021977295917475a891a497ba74bab4a9a9b8a9b7))).map Grid.toRows)
private def box12077_9_gram47_run0 : Option (Grid 12) := box12077_9_gram47_run0Rows.map Grid.ofRows
private theorem box12077_9_gram47_run0_eq : (box12077_9_gram46_left.bind (run row12077Orientation.signs 11 0x312021977295917475a891a497ba74bab4a9a9b8a9b7)) = box12077_9_gram47_run0 := by decide +kernel

private theorem box12077_9_gram47_run : box12077_9_gram46_left.bind (run row12077Orientation.signs 11 0x312021977295917475a891a497ba74bab4a9a9b8a9b7) = box12077_9_gram47_run0 :=
  box12077_9_gram47_run0_eq

def box12077_9_gram47 : Tree 12 := .close 11 0x312021977295917475a891a497ba74bab4a9a9b8a9b7
private theorem box12077_9_gram47_checked : box12077_9_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram47_run (by decide +kernel)

private def box12077_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram46_right.bind (run row12077Orientation.signs 10 0x312021977295917475a891a497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_9_gram48_run0 : Option (Grid 12) := box12077_9_gram48_run0Rows.map Grid.ofRows
private theorem box12077_9_gram48_run0_eq : (box12077_9_gram46_right.bind (run row12077Orientation.signs 10 0x312021977295917475a891a497ba74bab4a9a9b8)) = box12077_9_gram48_run0 := by decide +kernel

private theorem box12077_9_gram48_run : box12077_9_gram46_right.bind (run row12077Orientation.signs 10 0x312021977295917475a891a497ba74bab4a9a9b8) = box12077_9_gram48_run0 :=
  box12077_9_gram48_run0_eq

def box12077_9_gram48 : Tree 12 := .close 10 0x312021977295917475a891a497ba74bab4a9a9b8
private theorem box12077_9_gram48_checked : box12077_9_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram48_run (by decide +kernel)

def box12077_9_gram46 : Tree 12 := .split 3 0xa9b797b887ba 10 11 (-195971939998721) box12077_9_gram47 box12077_9_gram48
private theorem box12077_9_gram46_checked : box12077_9_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram46_run box12077_9_gram46_left_eq box12077_9_gram46_right_eq box12077_9_gram47_checked box12077_9_gram48_checked

private def box12077_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram45_right.bind (run row12077Orientation.signs 4 0x97b8a96487baa6b8))).map Grid.toRows)
private def box12077_9_gram49_run0 : Option (Grid 12) := box12077_9_gram49_run0Rows.map Grid.ofRows
private theorem box12077_9_gram49_run0_eq : (box12077_9_gram45_right.bind (run row12077Orientation.signs 4 0x97b8a96487baa6b8)) = box12077_9_gram49_run0 := by decide +kernel

private theorem box12077_9_gram49_run : box12077_9_gram45_right.bind (run row12077Orientation.signs 4 0x97b8a96487baa6b8) = box12077_9_gram49_run0 :=
  box12077_9_gram49_run0_eq

private def box12077_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram49_run0 0 0 10 11 (-195971939998721) false).map Grid.toRows)
private def box12077_9_gram49_left : Option (Grid 12) := box12077_9_gram49_leftRows.map Grid.ofRows
private theorem box12077_9_gram49_left_eq : splitChild? row12077Orientation.signs box12077_9_gram49_run0 0 0 10 11 (-195971939998721) false = box12077_9_gram49_left := by decide +kernel

private def box12077_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram49_run0 0 0 10 11 (-195971939998721) true).map Grid.toRows)
private def box12077_9_gram49_right : Option (Grid 12) := box12077_9_gram49_rightRows.map Grid.ofRows
private theorem box12077_9_gram49_right_eq : splitChild? row12077Orientation.signs box12077_9_gram49_run0 0 0 10 11 (-195971939998721) true = box12077_9_gram49_right := by decide +kernel

private def box12077_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram49_left.bind (run row12077Orientation.signs 22 0x619891b781b7b1a791a761a7b1a4a194917297bab4a9a9b876a8a986729597b8a6b875a887baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_9_gram50_run0 : Option (Grid 12) := box12077_9_gram50_run0Rows.map Grid.ofRows
private theorem box12077_9_gram50_run0_eq : (box12077_9_gram49_left.bind (run row12077Orientation.signs 22 0x619891b781b7b1a791a761a7b1a4a194917297bab4a9a9b876a8a986729597b8a6b875a887baa6b9a9b8a9b7)) = box12077_9_gram50_run0 := by decide +kernel

private theorem box12077_9_gram50_run : box12077_9_gram49_left.bind (run row12077Orientation.signs 22 0x619891b781b7b1a791a761a7b1a4a194917297bab4a9a9b876a8a986729597b8a6b875a887baa6b9a9b8a9b7) = box12077_9_gram50_run0 :=
  box12077_9_gram50_run0_eq

def box12077_9_gram50 : Tree 12 := .close 22 0x619891b781b7b1a791a761a7b1a4a194917297bab4a9a9b876a8a986729597b8a6b875a887baa6b9a9b8a9b7
private theorem box12077_9_gram50_checked : box12077_9_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram50_run (by decide +kernel)

private def box12077_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram49_right.bind (run row12077Orientation.signs 23 0xb1a7b1a6b1a4a19461749172613097ba74bab4a9a9b876a863a8a9867295a6b875a8b4a7a38787ba74baa6b9a9b8))).map Grid.toRows)
private def box12077_9_gram51_run0 : Option (Grid 12) := box12077_9_gram51_run0Rows.map Grid.ofRows
private theorem box12077_9_gram51_run0_eq : (box12077_9_gram49_right.bind (run row12077Orientation.signs 23 0xb1a7b1a6b1a4a19461749172613097ba74bab4a9a9b876a863a8a9867295a6b875a8b4a7a38787ba74baa6b9a9b8)) = box12077_9_gram51_run0 := by decide +kernel

private theorem box12077_9_gram51_run : box12077_9_gram49_right.bind (run row12077Orientation.signs 23 0xb1a7b1a6b1a4a19461749172613097ba74bab4a9a9b876a863a8a9867295a6b875a8b4a7a38787ba74baa6b9a9b8) = box12077_9_gram51_run0 :=
  box12077_9_gram51_run0_eq

def box12077_9_gram51 : Tree 12 := .close 23 0xb1a7b1a6b1a4a19461749172613097ba74bab4a9a9b876a863a8a9867295a6b875a8b4a7a38787ba74baa6b9a9b8
private theorem box12077_9_gram51_checked : box12077_9_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram51_run (by decide +kernel)

def box12077_9_gram49 : Tree 12 := .split 4 0x97b8a96487baa6b8 10 11 (-195971939998721) box12077_9_gram50 box12077_9_gram51
private theorem box12077_9_gram49_checked : box12077_9_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram49_run box12077_9_gram49_left_eq box12077_9_gram49_right_eq box12077_9_gram50_checked box12077_9_gram51_checked

def box12077_9_gram45 : Tree 12 := .split 0 0x0 8 10 (-46206144489424) box12077_9_gram46 box12077_9_gram49
private theorem box12077_9_gram45_checked : box12077_9_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram45_run box12077_9_gram45_left_eq box12077_9_gram45_right_eq box12077_9_gram46_checked box12077_9_gram49_checked

private def box12077_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram44_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_9_gram52_run0 : Option (Grid 12) := box12077_9_gram52_run0Rows.map Grid.ofRows
private theorem box12077_9_gram52_run0_eq : (box12077_9_gram44_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_9_gram52_run0 := by decide +kernel

private theorem box12077_9_gram52_run : box12077_9_gram44_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_9_gram52_run0 :=
  box12077_9_gram52_run0_eq

private def box12077_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram52_run0 0 0 8 10 (-46206144489424) false).map Grid.toRows)
private def box12077_9_gram52_left : Option (Grid 12) := box12077_9_gram52_leftRows.map Grid.ofRows
private theorem box12077_9_gram52_left_eq : splitChild? row12077Orientation.signs box12077_9_gram52_run0 0 0 8 10 (-46206144489424) false = box12077_9_gram52_left := by decide +kernel

private def box12077_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram52_run0 0 0 8 10 (-46206144489424) true).map Grid.toRows)
private def box12077_9_gram52_right : Option (Grid 12) := box12077_9_gram52_rightRows.map Grid.ofRows
private theorem box12077_9_gram52_right_eq : splitChild? row12077Orientation.signs box12077_9_gram52_run0 0 0 8 10 (-46206144489424) true = box12077_9_gram52_right := by decide +kernel

private def box12077_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram52_left.bind (run row12077Orientation.signs 4 0x75a891a487baa9b8))).map Grid.toRows)
private def box12077_9_gram53_run0 : Option (Grid 12) := box12077_9_gram53_run0Rows.map Grid.ofRows
private theorem box12077_9_gram53_run0_eq : (box12077_9_gram52_left.bind (run row12077Orientation.signs 4 0x75a891a487baa9b8)) = box12077_9_gram53_run0 := by decide +kernel

private theorem box12077_9_gram53_run : box12077_9_gram52_left.bind (run row12077Orientation.signs 4 0x75a891a487baa9b8) = box12077_9_gram53_run0 :=
  box12077_9_gram53_run0_eq

private def box12077_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram53_run0 0 0 10 11 (-172951335580481) false).map Grid.toRows)
private def box12077_9_gram53_left : Option (Grid 12) := box12077_9_gram53_leftRows.map Grid.ofRows
private theorem box12077_9_gram53_left_eq : splitChild? row12077Orientation.signs box12077_9_gram53_run0 0 0 10 11 (-172951335580481) false = box12077_9_gram53_left := by decide +kernel

private def box12077_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram53_run0 0 0 10 11 (-172951335580481) true).map Grid.toRows)
private def box12077_9_gram53_right : Option (Grid 12) := box12077_9_gram53_rightRows.map Grid.ofRows
private theorem box12077_9_gram53_right_eq : splitChild? row12077Orientation.signs box12077_9_gram53_run0 0 0 10 11 (-172951335580481) true = box12077_9_gram53_right := by decide +kernel

private def box12077_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram53_left.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_9_gram54_run0 : Option (Grid 12) := box12077_9_gram54_run0Rows.map Grid.ofRows
private theorem box12077_9_gram54_run0_eq : (box12077_9_gram53_left.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8)) = box12077_9_gram54_run0 := by decide +kernel

private theorem box12077_9_gram54_run : box12077_9_gram53_left.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8) = box12077_9_gram54_run0 :=
  box12077_9_gram54_run0_eq

def box12077_9_gram54 : Tree 12 := .close 8 0x312021977295917497ba74bab4a9a9b8
private theorem box12077_9_gram54_checked : box12077_9_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram54_run (by decide +kernel)

private def box12077_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram53_right.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_9_gram55_run0 : Option (Grid 12) := box12077_9_gram55_run0Rows.map Grid.ofRows
private theorem box12077_9_gram55_run0_eq : (box12077_9_gram53_right.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8)) = box12077_9_gram55_run0 := by decide +kernel

private theorem box12077_9_gram55_run : box12077_9_gram53_right.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8) = box12077_9_gram55_run0 :=
  box12077_9_gram55_run0_eq

def box12077_9_gram55 : Tree 12 := .close 8 0x312021977295917497ba74bab4a9a9b8
private theorem box12077_9_gram55_checked : box12077_9_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram55_run (by decide +kernel)

def box12077_9_gram53 : Tree 12 := .split 4 0x75a891a487baa9b8 10 11 (-172951335580481) box12077_9_gram54 box12077_9_gram55
private theorem box12077_9_gram53_checked : box12077_9_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram53_run box12077_9_gram53_left_eq box12077_9_gram53_right_eq box12077_9_gram54_checked box12077_9_gram55_checked

private def box12077_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram52_right.bind (run row12077Orientation.signs 32 0x643161a8619843a681a6a19461946174816391726130213063a8a3b7b3a774a6729591a46032326097baa9b876a875a8b3a860a8a38787a6a98687baa6b8a085a083))).map Grid.toRows)
private def box12077_9_gram56_run0 : Option (Grid 12) := box12077_9_gram56_run0Rows.map Grid.ofRows
private theorem box12077_9_gram56_run0_eq : (box12077_9_gram52_right.bind (run row12077Orientation.signs 32 0x643161a8619843a681a6a19461946174816391726130213063a8a3b7b3a774a6729591a46032326097baa9b876a875a8b3a860a8a38787a6a98687baa6b8a085a083)) = box12077_9_gram56_run0 := by decide +kernel

private def box12077_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram56_run0.bind (run row12077Orientation.signs 1 0x6431))).map Grid.toRows)
private def box12077_9_gram56_run32 : Option (Grid 12) := box12077_9_gram56_run32Rows.map Grid.ofRows
private theorem box12077_9_gram56_run32_eq : (box12077_9_gram56_run0.bind (run row12077Orientation.signs 1 0x6431)) = box12077_9_gram56_run32 := by decide +kernel

private theorem box12077_9_gram56_run : box12077_9_gram52_right.bind (run row12077Orientation.signs 33 0x643161a8619843a681a6a19461946174816391726130213063a8a3b7b3a774a6729591a46032326097baa9b876a875a8b3a860a8a38787a6a98687baa6b8a085a083) = box12077_9_gram56_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0x643161a8619843a681a6a19461946174816391726130213063a8a3b7b3a774a6729591a46032326097baa9b876a875a8b3a860a8a38787a6a98687baa6b8a085a083 box12077_9_gram56_run0_eq (box12077_9_gram56_run32_eq)

def box12077_9_gram56 : Tree 12 := .close 33 0x643161a8619843a681a6a19461946174816391726130213063a8a3b7b3a774a6729591a46032326097baa9b876a875a8b3a860a8a38787a6a98687baa6b8a085a083
private theorem box12077_9_gram56_checked : box12077_9_gram56.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram56_run (by decide +kernel)

def box12077_9_gram52 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-46206144489424) box12077_9_gram53 box12077_9_gram56
private theorem box12077_9_gram52_checked : box12077_9_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram52_run box12077_9_gram52_left_eq box12077_9_gram52_right_eq box12077_9_gram53_checked box12077_9_gram56_checked

def box12077_9_gram44 : Tree 12 := .split 0 0x0 10 11 (-184461637789601) box12077_9_gram45 box12077_9_gram52
private theorem box12077_9_gram44_checked : box12077_9_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram44_run box12077_9_gram44_left_eq box12077_9_gram44_right_eq box12077_9_gram45_checked box12077_9_gram52_checked

def box12077_9_gram20 : Tree 12 := .split 0 0x0 8 10 (-69094882116934) box12077_9_gram21 box12077_9_gram44
private theorem box12077_9_gram20_checked : box12077_9_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram20_run box12077_9_gram20_left_eq box12077_9_gram20_right_eq box12077_9_gram21_checked box12077_9_gram44_checked

private theorem box12077_9_gram57_run : box12077_9_gram19_right.bind (run row12077Orientation.signs 0 0x0) = box12077_9_gram19_right :=
  run_from_zero row12077Orientation.signs 0 box12077_9_gram19_right

private def box12077_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram19_right 0 0 8 10 (-69094882116934) false).map Grid.toRows)
private def box12077_9_gram57_left : Option (Grid 12) := box12077_9_gram57_leftRows.map Grid.ofRows
private theorem box12077_9_gram57_left_eq : splitChild? row12077Orientation.signs box12077_9_gram19_right 0 0 8 10 (-69094882116934) false = box12077_9_gram57_left := by decide +kernel

private def box12077_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram19_right 0 0 8 10 (-69094882116934) true).map Grid.toRows)
private def box12077_9_gram57_right : Option (Grid 12) := box12077_9_gram57_rightRows.map Grid.ofRows
private theorem box12077_9_gram57_right_eq : splitChild? row12077Orientation.signs box12077_9_gram19_right 0 0 8 10 (-69094882116934) true = box12077_9_gram57_right := by decide +kernel

private def box12077_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram57_left.bind (run row12077Orientation.signs 4 0xa6b9a9b8a685a285))).map Grid.toRows)
private def box12077_9_gram58_run0 : Option (Grid 12) := box12077_9_gram58_run0Rows.map Grid.ofRows
private theorem box12077_9_gram58_run0_eq : (box12077_9_gram57_left.bind (run row12077Orientation.signs 4 0xa6b9a9b8a685a285)) = box12077_9_gram58_run0 := by decide +kernel

private theorem box12077_9_gram58_run : box12077_9_gram57_left.bind (run row12077Orientation.signs 4 0xa6b9a9b8a685a285) = box12077_9_gram58_run0 :=
  box12077_9_gram58_run0_eq

private def box12077_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram58_run0 0 0 10 11 (-138420428953119) false).map Grid.toRows)
private def box12077_9_gram58_left : Option (Grid 12) := box12077_9_gram58_leftRows.map Grid.ofRows
private theorem box12077_9_gram58_left_eq : splitChild? row12077Orientation.signs box12077_9_gram58_run0 0 0 10 11 (-138420428953119) false = box12077_9_gram58_left := by decide +kernel

private def box12077_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram58_run0 0 0 10 11 (-138420428953119) true).map Grid.toRows)
private def box12077_9_gram58_right : Option (Grid 12) := box12077_9_gram58_rightRows.map Grid.ofRows
private theorem box12077_9_gram58_right_eq : splitChild? row12077Orientation.signs box12077_9_gram58_run0 0 0 10 11 (-138420428953119) true = box12077_9_gram58_right := by decide +kernel

private theorem box12077_9_gram59_run : box12077_9_gram58_left.bind (run row12077Orientation.signs 0 0x0) = box12077_9_gram58_left :=
  run_from_zero row12077Orientation.signs 0 box12077_9_gram58_left

private def box12077_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram58_left 0 0 8 10 (-91983619744444) false).map Grid.toRows)
private def box12077_9_gram59_left : Option (Grid 12) := box12077_9_gram59_leftRows.map Grid.ofRows
private theorem box12077_9_gram59_left_eq : splitChild? row12077Orientation.signs box12077_9_gram58_left 0 0 8 10 (-91983619744444) false = box12077_9_gram59_left := by decide +kernel

private def box12077_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram58_left 0 0 8 10 (-91983619744444) true).map Grid.toRows)
private def box12077_9_gram59_right : Option (Grid 12) := box12077_9_gram59_rightRows.map Grid.ofRows
private theorem box12077_9_gram59_right_eq : splitChild? row12077Orientation.signs box12077_9_gram58_left 0 0 8 10 (-91983619744444) true = box12077_9_gram59_right := by decide +kernel

private def box12077_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram59_left.bind (run row12077Orientation.signs 32 0x6532324121304320321042b9b4a9a9b865b853b8b5a863a832a8b3a72197a38792b682b687a642a6b286a286a8b5b29582957295ba85403197ba72a995b876a8b5a892b643a6a986b586b286a685658282a6a37697ba87baa6b8a285))).map Grid.toRows)
private def box12077_9_gram60_run0 : Option (Grid 12) := box12077_9_gram60_run0Rows.map Grid.ofRows
private theorem box12077_9_gram60_run0_eq : (box12077_9_gram59_left.bind (run row12077Orientation.signs 32 0x6532324121304320321042b9b4a9a9b865b853b8b5a863a832a8b3a72197a38792b682b687a642a6b286a286a8b5b29582957295ba85403197ba72a995b876a8b5a892b643a6a986b586b286a685658282a6a37697ba87baa6b8a285)) = box12077_9_gram60_run0 := by decide +kernel

private def box12077_9_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram60_run0.bind (run row12077Orientation.signs 14 0x6532324121304320321042b9b4a9a9b865b853b8b5a863a832a8b3a7))).map Grid.toRows)
private def box12077_9_gram60_run32 : Option (Grid 12) := box12077_9_gram60_run32Rows.map Grid.ofRows
private theorem box12077_9_gram60_run32_eq : (box12077_9_gram60_run0.bind (run row12077Orientation.signs 14 0x6532324121304320321042b9b4a9a9b865b853b8b5a863a832a8b3a7)) = box12077_9_gram60_run32 := by decide +kernel

private theorem box12077_9_gram60_run : box12077_9_gram59_left.bind (run row12077Orientation.signs 46 0x6532324121304320321042b9b4a9a9b865b853b8b5a863a832a8b3a72197a38792b682b687a642a6b286a286a8b5b29582957295ba85403197ba72a995b876a8b5a892b643a6a986b586b286a685658282a6a37697ba87baa6b8a285) = box12077_9_gram60_run32 :=
  run_from_eq row12077Orientation.signs 32 14 0x6532324121304320321042b9b4a9a9b865b853b8b5a863a832a8b3a72197a38792b682b687a642a6b286a286a8b5b29582957295ba85403197ba72a995b876a8b5a892b643a6a986b586b286a685658282a6a37697ba87baa6b8a285 box12077_9_gram60_run0_eq (box12077_9_gram60_run32_eq)

def box12077_9_gram60 : Tree 12 := .close 46 0x6532324121304320321042b9b4a9a9b865b853b8b5a863a832a8b3a72197a38792b682b687a642a6b286a286a8b5b29582957295ba85403197ba72a995b876a8b5a892b643a6a986b586b286a685658282a6a37697ba87baa6b8a285
private theorem box12077_9_gram60_checked : box12077_9_gram60.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram59_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram60_run (by decide +kernel)

private def box12077_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram59_right.bind (run row12077Orientation.signs 32 0x91a49174718391ba81baa1b8b1a781a7b1a4a19491a7a194917272a972a892b682b6b295a285a2b892b682b6b286b295829595b8b5a8b5a7b17375a8b3a774a6a37697ba87ba74bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_9_gram61_run0 : Option (Grid 12) := box12077_9_gram61_run0Rows.map Grid.ofRows
private theorem box12077_9_gram61_run0_eq : (box12077_9_gram59_right.bind (run row12077Orientation.signs 32 0x91a49174718391ba81baa1b8b1a781a7b1a4a19491a7a194917272a972a892b682b6b295a285a2b892b682b6b286b295829595b8b5a8b5a7b17375a8b3a774a6a37697ba87ba74bab4a9a9b8a6b8)) = box12077_9_gram61_run0 := by decide +kernel

private def box12077_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram61_run0.bind (run row12077Orientation.signs 7 0x91a49174718391ba81baa1b8b1a7))).map Grid.toRows)
private def box12077_9_gram61_run32 : Option (Grid 12) := box12077_9_gram61_run32Rows.map Grid.ofRows
private theorem box12077_9_gram61_run32_eq : (box12077_9_gram61_run0.bind (run row12077Orientation.signs 7 0x91a49174718391ba81baa1b8b1a7)) = box12077_9_gram61_run32 := by decide +kernel

private theorem box12077_9_gram61_run : box12077_9_gram59_right.bind (run row12077Orientation.signs 39 0x91a49174718391ba81baa1b8b1a781a7b1a4a19491a7a194917272a972a892b682b6b295a285a2b892b682b6b286b295829595b8b5a8b5a7b17375a8b3a774a6a37697ba87ba74bab4a9a9b8a6b8) = box12077_9_gram61_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0x91a49174718391ba81baa1b8b1a781a7b1a4a19491a7a194917272a972a892b682b6b295a285a2b892b682b6b286b295829595b8b5a8b5a7b17375a8b3a774a6a37697ba87ba74bab4a9a9b8a6b8 box12077_9_gram61_run0_eq (box12077_9_gram61_run32_eq)

def box12077_9_gram61 : Tree 12 := .close 39 0x91a49174718391ba81baa1b8b1a781a7b1a4a19491a7a194917272a972a892b682b6b295a285a2b892b682b6b286b295829595b8b5a8b5a7b17375a8b3a774a6a37697ba87ba74bab4a9a9b8a6b8
private theorem box12077_9_gram61_checked : box12077_9_gram61.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram59_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram61_run (by decide +kernel)

def box12077_9_gram59 : Tree 12 := .split 0 0x0 8 10 (-91983619744444) box12077_9_gram60 box12077_9_gram61
private theorem box12077_9_gram59_checked : box12077_9_gram59.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram59_run box12077_9_gram59_left_eq box12077_9_gram59_right_eq box12077_9_gram60_checked box12077_9_gram61_checked

private def box12077_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram58_right.bind (run row12077Orientation.signs 14 0x86a5a6b865a8a8b6a685a8b6a685658282a6a685658282a6a286a6b8))).map Grid.toRows)
private def box12077_9_gram62_run0 : Option (Grid 12) := box12077_9_gram62_run0Rows.map Grid.ofRows
private theorem box12077_9_gram62_run0_eq : (box12077_9_gram58_right.bind (run row12077Orientation.signs 14 0x86a5a6b865a8a8b6a685a8b6a685658282a6a685658282a6a286a6b8)) = box12077_9_gram62_run0 := by decide +kernel

private theorem box12077_9_gram62_run : box12077_9_gram58_right.bind (run row12077Orientation.signs 14 0x86a5a6b865a8a8b6a685a8b6a685658282a6a685658282a6a286a6b8) = box12077_9_gram62_run0 :=
  box12077_9_gram62_run0_eq

def box12077_9_gram62 : Tree 12 := .close 14 0x86a5a6b865a8a8b6a685a8b6a685658282a6a685658282a6a286a6b8
private theorem box12077_9_gram62_checked : box12077_9_gram62.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram62_run (by decide +kernel)

def box12077_9_gram58 : Tree 12 := .split 4 0xa6b9a9b8a685a285 10 11 (-138420428953119) box12077_9_gram59 box12077_9_gram62
private theorem box12077_9_gram58_checked : box12077_9_gram58.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram57_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram58_run box12077_9_gram58_left_eq box12077_9_gram58_right_eq box12077_9_gram59_checked box12077_9_gram62_checked

private def box12077_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram57_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085))).map Grid.toRows)
private def box12077_9_gram63_run0 : Option (Grid 12) := box12077_9_gram63_run0Rows.map Grid.ofRows
private theorem box12077_9_gram63_run0_eq : (box12077_9_gram57_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085)) = box12077_9_gram63_run0 := by decide +kernel

private theorem box12077_9_gram63_run : box12077_9_gram57_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085) = box12077_9_gram63_run0 :=
  box12077_9_gram63_run0_eq

private def box12077_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram63_run0 0 0 10 11 (-138420428953119) false).map Grid.toRows)
private def box12077_9_gram63_left : Option (Grid 12) := box12077_9_gram63_leftRows.map Grid.ofRows
private theorem box12077_9_gram63_left_eq : splitChild? row12077Orientation.signs box12077_9_gram63_run0 0 0 10 11 (-138420428953119) false = box12077_9_gram63_left := by decide +kernel

private def box12077_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram63_run0 0 0 10 11 (-138420428953119) true).map Grid.toRows)
private def box12077_9_gram63_right : Option (Grid 12) := box12077_9_gram63_rightRows.map Grid.ofRows
private theorem box12077_9_gram63_right_eq : splitChild? row12077Orientation.signs box12077_9_gram63_run0 0 0 10 11 (-138420428953119) true = box12077_9_gram63_right := by decide +kernel

private def box12077_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram63_left.bind (run row12077Orientation.signs 2 0x87baa6b8))).map Grid.toRows)
private def box12077_9_gram64_run0 : Option (Grid 12) := box12077_9_gram64_run0Rows.map Grid.ofRows
private theorem box12077_9_gram64_run0_eq : (box12077_9_gram63_left.bind (run row12077Orientation.signs 2 0x87baa6b8)) = box12077_9_gram64_run0 := by decide +kernel

private theorem box12077_9_gram64_run : box12077_9_gram63_left.bind (run row12077Orientation.signs 2 0x87baa6b8) = box12077_9_gram64_run0 :=
  box12077_9_gram64_run0_eq

private def box12077_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram64_run0 0 0 8 10 (-46206144489424) false).map Grid.toRows)
private def box12077_9_gram64_left : Option (Grid 12) := box12077_9_gram64_leftRows.map Grid.ofRows
private theorem box12077_9_gram64_left_eq : splitChild? row12077Orientation.signs box12077_9_gram64_run0 0 0 8 10 (-46206144489424) false = box12077_9_gram64_left := by decide +kernel

private def box12077_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram64_run0 0 0 8 10 (-46206144489424) true).map Grid.toRows)
private def box12077_9_gram64_right : Option (Grid 12) := box12077_9_gram64_rightRows.map Grid.ofRows
private theorem box12077_9_gram64_right_eq : splitChild? row12077Orientation.signs box12077_9_gram64_run0 0 0 8 10 (-46206144489424) true = box12077_9_gram64_right := by decide +kernel

private def box12077_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram64_left.bind (run row12077Orientation.signs 28 0xa074a0647064a063403163a8a3b743a6b3a863a8a3b774baa0b876a8b3a8a38787a6b4a674a6a376b08487ba84b9b4a9a9b8a6b876a884a6))).map Grid.toRows)
private def box12077_9_gram65_run0 : Option (Grid 12) := box12077_9_gram65_run0Rows.map Grid.ofRows
private theorem box12077_9_gram65_run0_eq : (box12077_9_gram64_left.bind (run row12077Orientation.signs 28 0xa074a0647064a063403163a8a3b743a6b3a863a8a3b774baa0b876a8b3a8a38787a6b4a674a6a376b08487ba84b9b4a9a9b8a6b876a884a6)) = box12077_9_gram65_run0 := by decide +kernel

private theorem box12077_9_gram65_run : box12077_9_gram64_left.bind (run row12077Orientation.signs 28 0xa074a0647064a063403163a8a3b743a6b3a863a8a3b774baa0b876a8b3a8a38787a6b4a674a6a376b08487ba84b9b4a9a9b8a6b876a884a6) = box12077_9_gram65_run0 :=
  box12077_9_gram65_run0_eq

def box12077_9_gram65 : Tree 12 := .close 28 0xa074a0647064a063403163a8a3b743a6b3a863a8a3b774baa0b876a8b3a8a38787a6b4a674a6a376b08487ba84b9b4a9a9b8a6b876a884a6
private theorem box12077_9_gram65_checked : box12077_9_gram65.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram64_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram65_run (by decide +kernel)

private def box12077_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram64_right.bind (run row12077Orientation.signs 19 0xa074a0647064a063403163a8a3b743a676a8b3a863a8a3b774bab4a9a9b8a6b8b3a8a387a085))).map Grid.toRows)
private def box12077_9_gram66_run0 : Option (Grid 12) := box12077_9_gram66_run0Rows.map Grid.ofRows
private theorem box12077_9_gram66_run0_eq : (box12077_9_gram64_right.bind (run row12077Orientation.signs 19 0xa074a0647064a063403163a8a3b743a676a8b3a863a8a3b774bab4a9a9b8a6b8b3a8a387a085)) = box12077_9_gram66_run0 := by decide +kernel

private theorem box12077_9_gram66_run : box12077_9_gram64_right.bind (run row12077Orientation.signs 19 0xa074a0647064a063403163a8a3b743a676a8b3a863a8a3b774bab4a9a9b8a6b8b3a8a387a085) = box12077_9_gram66_run0 :=
  box12077_9_gram66_run0_eq

def box12077_9_gram66 : Tree 12 := .close 19 0xa074a0647064a063403163a8a3b743a676a8b3a863a8a3b774bab4a9a9b8a6b8b3a8a387a085
private theorem box12077_9_gram66_checked : box12077_9_gram66.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram64_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram66_run (by decide +kernel)

def box12077_9_gram64 : Tree 12 := .split 2 0x87baa6b8 8 10 (-46206144489424) box12077_9_gram65 box12077_9_gram66
private theorem box12077_9_gram64_checked : box12077_9_gram64.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram63_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram64_run box12077_9_gram64_left_eq box12077_9_gram64_right_eq box12077_9_gram65_checked box12077_9_gram66_checked

private def box12077_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram63_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a8a37687baa6b8))).map Grid.toRows)
private def box12077_9_gram67_run0 : Option (Grid 12) := box12077_9_gram67_run0Rows.map Grid.ofRows
private theorem box12077_9_gram67_run0_eq : (box12077_9_gram63_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a8a37687baa6b8)) = box12077_9_gram67_run0 := by decide +kernel

private theorem box12077_9_gram67_run : box12077_9_gram63_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a8a37687baa6b8) = box12077_9_gram67_run0 :=
  box12077_9_gram67_run0_eq

private def box12077_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram67_run0 0 0 8 10 (-46206144489424) false).map Grid.toRows)
private def box12077_9_gram67_left : Option (Grid 12) := box12077_9_gram67_leftRows.map Grid.ofRows
private theorem box12077_9_gram67_left_eq : splitChild? row12077Orientation.signs box12077_9_gram67_run0 0 0 8 10 (-46206144489424) false = box12077_9_gram67_left := by decide +kernel

private def box12077_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram67_run0 0 0 8 10 (-46206144489424) true).map Grid.toRows)
private def box12077_9_gram67_right : Option (Grid 12) := box12077_9_gram67_rightRows.map Grid.ofRows
private theorem box12077_9_gram67_right_eq : splitChild? row12077Orientation.signs box12077_9_gram67_run0 0 0 8 10 (-46206144489424) true = box12077_9_gram67_right := by decide +kernel

private def box12077_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram67_left.bind (run row12077Orientation.signs 32 0xb1a8b1a7b1a4a1949172b1302130b3a8b3a7a38792b672b6b28672a5b2958295a285b08582655062326097ba87ba75bab4a9a9b895b865b8b5a875a860a8a083))).map Grid.toRows)
private def box12077_9_gram68_run0 : Option (Grid 12) := box12077_9_gram68_run0Rows.map Grid.ofRows
private theorem box12077_9_gram68_run0_eq : (box12077_9_gram67_left.bind (run row12077Orientation.signs 32 0xb1a8b1a7b1a4a1949172b1302130b3a8b3a7a38792b672b6b28672a5b2958295a285b08582655062326097ba87ba75bab4a9a9b895b865b8b5a875a860a8a083)) = box12077_9_gram68_run0 := by decide +kernel

private theorem box12077_9_gram68_run : box12077_9_gram67_left.bind (run row12077Orientation.signs 32 0xb1a8b1a7b1a4a1949172b1302130b3a8b3a7a38792b672b6b28672a5b2958295a285b08582655062326097ba87ba75bab4a9a9b895b865b8b5a875a860a8a083) = box12077_9_gram68_run0 :=
  box12077_9_gram68_run0_eq

def box12077_9_gram68 : Tree 12 := .close 32 0xb1a8b1a7b1a4a1949172b1302130b3a8b3a7a38792b672b6b28672a5b2958295a285b08582655062326097ba87ba75bab4a9a9b895b865b8b5a875a860a8a083
private theorem box12077_9_gram68_checked : box12077_9_gram68.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram67_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram68_run (by decide +kernel)

private def box12077_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram67_right.bind (run row12077Orientation.signs 28 0x643161a8619843a681a6a194617491726130213076a863a860a8a3b772a5326097ba75ba74bab4a9a9b8a6b875a8b3a860a8a387a286a083))).map Grid.toRows)
private def box12077_9_gram69_run0 : Option (Grid 12) := box12077_9_gram69_run0Rows.map Grid.ofRows
private theorem box12077_9_gram69_run0_eq : (box12077_9_gram67_right.bind (run row12077Orientation.signs 28 0x643161a8619843a681a6a194617491726130213076a863a860a8a3b772a5326097ba75ba74bab4a9a9b8a6b875a8b3a860a8a387a286a083)) = box12077_9_gram69_run0 := by decide +kernel

private theorem box12077_9_gram69_run : box12077_9_gram67_right.bind (run row12077Orientation.signs 28 0x643161a8619843a681a6a194617491726130213076a863a860a8a3b772a5326097ba75ba74bab4a9a9b8a6b875a8b3a860a8a387a286a083) = box12077_9_gram69_run0 :=
  box12077_9_gram69_run0_eq

def box12077_9_gram69 : Tree 12 := .close 28 0x643161a8619843a681a6a194617491726130213076a863a860a8a3b772a5326097ba75ba74bab4a9a9b8a6b875a8b3a860a8a387a286a083
private theorem box12077_9_gram69_checked : box12077_9_gram69.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram67_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram69_run (by decide +kernel)

def box12077_9_gram67 : Tree 12 := .split 6 0x65b9b5a775a8a37687baa6b8 8 10 (-46206144489424) box12077_9_gram68 box12077_9_gram69
private theorem box12077_9_gram67_checked : box12077_9_gram67.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram63_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram67_run box12077_9_gram67_left_eq box12077_9_gram67_right_eq box12077_9_gram68_checked box12077_9_gram69_checked

def box12077_9_gram63 : Tree 12 := .split 3 0xa6b9a9b8a085 10 11 (-138420428953119) box12077_9_gram64 box12077_9_gram67
private theorem box12077_9_gram63_checked : box12077_9_gram63.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram57_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram63_run box12077_9_gram63_left_eq box12077_9_gram63_right_eq box12077_9_gram64_checked box12077_9_gram67_checked

def box12077_9_gram57 : Tree 12 := .split 0 0x0 8 10 (-69094882116934) box12077_9_gram58 box12077_9_gram63
private theorem box12077_9_gram57_checked : box12077_9_gram57.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram57_run box12077_9_gram57_left_eq box12077_9_gram57_right_eq box12077_9_gram58_checked box12077_9_gram63_checked

def box12077_9_gram19 : Tree 12 := .split 0 0x0 10 11 (-161441033371360) box12077_9_gram20 box12077_9_gram57
theorem box12077_9_gram19_checked : box12077_9_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram19_run box12077_9_gram19_left_eq box12077_9_gram19_right_eq box12077_9_gram20_checked box12077_9_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
