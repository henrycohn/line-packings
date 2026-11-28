module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram21_run : box17503_1_gram20_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram20_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram20_left

private def box17503_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram20_left 0 0 8 10 (-143241407212878) false).map Grid.toRows)
private def box17503_1_gram21_left : Option (Grid 11) := box17503_1_gram21_leftRows.map Grid.ofRows
private theorem box17503_1_gram21_left_eq : splitChild? row17503Orientation.signs box17503_1_gram20_left 0 0 8 10 (-143241407212878) false = box17503_1_gram21_left := by decide +kernel

private def box17503_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram20_left 0 0 8 10 (-143241407212878) true).map Grid.toRows)
private def box17503_1_gram21_right : Option (Grid 11) := box17503_1_gram21_rightRows.map Grid.ofRows
private theorem box17503_1_gram21_right_eq : splitChild? row17503Orientation.signs box17503_1_gram20_left 0 0 8 10 (-143241407212878) true = box17503_1_gram21_right := by decide +kernel

private def box17503_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram21_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a584a1))).map Grid.toRows)
private def box17503_1_gram22_run0 : Option (Grid 11) := box17503_1_gram22_run0Rows.map Grid.ofRows
private theorem box17503_1_gram22_run0_eq : (box17503_1_gram21_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a584a1)) = box17503_1_gram22_run0 := by decide +kernel

private def box17503_1_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram22_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_1_gram22_run8 : Option (Grid 11) := box17503_1_gram22_run8Rows.map Grid.ofRows
private theorem box17503_1_gram22_run8_eq : (box17503_1_gram22_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_1_gram22_run8 := by decide +kernel

private theorem box17503_1_gram22_run : box17503_1_gram21_left.bind (run row17503Orientation.signs 9 0xa28582a5a28582a5a28582a5a28582a584a1) = box17503_1_gram22_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a5a28582a5a28582a5a28582a584a1 box17503_1_gram22_run0_eq (box17503_1_gram22_run8_eq)

private def box17503_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram22_run8 0 0 1 8 (144961716234878) false).map Grid.toRows)
private def box17503_1_gram22_left : Option (Grid 11) := box17503_1_gram22_leftRows.map Grid.ofRows
private theorem box17503_1_gram22_left_eq : splitChild? row17503Orientation.signs box17503_1_gram22_run8 0 0 1 8 (144961716234878) false = box17503_1_gram22_left := by decide +kernel

private def box17503_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram22_run8 0 0 1 8 (144961716234878) true).map Grid.toRows)
private def box17503_1_gram22_right : Option (Grid 11) := box17503_1_gram22_rightRows.map Grid.ofRows
private theorem box17503_1_gram22_right_eq : splitChild? row17503Orientation.signs box17503_1_gram22_run8 0 0 1 8 (144961716234878) true = box17503_1_gram22_right := by decide +kernel

private def box17503_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram22_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_1_gram23_run0 : Option (Grid 11) := box17503_1_gram23_run0Rows.map Grid.ofRows
private theorem box17503_1_gram23_run0_eq : (box17503_1_gram22_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_1_gram23_run0 := by decide +kernel

private theorem box17503_1_gram23_run : box17503_1_gram22_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_1_gram23_run0 :=
  box17503_1_gram23_run0_eq

private def box17503_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram23_run0 0 0 1 10 (13651265089218) false).map Grid.toRows)
private def box17503_1_gram23_left : Option (Grid 11) := box17503_1_gram23_leftRows.map Grid.ofRows
private theorem box17503_1_gram23_left_eq : splitChild? row17503Orientation.signs box17503_1_gram23_run0 0 0 1 10 (13651265089218) false = box17503_1_gram23_left := by decide +kernel

private def box17503_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram23_run0 0 0 1 10 (13651265089218) true).map Grid.toRows)
private def box17503_1_gram23_right : Option (Grid 11) := box17503_1_gram23_rightRows.map Grid.ofRows
private theorem box17503_1_gram23_right_eq : splitChild? row17503Orientation.signs box17503_1_gram23_run0 0 0 1 10 (13651265089218) true = box17503_1_gram23_right := by decide +kernel

private def box17503_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram23_left.bind (run row17503Orientation.signs 4 0xa341438184a1a041))).map Grid.toRows)
private def box17503_1_gram24_run0 : Option (Grid 11) := box17503_1_gram24_run0Rows.map Grid.ofRows
private theorem box17503_1_gram24_run0_eq : (box17503_1_gram23_left.bind (run row17503Orientation.signs 4 0xa341438184a1a041)) = box17503_1_gram24_run0 := by decide +kernel

private theorem box17503_1_gram24_run : box17503_1_gram23_left.bind (run row17503Orientation.signs 4 0xa341438184a1a041) = box17503_1_gram24_run0 :=
  box17503_1_gram24_run0_eq

private def box17503_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram24_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram24_left : Option (Grid 11) := box17503_1_gram24_leftRows.map Grid.ofRows
private theorem box17503_1_gram24_left_eq : splitChild? row17503Orientation.signs box17503_1_gram24_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram24_left := by decide +kernel

private def box17503_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram24_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram24_right : Option (Grid 11) := box17503_1_gram24_rightRows.map Grid.ofRows
private theorem box17503_1_gram24_right_eq : splitChild? row17503Orientation.signs box17503_1_gram24_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram24_right := by decide +kernel

private def box17503_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram24_left.bind (run row17503Orientation.signs 8 0x802182a0218082302130a210321021a9927682a5a285a07397a172a18271a387a9847183708387a184a1))).map Grid.toRows)
private def box17503_1_gram25_run0 : Option (Grid 11) := box17503_1_gram25_run0Rows.map Grid.ofRows
private theorem box17503_1_gram25_run0_eq : (box17503_1_gram24_left.bind (run row17503Orientation.signs 8 0x802182a0218082302130a210321021a9927682a5a285a07397a172a18271a387a9847183708387a184a1)) = box17503_1_gram25_run0 := by decide +kernel

private def box17503_1_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram25_run0.bind (run row17503Orientation.signs 8 0x802182a0218082302130a210321021a9927682a5a285a07397a1))).map Grid.toRows)
private def box17503_1_gram25_run8 : Option (Grid 11) := box17503_1_gram25_run8Rows.map Grid.ofRows
private theorem box17503_1_gram25_run8_eq : (box17503_1_gram25_run0.bind (run row17503Orientation.signs 8 0x802182a0218082302130a210321021a9927682a5a285a07397a1)) = box17503_1_gram25_run8 := by decide +kernel

private def box17503_1_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram25_run8.bind (run row17503Orientation.signs 5 0x802182a0218082302130))).map Grid.toRows)
private def box17503_1_gram25_run16 : Option (Grid 11) := box17503_1_gram25_run16Rows.map Grid.ofRows
private theorem box17503_1_gram25_run16_eq : (box17503_1_gram25_run8.bind (run row17503Orientation.signs 5 0x802182a0218082302130)) = box17503_1_gram25_run16 := by decide +kernel

private theorem box17503_1_gram25_run : box17503_1_gram24_left.bind (run row17503Orientation.signs 21 0x802182a0218082302130a210321021a9927682a5a285a07397a172a18271a387a9847183708387a184a1) = box17503_1_gram25_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x802182a0218082302130a210321021a9927682a5a285a07397a172a18271a387a9847183708387a184a1 box17503_1_gram25_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x802182a0218082302130a210321021a9927682a5a285a07397a1 box17503_1_gram25_run8_eq (box17503_1_gram25_run16_eq))

def box17503_1_gram25 : Tree 11 := .close 21 0x802182a0218082302130a210321021a9927682a5a285a07397a172a18271a387a9847183708387a184a1
private theorem box17503_1_gram25_checked : box17503_1_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram25_run (by decide +kernel)

private def box17503_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram24_right.bind (run row17503Orientation.signs 8 0xa2102187a08782a5a28571837083a07387a182a1a381))).map Grid.toRows)
private def box17503_1_gram26_run0 : Option (Grid 11) := box17503_1_gram26_run0Rows.map Grid.ofRows
private theorem box17503_1_gram26_run0_eq : (box17503_1_gram24_right.bind (run row17503Orientation.signs 8 0xa2102187a08782a5a28571837083a07387a182a1a381)) = box17503_1_gram26_run0 := by decide +kernel

private def box17503_1_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram26_run0.bind (run row17503Orientation.signs 3 0xa2102187a087))).map Grid.toRows)
private def box17503_1_gram26_run8 : Option (Grid 11) := box17503_1_gram26_run8Rows.map Grid.ofRows
private theorem box17503_1_gram26_run8_eq : (box17503_1_gram26_run0.bind (run row17503Orientation.signs 3 0xa2102187a087)) = box17503_1_gram26_run8 := by decide +kernel

private theorem box17503_1_gram26_run : box17503_1_gram24_right.bind (run row17503Orientation.signs 11 0xa2102187a08782a5a28571837083a07387a182a1a381) = box17503_1_gram26_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa2102187a08782a5a28571837083a07387a182a1a381 box17503_1_gram26_run0_eq (box17503_1_gram26_run8_eq)

def box17503_1_gram26 : Tree 11 := .close 11 0xa2102187a08782a5a28571837083a07387a182a1a381
private theorem box17503_1_gram26_checked : box17503_1_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram26_run (by decide +kernel)

def box17503_1_gram24 : Tree 11 := .split 4 0xa341438184a1a041 8 10 (-169159435637610) box17503_1_gram25 box17503_1_gram26
private theorem box17503_1_gram24_checked : box17503_1_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram24_run box17503_1_gram24_left_eq box17503_1_gram24_right_eq box17503_1_gram25_checked box17503_1_gram26_checked

private def box17503_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram23_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041))).map Grid.toRows)
private def box17503_1_gram27_run0 : Option (Grid 11) := box17503_1_gram27_run0Rows.map Grid.ofRows
private theorem box17503_1_gram27_run0_eq : (box17503_1_gram23_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041)) = box17503_1_gram27_run0 := by decide +kernel

private theorem box17503_1_gram27_run : box17503_1_gram23_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041) = box17503_1_gram27_run0 :=
  box17503_1_gram27_run0_eq

private def box17503_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram27_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram27_left : Option (Grid 11) := box17503_1_gram27_leftRows.map Grid.ofRows
private theorem box17503_1_gram27_left_eq : splitChild? row17503Orientation.signs box17503_1_gram27_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram27_left := by decide +kernel

private def box17503_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram27_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram27_right : Option (Grid 11) := box17503_1_gram27_rightRows.map Grid.ofRows
private theorem box17503_1_gram27_right_eq : splitChild? row17503Orientation.signs box17503_1_gram27_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram27_right := by decide +kernel

private def box17503_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram27_left.bind (run row17503Orientation.signs 6 0x9052927697a1a984918484a1))).map Grid.toRows)
private def box17503_1_gram28_run0 : Option (Grid 11) := box17503_1_gram28_run0Rows.map Grid.ofRows
private theorem box17503_1_gram28_run0_eq : (box17503_1_gram27_left.bind (run row17503Orientation.signs 6 0x9052927697a1a984918484a1)) = box17503_1_gram28_run0 := by decide +kernel

private theorem box17503_1_gram28_run : box17503_1_gram27_left.bind (run row17503Orientation.signs 6 0x9052927697a1a984918484a1) = box17503_1_gram28_run0 :=
  box17503_1_gram28_run0_eq

private def box17503_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram28_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram28_left : Option (Grid 11) := box17503_1_gram28_leftRows.map Grid.ofRows
private theorem box17503_1_gram28_left_eq : splitChild? row17503Orientation.signs box17503_1_gram28_run0 0 0 1 8 (119903842321146) false = box17503_1_gram28_left := by decide +kernel

private def box17503_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram28_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram28_right : Option (Grid 11) := box17503_1_gram28_rightRows.map Grid.ofRows
private theorem box17503_1_gram28_right_eq : splitChild? row17503Orientation.signs box17503_1_gram28_run0 0 0 1 8 (119903842321146) true = box17503_1_gram28_right := by decide +kernel

private def box17503_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram28_left.bind (run row17503Orientation.signs 5 0x2187729687a192a12180))).map Grid.toRows)
private def box17503_1_gram29_run0 : Option (Grid 11) := box17503_1_gram29_run0Rows.map Grid.ofRows
private theorem box17503_1_gram29_run0_eq : (box17503_1_gram28_left.bind (run row17503Orientation.signs 5 0x2187729687a192a12180)) = box17503_1_gram29_run0 := by decide +kernel

private theorem box17503_1_gram29_run : box17503_1_gram28_left.bind (run row17503Orientation.signs 5 0x2187729687a192a12180) = box17503_1_gram29_run0 :=
  box17503_1_gram29_run0_eq

def box17503_1_gram29 : Tree 11 := .close 5 0x2187729687a192a12180
private theorem box17503_1_gram29_checked : box17503_1_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram29_run (by decide +kernel)

private def box17503_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram28_right.bind (run row17503Orientation.signs 8 0x90a4a09490a2a052905292a190a1a2914031a921a98021802130321021a950a892769184908397a184a1a98193814381a0818031))).map Grid.toRows)
private def box17503_1_gram30_run0 : Option (Grid 11) := box17503_1_gram30_run0Rows.map Grid.ofRows
private theorem box17503_1_gram30_run0_eq : (box17503_1_gram28_right.bind (run row17503Orientation.signs 8 0x90a4a09490a2a052905292a190a1a2914031a921a98021802130321021a950a892769184908397a184a1a98193814381a0818031)) = box17503_1_gram30_run0 := by decide +kernel

private def box17503_1_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram30_run0.bind (run row17503Orientation.signs 8 0x90a4a09490a2a052905292a190a1a2914031a921a98021802130321021a950a892769184))).map Grid.toRows)
private def box17503_1_gram30_run8 : Option (Grid 11) := box17503_1_gram30_run8Rows.map Grid.ofRows
private theorem box17503_1_gram30_run8_eq : (box17503_1_gram30_run0.bind (run row17503Orientation.signs 8 0x90a4a09490a2a052905292a190a1a2914031a921a98021802130321021a950a892769184)) = box17503_1_gram30_run8 := by decide +kernel

private def box17503_1_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram30_run8.bind (run row17503Orientation.signs 8 0x90a4a09490a2a052905292a190a1a2914031a921))).map Grid.toRows)
private def box17503_1_gram30_run16 : Option (Grid 11) := box17503_1_gram30_run16Rows.map Grid.ofRows
private theorem box17503_1_gram30_run16_eq : (box17503_1_gram30_run8.bind (run row17503Orientation.signs 8 0x90a4a09490a2a052905292a190a1a2914031a921)) = box17503_1_gram30_run16 := by decide +kernel

private def box17503_1_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram30_run16.bind (run row17503Orientation.signs 2 0x90a4a094))).map Grid.toRows)
private def box17503_1_gram30_run24 : Option (Grid 11) := box17503_1_gram30_run24Rows.map Grid.ofRows
private theorem box17503_1_gram30_run24_eq : (box17503_1_gram30_run16.bind (run row17503Orientation.signs 2 0x90a4a094)) = box17503_1_gram30_run24 := by decide +kernel

private theorem box17503_1_gram30_run : box17503_1_gram28_right.bind (run row17503Orientation.signs 26 0x90a4a09490a2a052905292a190a1a2914031a921a98021802130321021a950a892769184908397a184a1a98193814381a0818031) = box17503_1_gram30_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90a4a09490a2a052905292a190a1a2914031a921a98021802130321021a950a892769184908397a184a1a98193814381a0818031 box17503_1_gram30_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90a4a09490a2a052905292a190a1a2914031a921a98021802130321021a950a892769184 box17503_1_gram30_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90a4a09490a2a052905292a190a1a2914031a921 box17503_1_gram30_run16_eq (box17503_1_gram30_run24_eq)))

def box17503_1_gram30 : Tree 11 := .close 26 0x90a4a09490a2a052905292a190a1a2914031a921a98021802130321021a950a892769184908397a184a1a98193814381a0818031
private theorem box17503_1_gram30_checked : box17503_1_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram30_run (by decide +kernel)

def box17503_1_gram28 : Tree 11 := .split 6 0x9052927697a1a984918484a1 1 8 (119903842321146) box17503_1_gram29 box17503_1_gram30
private theorem box17503_1_gram28_checked : box17503_1_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram28_run box17503_1_gram28_left_eq box17503_1_gram28_right_eq box17503_1_gram29_checked box17503_1_gram30_checked

private def box17503_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram27_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_1_gram31_run0 : Option (Grid 11) := box17503_1_gram31_run0Rows.map Grid.ofRows
private theorem box17503_1_gram31_run0_eq : (box17503_1_gram27_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_1_gram31_run0 := by decide +kernel

private theorem box17503_1_gram31_run : box17503_1_gram27_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_1_gram31_run0 :=
  box17503_1_gram31_run0_eq

private def box17503_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram31_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram31_left : Option (Grid 11) := box17503_1_gram31_leftRows.map Grid.ofRows
private theorem box17503_1_gram31_left_eq : splitChild? row17503Orientation.signs box17503_1_gram31_run0 0 0 1 8 (119903842321146) false = box17503_1_gram31_left := by decide +kernel

private def box17503_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram31_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram31_right : Option (Grid 11) := box17503_1_gram31_rightRows.map Grid.ofRows
private theorem box17503_1_gram31_right_eq : splitChild? row17503Orientation.signs box17503_1_gram31_run0 0 0 1 8 (119903842321146) true = box17503_1_gram31_right := by decide +kernel

private def box17503_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram31_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_1_gram32_run0 : Option (Grid 11) := box17503_1_gram32_run0Rows.map Grid.ofRows
private theorem box17503_1_gram32_run0_eq : (box17503_1_gram31_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_1_gram32_run0 := by decide +kernel

private theorem box17503_1_gram32_run : box17503_1_gram31_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_1_gram32_run0 :=
  box17503_1_gram32_run0_eq

def box17503_1_gram32 : Tree 11 := .close 2 0x817387a1
private theorem box17503_1_gram32_checked : box17503_1_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram32_run (by decide +kernel)

private def box17503_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram31_right.bind (run row17503Orientation.signs 8 0x9276728592a197818271a251a9802180215050a85187a07387a175a170a1708175a851a887a3518350a2a381a0818031))).map Grid.toRows)
private def box17503_1_gram33_run0 : Option (Grid 11) := box17503_1_gram33_run0Rows.map Grid.ofRows
private theorem box17503_1_gram33_run0_eq : (box17503_1_gram31_right.bind (run row17503Orientation.signs 8 0x9276728592a197818271a251a9802180215050a85187a07387a175a170a1708175a851a887a3518350a2a381a0818031)) = box17503_1_gram33_run0 := by decide +kernel

private def box17503_1_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram33_run0.bind (run row17503Orientation.signs 8 0x9276728592a197818271a251a9802180215050a85187a07387a175a170a17081))).map Grid.toRows)
private def box17503_1_gram33_run8 : Option (Grid 11) := box17503_1_gram33_run8Rows.map Grid.ofRows
private theorem box17503_1_gram33_run8_eq : (box17503_1_gram33_run0.bind (run row17503Orientation.signs 8 0x9276728592a197818271a251a9802180215050a85187a07387a175a170a17081)) = box17503_1_gram33_run8 := by decide +kernel

private def box17503_1_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram33_run8.bind (run row17503Orientation.signs 8 0x9276728592a197818271a251a9802180))).map Grid.toRows)
private def box17503_1_gram33_run16 : Option (Grid 11) := box17503_1_gram33_run16Rows.map Grid.ofRows
private theorem box17503_1_gram33_run16_eq : (box17503_1_gram33_run8.bind (run row17503Orientation.signs 8 0x9276728592a197818271a251a9802180)) = box17503_1_gram33_run16 := by decide +kernel

private theorem box17503_1_gram33_run : box17503_1_gram31_right.bind (run row17503Orientation.signs 24 0x9276728592a197818271a251a9802180215050a85187a07387a175a170a1708175a851a887a3518350a2a381a0818031) = box17503_1_gram33_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9276728592a197818271a251a9802180215050a85187a07387a175a170a1708175a851a887a3518350a2a381a0818031 box17503_1_gram33_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9276728592a197818271a251a9802180215050a85187a07387a175a170a17081 box17503_1_gram33_run8_eq (box17503_1_gram33_run16_eq))

def box17503_1_gram33 : Tree 11 := .close 24 0x9276728592a197818271a251a9802180215050a85187a07387a175a170a1708175a851a887a3518350a2a381a0818031
private theorem box17503_1_gram33_checked : box17503_1_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram31_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram33_run (by decide +kernel)

def box17503_1_gram31 : Tree 11 := .split 1 0x53a8 1 8 (119903842321146) box17503_1_gram32 box17503_1_gram33
private theorem box17503_1_gram31_checked : box17503_1_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram31_run box17503_1_gram31_left_eq box17503_1_gram31_right_eq box17503_1_gram32_checked box17503_1_gram33_checked

def box17503_1_gram27 : Tree 11 := .split 5 0xa341438184a172a1a041 8 10 (-169159435637610) box17503_1_gram28 box17503_1_gram31
private theorem box17503_1_gram27_checked : box17503_1_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram27_run box17503_1_gram27_left_eq box17503_1_gram27_right_eq box17503_1_gram28_checked box17503_1_gram31_checked

def box17503_1_gram23 : Tree 11 := .split 2 0x40818031 1 10 (13651265089218) box17503_1_gram24 box17503_1_gram27
private theorem box17503_1_gram23_checked : box17503_1_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram23_run box17503_1_gram23_left_eq box17503_1_gram23_right_eq box17503_1_gram24_checked box17503_1_gram27_checked

private def box17503_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram22_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_1_gram34_run0 : Option (Grid 11) := box17503_1_gram34_run0Rows.map Grid.ofRows
private theorem box17503_1_gram34_run0_eq : (box17503_1_gram22_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_1_gram34_run0 := by decide +kernel

private theorem box17503_1_gram34_run : box17503_1_gram22_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_1_gram34_run0 :=
  box17503_1_gram34_run0_eq

private def box17503_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram34_run0 0 0 1 10 (13651265089218) false).map Grid.toRows)
private def box17503_1_gram34_left : Option (Grid 11) := box17503_1_gram34_leftRows.map Grid.ofRows
private theorem box17503_1_gram34_left_eq : splitChild? row17503Orientation.signs box17503_1_gram34_run0 0 0 1 10 (13651265089218) false = box17503_1_gram34_left := by decide +kernel

private def box17503_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram34_run0 0 0 1 10 (13651265089218) true).map Grid.toRows)
private def box17503_1_gram34_right : Option (Grid 11) := box17503_1_gram34_rightRows.map Grid.ofRows
private theorem box17503_1_gram34_right_eq : splitChild? row17503Orientation.signs box17503_1_gram34_run0 0 0 1 10 (13651265089218) true = box17503_1_gram34_right := by decide +kernel

private def box17503_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram34_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_1_gram35_run0 : Option (Grid 11) := box17503_1_gram35_run0Rows.map Grid.ofRows
private theorem box17503_1_gram35_run0_eq : (box17503_1_gram34_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_1_gram35_run0 := by decide +kernel

private theorem box17503_1_gram35_run : box17503_1_gram34_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_1_gram35_run0 :=
  box17503_1_gram35_run0_eq

private def box17503_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram35_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram35_left : Option (Grid 11) := box17503_1_gram35_leftRows.map Grid.ofRows
private theorem box17503_1_gram35_left_eq : splitChild? row17503Orientation.signs box17503_1_gram35_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram35_left := by decide +kernel

private def box17503_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram35_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram35_right : Option (Grid 11) := box17503_1_gram35_rightRows.map Grid.ofRows
private theorem box17503_1_gram35_right_eq : splitChild? row17503Orientation.signs box17503_1_gram35_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram35_right := by decide +kernel

private def box17503_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram35_left.bind (run row17503Orientation.signs 8 0x312021a932a882a5a2858231a3212130321021a9927697a1a98484a1))).map Grid.toRows)
private def box17503_1_gram36_run0 : Option (Grid 11) := box17503_1_gram36_run0Rows.map Grid.ofRows
private theorem box17503_1_gram36_run0_eq : (box17503_1_gram35_left.bind (run row17503Orientation.signs 8 0x312021a932a882a5a2858231a3212130321021a9927697a1a98484a1)) = box17503_1_gram36_run0 := by decide +kernel

private def box17503_1_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram36_run0.bind (run row17503Orientation.signs 6 0x312021a932a882a5a2858231))).map Grid.toRows)
private def box17503_1_gram36_run8 : Option (Grid 11) := box17503_1_gram36_run8Rows.map Grid.ofRows
private theorem box17503_1_gram36_run8_eq : (box17503_1_gram36_run0.bind (run row17503Orientation.signs 6 0x312021a932a882a5a2858231)) = box17503_1_gram36_run8 := by decide +kernel

private theorem box17503_1_gram36_run : box17503_1_gram35_left.bind (run row17503Orientation.signs 14 0x312021a932a882a5a2858231a3212130321021a9927697a1a98484a1) = box17503_1_gram36_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312021a932a882a5a2858231a3212130321021a9927697a1a98484a1 box17503_1_gram36_run0_eq (box17503_1_gram36_run8_eq)

def box17503_1_gram36 : Tree 11 := .close 14 0x312021a932a882a5a2858231a3212130321021a9927697a1a98484a1
private theorem box17503_1_gram36_checked : box17503_1_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram36_run (by decide +kernel)

private def box17503_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram35_right.bind (run row17503Orientation.signs 6 0xa341a0414031438153a884a1))).map Grid.toRows)
private def box17503_1_gram37_run0 : Option (Grid 11) := box17503_1_gram37_run0Rows.map Grid.ofRows
private theorem box17503_1_gram37_run0_eq : (box17503_1_gram35_right.bind (run row17503Orientation.signs 6 0xa341a0414031438153a884a1)) = box17503_1_gram37_run0 := by decide +kernel

private theorem box17503_1_gram37_run : box17503_1_gram35_right.bind (run row17503Orientation.signs 6 0xa341a0414031438153a884a1) = box17503_1_gram37_run0 :=
  box17503_1_gram37_run0_eq

private def box17503_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram37_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram37_left : Option (Grid 11) := box17503_1_gram37_leftRows.map Grid.ofRows
private theorem box17503_1_gram37_left_eq : splitChild? row17503Orientation.signs box17503_1_gram37_run0 0 0 1 8 (170019590148610) false = box17503_1_gram37_left := by decide +kernel

private def box17503_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram37_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram37_right : Option (Grid 11) := box17503_1_gram37_rightRows.map Grid.ofRows
private theorem box17503_1_gram37_right_eq : splitChild? row17503Orientation.signs box17503_1_gram37_run0 0 0 1 8 (170019590148610) true = box17503_1_gram37_right := by decide +kernel

private def box17503_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram37_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a05187a087a2857083a07387a175a182a17081a25151a8a984918487a35183a3818031))).map Grid.toRows)
private def box17503_1_gram38_run0 : Option (Grid 11) := box17503_1_gram38_run0Rows.map Grid.ofRows
private theorem box17503_1_gram38_run0_eq : (box17503_1_gram37_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a05187a087a2857083a07387a175a182a17081a25151a8a984918487a35183a3818031)) = box17503_1_gram38_run0 := by decide +kernel

private def box17503_1_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram38_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a05187a087a2857083a07387a175a182a17081))).map Grid.toRows)
private def box17503_1_gram38_run8 : Option (Grid 11) := box17503_1_gram38_run8Rows.map Grid.ofRows
private theorem box17503_1_gram38_run8_eq : (box17503_1_gram38_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a05187a087a2857083a07387a175a182a17081)) = box17503_1_gram38_run8 := by decide +kernel

private def box17503_1_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram38_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a05187))).map Grid.toRows)
private def box17503_1_gram38_run16 : Option (Grid 11) := box17503_1_gram38_run16Rows.map Grid.ofRows
private theorem box17503_1_gram38_run16_eq : (box17503_1_gram38_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a05187)) = box17503_1_gram38_run16 := by decide +kernel

private theorem box17503_1_gram38_run : box17503_1_gram37_left.bind (run row17503Orientation.signs 24 0x9276976292a172a19781a25121a05187a087a2857083a07387a175a182a17081a25151a8a984918487a35183a3818031) = box17503_1_gram38_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9276976292a172a19781a25121a05187a087a2857083a07387a175a182a17081a25151a8a984918487a35183a3818031 box17503_1_gram38_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9276976292a172a19781a25121a05187a087a2857083a07387a175a182a17081 box17503_1_gram38_run8_eq (box17503_1_gram38_run16_eq))

def box17503_1_gram38 : Tree 11 := .close 24 0x9276976292a172a19781a25121a05187a087a2857083a07387a175a182a17081a25151a8a984918487a35183a3818031
private theorem box17503_1_gram38_checked : box17503_1_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram38_run (by decide +kernel)

private def box17503_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram37_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a3a08372a1a25121a0a31051a8a07397a175a170a1a0414031512051a850a8a984a07384a170a1a3814381a08184318031))).map Grid.toRows)
private def box17503_1_gram39_run0 : Option (Grid 11) := box17503_1_gram39_run0Rows.map Grid.ofRows
private theorem box17503_1_gram39_run0_eq : (box17503_1_gram37_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a3a08372a1a25121a0a31051a8a07397a175a170a1a0414031512051a850a8a984a07384a170a1a3814381a08184318031)) = box17503_1_gram39_run0 := by decide +kernel

private def box17503_1_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram39_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a3a08372a1a25121a0a31051a8a07397a175a170a1a0414031512051a850a8a984))).map Grid.toRows)
private def box17503_1_gram39_run8 : Option (Grid 11) := box17503_1_gram39_run8Rows.map Grid.ofRows
private theorem box17503_1_gram39_run8_eq : (box17503_1_gram39_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a3a08372a1a25121a0a31051a8a07397a175a170a1a0414031512051a850a8a984)) = box17503_1_gram39_run8 := by decide +kernel

private def box17503_1_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram39_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a3a08372a1a25121a0a31051a8a07397a1))).map Grid.toRows)
private def box17503_1_gram39_run16 : Option (Grid 11) := box17503_1_gram39_run16Rows.map Grid.ofRows
private theorem box17503_1_gram39_run16_eq : (box17503_1_gram39_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a3a08372a1a25121a0a31051a8a07397a1)) = box17503_1_gram39_run16 := by decide +kernel

private def box17503_1_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram39_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a3))).map Grid.toRows)
private def box17503_1_gram39_run24 : Option (Grid 11) := box17503_1_gram39_run24Rows.map Grid.ofRows
private theorem box17503_1_gram39_run24_eq : (box17503_1_gram39_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a3)) = box17503_1_gram39_run24 := by decide +kernel

private theorem box17503_1_gram39_run : box17503_1_gram37_right.bind (run row17503Orientation.signs 32 0xa52121a05120a21021a95187927687a3a08372a1a25121a0a31051a8a07397a175a170a1a0414031512051a850a8a984a07384a170a1a3814381a08184318031) = box17503_1_gram39_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa52121a05120a21021a95187927687a3a08372a1a25121a0a31051a8a07397a175a170a1a0414031512051a850a8a984a07384a170a1a3814381a08184318031 box17503_1_gram39_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa52121a05120a21021a95187927687a3a08372a1a25121a0a31051a8a07397a175a170a1a0414031512051a850a8a984 box17503_1_gram39_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa52121a05120a21021a95187927687a3a08372a1a25121a0a31051a8a07397a1 box17503_1_gram39_run16_eq (box17503_1_gram39_run24_eq)))

def box17503_1_gram39 : Tree 11 := .close 32 0xa52121a05120a21021a95187927687a3a08372a1a25121a0a31051a8a07397a175a170a1a0414031512051a850a8a984a07384a170a1a3814381a08184318031
private theorem box17503_1_gram39_checked : box17503_1_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram39_run (by decide +kernel)

def box17503_1_gram37 : Tree 11 := .split 6 0xa341a0414031438153a884a1 1 8 (170019590148610) box17503_1_gram38 box17503_1_gram39
private theorem box17503_1_gram37_checked : box17503_1_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram35_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram37_run box17503_1_gram37_left_eq box17503_1_gram37_right_eq box17503_1_gram38_checked box17503_1_gram39_checked

def box17503_1_gram35 : Tree 11 := .split 1 0x72a1 8 10 (-169159435637610) box17503_1_gram36 box17503_1_gram37
private theorem box17503_1_gram35_checked : box17503_1_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram35_run box17503_1_gram35_left_eq box17503_1_gram35_right_eq box17503_1_gram36_checked box17503_1_gram37_checked

private def box17503_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram34_right.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_1_gram40_run0 : Option (Grid 11) := box17503_1_gram40_run0Rows.map Grid.ofRows
private theorem box17503_1_gram40_run0_eq : (box17503_1_gram34_right.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_1_gram40_run0 := by decide +kernel

private theorem box17503_1_gram40_run : box17503_1_gram34_right.bind (run row17503Orientation.signs 1 0x72a1) = box17503_1_gram40_run0 :=
  box17503_1_gram40_run0_eq

private def box17503_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram40_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram40_left : Option (Grid 11) := box17503_1_gram40_leftRows.map Grid.ofRows
private theorem box17503_1_gram40_left_eq : splitChild? row17503Orientation.signs box17503_1_gram40_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram40_left := by decide +kernel

private def box17503_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram40_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram40_right : Option (Grid 11) := box17503_1_gram40_rightRows.map Grid.ofRows
private theorem box17503_1_gram40_right_eq : splitChild? row17503Orientation.signs box17503_1_gram40_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram40_right := by decide +kernel

private def box17503_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram40_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1))).map Grid.toRows)
private def box17503_1_gram41_run0 : Option (Grid 11) := box17503_1_gram41_run0Rows.map Grid.ofRows
private theorem box17503_1_gram41_run0_eq : (box17503_1_gram40_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1)) = box17503_1_gram41_run0 := by decide +kernel

private theorem box17503_1_gram41_run : box17503_1_gram40_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1) = box17503_1_gram41_run0 :=
  box17503_1_gram41_run0_eq

private def box17503_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram41_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram41_left : Option (Grid 11) := box17503_1_gram41_leftRows.map Grid.ofRows
private theorem box17503_1_gram41_left_eq : splitChild? row17503Orientation.signs box17503_1_gram41_run0 0 0 1 8 (170019590148610) false = box17503_1_gram41_left := by decide +kernel

private def box17503_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram41_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram41_right : Option (Grid 11) := box17503_1_gram41_rightRows.map Grid.ofRows
private theorem box17503_1_gram41_right_eq : splitChild? row17503Orientation.signs box17503_1_gram41_run0 0 0 1 8 (170019590148610) true = box17503_1_gram41_right := by decide +kernel

private def box17503_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram41_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a99276a98497a184a1a981))).map Grid.toRows)
private def box17503_1_gram42_run0 : Option (Grid 11) := box17503_1_gram42_run0Rows.map Grid.ofRows
private theorem box17503_1_gram42_run0_eq : (box17503_1_gram41_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a99276a98497a184a1a981)) = box17503_1_gram42_run0 := by decide +kernel

private def box17503_1_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram42_run0.bind (run row17503Orientation.signs 5 0x21a77296a28592a18231))).map Grid.toRows)
private def box17503_1_gram42_run8 : Option (Grid 11) := box17503_1_gram42_run8Rows.map Grid.ofRows
private theorem box17503_1_gram42_run8_eq : (box17503_1_gram42_run0.bind (run row17503Orientation.signs 5 0x21a77296a28592a18231)) = box17503_1_gram42_run8 := by decide +kernel

private theorem box17503_1_gram42_run : box17503_1_gram41_left.bind (run row17503Orientation.signs 13 0x21a77296a28592a182312130321021a99276a98497a184a1a981) = box17503_1_gram42_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a77296a28592a182312130321021a99276a98497a184a1a981 box17503_1_gram42_run0_eq (box17503_1_gram42_run8_eq)

def box17503_1_gram42 : Tree 11 := .close 13 0x21a77296a28592a182312130321021a99276a98497a184a1a981
private theorem box17503_1_gram42_checked : box17503_1_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram42_run (by decide +kernel)

private def box17503_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram41_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a951a850a89276a98497a184a1a981a0818431))).map Grid.toRows)
private def box17503_1_gram43_run0 : Option (Grid 11) := box17503_1_gram43_run0Rows.map Grid.ofRows
private theorem box17503_1_gram43_run0_eq : (box17503_1_gram41_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a951a850a89276a98497a184a1a981a0818431)) = box17503_1_gram43_run0 := by decide +kernel

private def box17503_1_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram43_run0.bind (run row17503Orientation.signs 7 0xa52121305120a210321021a951a8))).map Grid.toRows)
private def box17503_1_gram43_run8 : Option (Grid 11) := box17503_1_gram43_run8Rows.map Grid.ofRows
private theorem box17503_1_gram43_run8_eq : (box17503_1_gram43_run0.bind (run row17503Orientation.signs 7 0xa52121305120a210321021a951a8)) = box17503_1_gram43_run8 := by decide +kernel

private theorem box17503_1_gram43_run : box17503_1_gram41_right.bind (run row17503Orientation.signs 15 0xa52121305120a210321021a951a850a89276a98497a184a1a981a0818431) = box17503_1_gram43_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa52121305120a210321021a951a850a89276a98497a184a1a981a0818431 box17503_1_gram43_run0_eq (box17503_1_gram43_run8_eq)

def box17503_1_gram43 : Tree 11 := .close 15 0xa52121305120a210321021a951a850a89276a98497a184a1a981a0818431
private theorem box17503_1_gram43_checked : box17503_1_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram43_run (by decide +kernel)

def box17503_1_gram41 : Tree 11 := .split 5 0xa04140314381918484a1 1 8 (170019590148610) box17503_1_gram42 box17503_1_gram43
private theorem box17503_1_gram41_checked : box17503_1_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram41_run box17503_1_gram41_left_eq box17503_1_gram41_right_eq box17503_1_gram42_checked box17503_1_gram43_checked

private def box17503_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram40_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_1_gram44_run0 : Option (Grid 11) := box17503_1_gram44_run0Rows.map Grid.ofRows
private theorem box17503_1_gram44_run0_eq : (box17503_1_gram40_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_1_gram44_run0 := by decide +kernel

private theorem box17503_1_gram44_run : box17503_1_gram40_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_1_gram44_run0 :=
  box17503_1_gram44_run0_eq

private def box17503_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram44_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram44_left : Option (Grid 11) := box17503_1_gram44_leftRows.map Grid.ofRows
private theorem box17503_1_gram44_left_eq : splitChild? row17503Orientation.signs box17503_1_gram44_run0 0 0 1 8 (170019590148610) false = box17503_1_gram44_left := by decide +kernel

private def box17503_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram44_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram44_right : Option (Grid 11) := box17503_1_gram44_rightRows.map Grid.ofRows
private theorem box17503_1_gram44_right_eq : splitChild? row17503Orientation.signs box17503_1_gram44_run0 0 0 1 8 (170019590148610) true = box17503_1_gram44_right := by decide +kernel

private def box17503_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram44_left.bind (run row17503Orientation.signs 8 0x75a15183403153a887a3a381a34143818031))).map Grid.toRows)
private def box17503_1_gram45_run0 : Option (Grid 11) := box17503_1_gram45_run0Rows.map Grid.ofRows
private theorem box17503_1_gram45_run0_eq : (box17503_1_gram44_left.bind (run row17503Orientation.signs 8 0x75a15183403153a887a3a381a34143818031)) = box17503_1_gram45_run0 := by decide +kernel

private def box17503_1_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram45_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_1_gram45_run8 : Option (Grid 11) := box17503_1_gram45_run8Rows.map Grid.ofRows
private theorem box17503_1_gram45_run8_eq : (box17503_1_gram45_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_1_gram45_run8 := by decide +kernel

private theorem box17503_1_gram45_run : box17503_1_gram44_left.bind (run row17503Orientation.signs 9 0x75a15183403153a887a3a381a34143818031) = box17503_1_gram45_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a15183403153a887a3a381a34143818031 box17503_1_gram45_run0_eq (box17503_1_gram45_run8_eq)

private def box17503_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram45_run8 0 0 1 10 (26610279301584) false).map Grid.toRows)
private def box17503_1_gram45_left : Option (Grid 11) := box17503_1_gram45_leftRows.map Grid.ofRows
private theorem box17503_1_gram45_left_eq : splitChild? row17503Orientation.signs box17503_1_gram45_run8 0 0 1 10 (26610279301584) false = box17503_1_gram45_left := by decide +kernel

private def box17503_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram45_run8 0 0 1 10 (26610279301584) true).map Grid.toRows)
private def box17503_1_gram45_right : Option (Grid 11) := box17503_1_gram45_rightRows.map Grid.ofRows
private theorem box17503_1_gram45_right_eq : splitChild? row17503Orientation.signs box17503_1_gram45_run8 0 0 1 10 (26610279301584) true = box17503_1_gram45_right := by decide +kernel

private def box17503_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram45_left.bind (run row17503Orientation.signs 8 0xa21021a72187729682a597a192a19781a25121a051879184a07387a175a184a170a1a981a381a081a041))).map Grid.toRows)
private def box17503_1_gram46_run0 : Option (Grid 11) := box17503_1_gram46_run0Rows.map Grid.ofRows
private theorem box17503_1_gram46_run0_eq : (box17503_1_gram45_left.bind (run row17503Orientation.signs 8 0xa21021a72187729682a597a192a19781a25121a051879184a07387a175a184a170a1a981a381a081a041)) = box17503_1_gram46_run0 := by decide +kernel

private def box17503_1_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram46_run0.bind (run row17503Orientation.signs 8 0xa21021a72187729682a597a192a19781a25121a051879184a073))).map Grid.toRows)
private def box17503_1_gram46_run8 : Option (Grid 11) := box17503_1_gram46_run8Rows.map Grid.ofRows
private theorem box17503_1_gram46_run8_eq : (box17503_1_gram46_run0.bind (run row17503Orientation.signs 8 0xa21021a72187729682a597a192a19781a25121a051879184a073)) = box17503_1_gram46_run8 := by decide +kernel

private def box17503_1_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram46_run8.bind (run row17503Orientation.signs 5 0xa21021a72187729682a5))).map Grid.toRows)
private def box17503_1_gram46_run16 : Option (Grid 11) := box17503_1_gram46_run16Rows.map Grid.ofRows
private theorem box17503_1_gram46_run16_eq : (box17503_1_gram46_run8.bind (run row17503Orientation.signs 5 0xa21021a72187729682a5)) = box17503_1_gram46_run16 := by decide +kernel

private theorem box17503_1_gram46_run : box17503_1_gram45_left.bind (run row17503Orientation.signs 21 0xa21021a72187729682a597a192a19781a25121a051879184a07387a175a184a170a1a981a381a081a041) = box17503_1_gram46_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a72187729682a597a192a19781a25121a051879184a07387a175a184a170a1a981a381a081a041 box17503_1_gram46_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a72187729682a597a192a19781a25121a051879184a073 box17503_1_gram46_run8_eq (box17503_1_gram46_run16_eq))

def box17503_1_gram46 : Tree 11 := .close 21 0xa21021a72187729682a597a192a19781a25121a051879184a07387a175a184a170a1a981a381a081a041
private theorem box17503_1_gram46_checked : box17503_1_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram46_run (by decide +kernel)

private def box17503_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram45_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974a07397a174a172a197817481a25151879184708387a184a1a981a381))).map Grid.toRows)
private def box17503_1_gram47_run0 : Option (Grid 11) := box17503_1_gram47_run0Rows.map Grid.ofRows
private theorem box17503_1_gram47_run0_eq : (box17503_1_gram45_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974a07397a174a172a197817481a25151879184708387a184a1a981a381)) = box17503_1_gram47_run0 := by decide +kernel

private def box17503_1_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram47_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974a07397a174a172a197817481))).map Grid.toRows)
private def box17503_1_gram47_run8 : Option (Grid 11) := box17503_1_gram47_run8Rows.map Grid.ofRows
private theorem box17503_1_gram47_run8_eq : (box17503_1_gram47_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974a07397a174a172a197817481)) = box17503_1_gram47_run8 := by decide +kernel

private def box17503_1_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram47_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_1_gram47_run16 : Option (Grid 11) := box17503_1_gram47_run16Rows.map Grid.ofRows
private theorem box17503_1_gram47_run16_eq : (box17503_1_gram47_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_1_gram47_run16 := by decide +kernel

private theorem box17503_1_gram47_run : box17503_1_gram45_right.bind (run row17503Orientation.signs 18 0xa21021a99276a974a07397a174a172a197817481a25151879184708387a184a1a981a381) = box17503_1_gram47_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a974a07397a174a172a197817481a25151879184708387a184a1a981a381 box17503_1_gram47_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a974a07397a174a172a197817481 box17503_1_gram47_run8_eq (box17503_1_gram47_run16_eq))

def box17503_1_gram47 : Tree 11 := .close 18 0xa21021a99276a974a07397a174a172a197817481a25151879184708387a184a1a981a381
private theorem box17503_1_gram47_checked : box17503_1_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram45_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram47_run (by decide +kernel)

def box17503_1_gram45 : Tree 11 := .split 9 0x75a15183403153a887a3a381a34143818031 1 10 (26610279301584) box17503_1_gram46 box17503_1_gram47
private theorem box17503_1_gram45_checked : box17503_1_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram44_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram45_run box17503_1_gram45_left_eq box17503_1_gram45_right_eq box17503_1_gram46_checked box17503_1_gram47_checked

private def box17503_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram44_right.bind (run row17503Orientation.signs 8 0xa04140314381a984918484a1a08184318031))).map Grid.toRows)
private def box17503_1_gram48_run0 : Option (Grid 11) := box17503_1_gram48_run0Rows.map Grid.ofRows
private theorem box17503_1_gram48_run0_eq : (box17503_1_gram44_right.bind (run row17503Orientation.signs 8 0xa04140314381a984918484a1a08184318031)) = box17503_1_gram48_run0 := by decide +kernel

private def box17503_1_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram48_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_1_gram48_run8 : Option (Grid 11) := box17503_1_gram48_run8Rows.map Grid.ofRows
private theorem box17503_1_gram48_run8_eq : (box17503_1_gram48_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram48_run8 := by decide +kernel

private theorem box17503_1_gram48_run : box17503_1_gram44_right.bind (run row17503Orientation.signs 9 0xa04140314381a984918484a1a08184318031) = box17503_1_gram48_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa04140314381a984918484a1a08184318031 box17503_1_gram48_run0_eq (box17503_1_gram48_run8_eq)

private def box17503_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram48_run8 0 0 1 10 (26610279301584) false).map Grid.toRows)
private def box17503_1_gram48_left : Option (Grid 11) := box17503_1_gram48_leftRows.map Grid.ofRows
private theorem box17503_1_gram48_left_eq : splitChild? row17503Orientation.signs box17503_1_gram48_run8 0 0 1 10 (26610279301584) false = box17503_1_gram48_left := by decide +kernel

private def box17503_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram48_run8 0 0 1 10 (26610279301584) true).map Grid.toRows)
private def box17503_1_gram48_right : Option (Grid 11) := box17503_1_gram48_rightRows.map Grid.ofRows
private theorem box17503_1_gram48_right_eq : splitChild? row17503Orientation.signs box17503_1_gram48_run8 0 0 1 10 (26610279301584) true = box17503_1_gram48_right := by decide +kernel

private def box17503_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram48_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121305120321021a951a850a89276a98497a184a172a1))).map Grid.toRows)
private def box17503_1_gram49_run0 : Option (Grid 11) := box17503_1_gram49_run0Rows.map Grid.ofRows
private theorem box17503_1_gram49_run0_eq : (box17503_1_gram48_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121305120321021a951a850a89276a98497a184a172a1)) = box17503_1_gram49_run0 := by decide +kernel

private def box17503_1_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram49_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231213051203210))).map Grid.toRows)
private def box17503_1_gram49_run8 : Option (Grid 11) := box17503_1_gram49_run8Rows.map Grid.ofRows
private theorem box17503_1_gram49_run8_eq : (box17503_1_gram49_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231213051203210)) = box17503_1_gram49_run8 := by decide +kernel

private def box17503_1_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram49_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_1_gram49_run16 : Option (Grid 11) := box17503_1_gram49_run16Rows.map Grid.ofRows
private theorem box17503_1_gram49_run16_eq : (box17503_1_gram49_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_1_gram49_run16 := by decide +kernel

private theorem box17503_1_gram49_run : box17503_1_gram48_left.bind (run row17503Orientation.signs 17 0x21a77296a28592a1a251823121305120321021a951a850a89276a98497a184a172a1) = box17503_1_gram49_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a1a251823121305120321021a951a850a89276a98497a184a172a1 box17503_1_gram49_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a1a2518231213051203210 box17503_1_gram49_run8_eq (box17503_1_gram49_run16_eq))

def box17503_1_gram49 : Tree 11 := .close 17 0x21a77296a28592a1a251823121305120321021a951a850a89276a98497a184a172a1
private theorem box17503_1_gram49_checked : box17503_1_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram48_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram49_run (by decide +kernel)

private def box17503_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram48_right.bind (run row17503Orientation.signs 8 0x9082907297629052703292a172a1a2518231a98021305120321021a992769084905297a172a190a1a941904121a051a850a89276918497a184a140a1a081))).map Grid.toRows)
private def box17503_1_gram50_run0 : Option (Grid 11) := box17503_1_gram50_run0Rows.map Grid.ofRows
private theorem box17503_1_gram50_run0_eq : (box17503_1_gram48_right.bind (run row17503Orientation.signs 8 0x9082907297629052703292a172a1a2518231a98021305120321021a992769084905297a172a190a1a941904121a051a850a89276918497a184a140a1a081)) = box17503_1_gram50_run0 := by decide +kernel

private def box17503_1_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram50_run0.bind (run row17503Orientation.signs 8 0x9082907297629052703292a172a1a2518231a98021305120321021a992769084905297a172a190a1a941904121a0))).map Grid.toRows)
private def box17503_1_gram50_run8 : Option (Grid 11) := box17503_1_gram50_run8Rows.map Grid.ofRows
private theorem box17503_1_gram50_run8_eq : (box17503_1_gram50_run0.bind (run row17503Orientation.signs 8 0x9082907297629052703292a172a1a2518231a98021305120321021a992769084905297a172a190a1a941904121a0)) = box17503_1_gram50_run8 := by decide +kernel

private def box17503_1_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram50_run8.bind (run row17503Orientation.signs 8 0x9082907297629052703292a172a1a2518231a98021305120321021a99276))).map Grid.toRows)
private def box17503_1_gram50_run16 : Option (Grid 11) := box17503_1_gram50_run16Rows.map Grid.ofRows
private theorem box17503_1_gram50_run16_eq : (box17503_1_gram50_run8.bind (run row17503Orientation.signs 8 0x9082907297629052703292a172a1a2518231a98021305120321021a99276)) = box17503_1_gram50_run16 := by decide +kernel

private def box17503_1_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram50_run16.bind (run row17503Orientation.signs 7 0x9082907297629052703292a172a1))).map Grid.toRows)
private def box17503_1_gram50_run24 : Option (Grid 11) := box17503_1_gram50_run24Rows.map Grid.ofRows
private theorem box17503_1_gram50_run24_eq : (box17503_1_gram50_run16.bind (run row17503Orientation.signs 7 0x9082907297629052703292a172a1)) = box17503_1_gram50_run24 := by decide +kernel

private theorem box17503_1_gram50_run : box17503_1_gram48_right.bind (run row17503Orientation.signs 31 0x9082907297629052703292a172a1a2518231a98021305120321021a992769084905297a172a190a1a941904121a051a850a89276918497a184a140a1a081) = box17503_1_gram50_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9082907297629052703292a172a1a2518231a98021305120321021a992769084905297a172a190a1a941904121a051a850a89276918497a184a140a1a081 box17503_1_gram50_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9082907297629052703292a172a1a2518231a98021305120321021a992769084905297a172a190a1a941904121a0 box17503_1_gram50_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9082907297629052703292a172a1a2518231a98021305120321021a99276 box17503_1_gram50_run16_eq (box17503_1_gram50_run24_eq)))

def box17503_1_gram50 : Tree 11 := .close 31 0x9082907297629052703292a172a1a2518231a98021305120321021a992769084905297a172a190a1a941904121a051a850a89276918497a184a140a1a081
private theorem box17503_1_gram50_checked : box17503_1_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram48_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram50_run (by decide +kernel)

def box17503_1_gram48 : Tree 11 := .split 9 0xa04140314381a984918484a1a08184318031 1 10 (26610279301584) box17503_1_gram49 box17503_1_gram50
private theorem box17503_1_gram48_checked : box17503_1_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram48_run box17503_1_gram48_left_eq box17503_1_gram48_right_eq box17503_1_gram49_checked box17503_1_gram50_checked

def box17503_1_gram44 : Tree 11 := .split 1 0xa285 1 8 (170019590148610) box17503_1_gram45 box17503_1_gram48
private theorem box17503_1_gram44_checked : box17503_1_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram44_run box17503_1_gram44_left_eq box17503_1_gram44_right_eq box17503_1_gram45_checked box17503_1_gram48_checked

def box17503_1_gram40 : Tree 11 := .split 1 0x72a1 8 10 (-169159435637610) box17503_1_gram41 box17503_1_gram44
private theorem box17503_1_gram40_checked : box17503_1_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram40_run box17503_1_gram40_left_eq box17503_1_gram40_right_eq box17503_1_gram41_checked box17503_1_gram44_checked

def box17503_1_gram34 : Tree 11 := .split 1 0x8431 1 10 (13651265089218) box17503_1_gram35 box17503_1_gram40
private theorem box17503_1_gram34_checked : box17503_1_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram34_run box17503_1_gram34_left_eq box17503_1_gram34_right_eq box17503_1_gram35_checked box17503_1_gram40_checked

def box17503_1_gram22 : Tree 11 := .split 9 0xa28582a5a28582a5a28582a5a28582a584a1 1 8 (144961716234878) box17503_1_gram23 box17503_1_gram34
private theorem box17503_1_gram22_checked : box17503_1_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram22_run box17503_1_gram22_left_eq box17503_1_gram22_right_eq box17503_1_gram23_checked box17503_1_gram34_checked

private theorem box17503_1_gram51_run : box17503_1_gram21_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram21_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram21_right

private def box17503_1_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram21_right 0 0 1 8 (144961716234878) false).map Grid.toRows)
private def box17503_1_gram51_left : Option (Grid 11) := box17503_1_gram51_leftRows.map Grid.ofRows
private theorem box17503_1_gram51_left_eq : splitChild? row17503Orientation.signs box17503_1_gram21_right 0 0 1 8 (144961716234878) false = box17503_1_gram51_left := by decide +kernel

private def box17503_1_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram21_right 0 0 1 8 (144961716234878) true).map Grid.toRows)
private def box17503_1_gram51_right : Option (Grid 11) := box17503_1_gram51_rightRows.map Grid.ofRows
private theorem box17503_1_gram51_right_eq : splitChild? row17503Orientation.signs box17503_1_gram21_right 0 0 1 8 (144961716234878) true = box17503_1_gram51_right := by decide +kernel

private def box17503_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram51_left.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_1_gram52_run0 : Option (Grid 11) := box17503_1_gram52_run0Rows.map Grid.ofRows
private theorem box17503_1_gram52_run0_eq : (box17503_1_gram51_left.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_1_gram52_run0 := by decide +kernel

private theorem box17503_1_gram52_run : box17503_1_gram51_left.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_1_gram52_run0 :=
  box17503_1_gram52_run0_eq

private def box17503_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram52_run0 0 0 1 10 (13651265089218) false).map Grid.toRows)
private def box17503_1_gram52_left : Option (Grid 11) := box17503_1_gram52_leftRows.map Grid.ofRows
private theorem box17503_1_gram52_left_eq : splitChild? row17503Orientation.signs box17503_1_gram52_run0 0 0 1 10 (13651265089218) false = box17503_1_gram52_left := by decide +kernel

private def box17503_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram52_run0 0 0 1 10 (13651265089218) true).map Grid.toRows)
private def box17503_1_gram52_right : Option (Grid 11) := box17503_1_gram52_rightRows.map Grid.ofRows
private theorem box17503_1_gram52_right_eq : splitChild? row17503Orientation.signs box17503_1_gram52_run0 0 0 1 10 (13651265089218) true = box17503_1_gram52_right := by decide +kernel

private def box17503_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram52_left.bind (run row17503Orientation.signs 4 0xa87387a1a381a371))).map Grid.toRows)
private def box17503_1_gram53_run0 : Option (Grid 11) := box17503_1_gram53_run0Rows.map Grid.ofRows
private theorem box17503_1_gram53_run0_eq : (box17503_1_gram52_left.bind (run row17503Orientation.signs 4 0xa87387a1a381a371)) = box17503_1_gram53_run0 := by decide +kernel

private theorem box17503_1_gram53_run : box17503_1_gram52_left.bind (run row17503Orientation.signs 4 0xa87387a1a381a371) = box17503_1_gram53_run0 :=
  box17503_1_gram53_run0_eq

def box17503_1_gram53 : Tree 11 := .close 4 0xa87387a1a381a371
private theorem box17503_1_gram53_checked : box17503_1_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram52_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram53_run (by decide +kernel)

private def box17503_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram52_right.bind (run row17503Orientation.signs 8 0x805250a18271a0718031215051a850a8a1875187a08782a57583718351837083817350a287a1a081a8718731803171a881a787a3a381a371a041))).map Grid.toRows)
private def box17503_1_gram54_run0 : Option (Grid 11) := box17503_1_gram54_run0Rows.map Grid.ofRows
private theorem box17503_1_gram54_run0_eq : (box17503_1_gram52_right.bind (run row17503Orientation.signs 8 0x805250a18271a0718031215051a850a8a1875187a08782a57583718351837083817350a287a1a081a8718731803171a881a787a3a381a371a041)) = box17503_1_gram54_run0 := by decide +kernel

private def box17503_1_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram54_run0.bind (run row17503Orientation.signs 8 0x805250a18271a0718031215051a850a8a1875187a08782a57583718351837083817350a287a1a081a871))).map Grid.toRows)
private def box17503_1_gram54_run8 : Option (Grid 11) := box17503_1_gram54_run8Rows.map Grid.ofRows
private theorem box17503_1_gram54_run8_eq : (box17503_1_gram54_run0.bind (run row17503Orientation.signs 8 0x805250a18271a0718031215051a850a8a1875187a08782a57583718351837083817350a287a1a081a871)) = box17503_1_gram54_run8 := by decide +kernel

private def box17503_1_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram54_run8.bind (run row17503Orientation.signs 8 0x805250a18271a0718031215051a850a8a1875187a08782a57583))).map Grid.toRows)
private def box17503_1_gram54_run16 : Option (Grid 11) := box17503_1_gram54_run16Rows.map Grid.ofRows
private theorem box17503_1_gram54_run16_eq : (box17503_1_gram54_run8.bind (run row17503Orientation.signs 8 0x805250a18271a0718031215051a850a8a1875187a08782a57583)) = box17503_1_gram54_run16 := by decide +kernel

private def box17503_1_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram54_run16.bind (run row17503Orientation.signs 5 0x805250a18271a0718031))).map Grid.toRows)
private def box17503_1_gram54_run24 : Option (Grid 11) := box17503_1_gram54_run24Rows.map Grid.ofRows
private theorem box17503_1_gram54_run24_eq : (box17503_1_gram54_run16.bind (run row17503Orientation.signs 5 0x805250a18271a0718031)) = box17503_1_gram54_run24 := by decide +kernel

private theorem box17503_1_gram54_run : box17503_1_gram52_right.bind (run row17503Orientation.signs 29 0x805250a18271a0718031215051a850a8a1875187a08782a57583718351837083817350a287a1a081a8718731803171a881a787a3a381a371a041) = box17503_1_gram54_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x805250a18271a0718031215051a850a8a1875187a08782a57583718351837083817350a287a1a081a8718731803171a881a787a3a381a371a041 box17503_1_gram54_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x805250a18271a0718031215051a850a8a1875187a08782a57583718351837083817350a287a1a081a871 box17503_1_gram54_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x805250a18271a0718031215051a850a8a1875187a08782a57583 box17503_1_gram54_run16_eq (box17503_1_gram54_run24_eq)))

def box17503_1_gram54 : Tree 11 := .close 29 0x805250a18271a0718031215051a850a8a1875187a08782a57583718351837083817350a287a1a081a8718731803171a881a787a3a381a371a041
private theorem box17503_1_gram54_checked : box17503_1_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram52_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram54_run (by decide +kernel)

def box17503_1_gram52 : Tree 11 := .split 2 0x408184a1 1 10 (13651265089218) box17503_1_gram53 box17503_1_gram54
private theorem box17503_1_gram52_checked : box17503_1_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram51_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram52_run box17503_1_gram52_left_eq box17503_1_gram52_right_eq box17503_1_gram53_checked box17503_1_gram54_checked

private def box17503_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram51_right.bind (run row17503Orientation.signs 3 0x918384318031))).map Grid.toRows)
private def box17503_1_gram55_run0 : Option (Grid 11) := box17503_1_gram55_run0Rows.map Grid.ofRows
private theorem box17503_1_gram55_run0_eq : (box17503_1_gram51_right.bind (run row17503Orientation.signs 3 0x918384318031)) = box17503_1_gram55_run0 := by decide +kernel

private theorem box17503_1_gram55_run : box17503_1_gram51_right.bind (run row17503Orientation.signs 3 0x918384318031) = box17503_1_gram55_run0 :=
  box17503_1_gram55_run0_eq

private def box17503_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram55_run0 0 0 1 10 (13651265089218) false).map Grid.toRows)
private def box17503_1_gram55_left : Option (Grid 11) := box17503_1_gram55_leftRows.map Grid.ofRows
private theorem box17503_1_gram55_left_eq : splitChild? row17503Orientation.signs box17503_1_gram55_run0 0 0 1 10 (13651265089218) false = box17503_1_gram55_left := by decide +kernel

private def box17503_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram55_run0 0 0 1 10 (13651265089218) true).map Grid.toRows)
private def box17503_1_gram55_right : Option (Grid 11) := box17503_1_gram55_rightRows.map Grid.ofRows
private theorem box17503_1_gram55_right_eq : splitChild? row17503Orientation.signs box17503_1_gram55_run0 0 0 1 10 (13651265089218) true = box17503_1_gram55_right := by decide +kernel

private def box17503_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram55_left.bind (run row17503Orientation.signs 6 0xa04190414031438184a1a371))).map Grid.toRows)
private def box17503_1_gram56_run0 : Option (Grid 11) := box17503_1_gram56_run0Rows.map Grid.ofRows
private theorem box17503_1_gram56_run0_eq : (box17503_1_gram55_left.bind (run row17503Orientation.signs 6 0xa04190414031438184a1a371)) = box17503_1_gram56_run0 := by decide +kernel

private theorem box17503_1_gram56_run : box17503_1_gram55_left.bind (run row17503Orientation.signs 6 0xa04190414031438184a1a371) = box17503_1_gram56_run0 :=
  box17503_1_gram56_run0_eq

private def box17503_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram56_run0 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram56_left : Option (Grid 11) := box17503_1_gram56_leftRows.map Grid.ofRows
private theorem box17503_1_gram56_left_eq : splitChild? row17503Orientation.signs box17503_1_gram56_run0 0 0 8 10 (-117323378788146) false = box17503_1_gram56_left := by decide +kernel

private def box17503_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram56_run0 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram56_right : Option (Grid 11) := box17503_1_gram56_rightRows.map Grid.ofRows
private theorem box17503_1_gram56_right_eq : splitChild? row17503Orientation.signs box17503_1_gram56_run0 0 0 8 10 (-117323378788146) true = box17503_1_gram56_right := by decide +kernel

private def box17503_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram56_left.bind (run row17503Orientation.signs 8 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a475a140a19781a0414031a980827081a75187a08775835183708387a172a1438153a882a5a285918487a3a07384a1a381))).map Grid.toRows)
private def box17503_1_gram57_run0 : Option (Grid 11) := box17503_1_gram57_run0Rows.map Grid.ofRows
private theorem box17503_1_gram57_run0_eq : (box17503_1_gram56_left.bind (run row17503Orientation.signs 8 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a475a140a19781a0414031a980827081a75187a08775835183708387a172a1438153a882a5a285918487a3a07384a1a381)) = box17503_1_gram57_run0 := by decide +kernel

private def box17503_1_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram57_run0.bind (run row17503Orientation.signs 8 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a475a140a19781a0414031a980827081a75187a08775835183708387a172a14381))).map Grid.toRows)
private def box17503_1_gram57_run8 : Option (Grid 11) := box17503_1_gram57_run8Rows.map Grid.ofRows
private theorem box17503_1_gram57_run8_eq : (box17503_1_gram57_run0.bind (run row17503Orientation.signs 8 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a475a140a19781a0414031a980827081a75187a08775835183708387a172a14381)) = box17503_1_gram57_run8 := by decide +kernel

private def box17503_1_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram57_run8.bind (run row17503Orientation.signs 8 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a475a140a19781a0414031a980827081a7))).map Grid.toRows)
private def box17503_1_gram57_run16 : Option (Grid 11) := box17503_1_gram57_run16Rows.map Grid.ofRows
private theorem box17503_1_gram57_run16_eq : (box17503_1_gram57_run8.bind (run row17503Orientation.signs 8 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a475a140a19781a0414031a980827081a7)) = box17503_1_gram57_run16 := by decide +kernel

private def box17503_1_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram57_run16.bind (run row17503Orientation.signs 8 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a4))).map Grid.toRows)
private def box17503_1_gram57_run24 : Option (Grid 11) := box17503_1_gram57_run24Rows.map Grid.ofRows
private theorem box17503_1_gram57_run24_eq : (box17503_1_gram57_run16.bind (run row17503Orientation.signs 8 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a4)) = box17503_1_gram57_run24 := by decide +kernel

private def box17503_1_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram57_run24.bind (run row17503Orientation.signs 8 0x1073719270929762905292a172a19781a25190414031))).map Grid.toRows)
private def box17503_1_gram57_run32 : Option (Grid 11) := box17503_1_gram57_run32Rows.map Grid.ofRows
private theorem box17503_1_gram57_run32_eq : (box17503_1_gram57_run24.bind (run row17503Orientation.signs 8 0x1073719270929762905292a172a19781a25190414031)) = box17503_1_gram57_run32 := by decide +kernel

private def box17503_1_gram57_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram57_run32.bind (run row17503Orientation.signs 3 0x107371927092))).map Grid.toRows)
private def box17503_1_gram57_run40 : Option (Grid 11) := box17503_1_gram57_run40Rows.map Grid.ofRows
private theorem box17503_1_gram57_run40_eq : (box17503_1_gram57_run32.bind (run row17503Orientation.signs 3 0x107371927092)) = box17503_1_gram57_run40 := by decide +kernel

private theorem box17503_1_gram57_run : box17503_1_gram56_left.bind (run row17503Orientation.signs 43 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a475a140a19781a0414031a980827081a75187a08775835183708387a172a1438153a882a5a285918487a3a07384a1a381) = box17503_1_gram57_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a475a140a19781a0414031a980827081a75187a08775835183708387a172a1438153a882a5a285918487a3a07384a1a381 box17503_1_gram57_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a475a140a19781a0414031a980827081a75187a08775835183708387a172a14381 box17503_1_gram57_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a475a140a19781a0414031a980827081a7 box17503_1_gram57_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a4 box17503_1_gram57_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x1073719270929762905292a172a19781a25190414031 box17503_1_gram57_run32_eq (box17503_1_gram57_run40_eq)))))

def box17503_1_gram57 : Tree 11 := .close 43 0x1073719270929762905292a172a19781a2519041403121a04310518750879276a285728591a475a140a19781a0414031a980827081a75187a08775835183708387a172a1438153a882a5a285918487a3a07384a1a381
private theorem box17503_1_gram57_checked : box17503_1_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram56_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram57_run (by decide +kernel)

private def box17503_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram56_right.bind (run row17503Orientation.signs 8 0xa271a251725121a0a25051a850a8a1875187a08750a287a1a0817081a8718731803175a871a881a787a3a381))).map Grid.toRows)
private def box17503_1_gram58_run0 : Option (Grid 11) := box17503_1_gram58_run0Rows.map Grid.ofRows
private theorem box17503_1_gram58_run0_eq : (box17503_1_gram56_right.bind (run row17503Orientation.signs 8 0xa271a251725121a0a25051a850a8a1875187a08750a287a1a0817081a8718731803175a871a881a787a3a381)) = box17503_1_gram58_run0 := by decide +kernel

private def box17503_1_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram58_run0.bind (run row17503Orientation.signs 8 0xa271a251725121a0a25051a850a8a1875187a08750a287a1a0817081))).map Grid.toRows)
private def box17503_1_gram58_run8 : Option (Grid 11) := box17503_1_gram58_run8Rows.map Grid.ofRows
private theorem box17503_1_gram58_run8_eq : (box17503_1_gram58_run0.bind (run row17503Orientation.signs 8 0xa271a251725121a0a25051a850a8a1875187a08750a287a1a0817081)) = box17503_1_gram58_run8 := by decide +kernel

private def box17503_1_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram58_run8.bind (run row17503Orientation.signs 6 0xa271a251725121a0a25051a8))).map Grid.toRows)
private def box17503_1_gram58_run16 : Option (Grid 11) := box17503_1_gram58_run16Rows.map Grid.ofRows
private theorem box17503_1_gram58_run16_eq : (box17503_1_gram58_run8.bind (run row17503Orientation.signs 6 0xa271a251725121a0a25051a8)) = box17503_1_gram58_run16 := by decide +kernel

private theorem box17503_1_gram58_run : box17503_1_gram56_right.bind (run row17503Orientation.signs 22 0xa271a251725121a0a25051a850a8a1875187a08750a287a1a0817081a8718731803175a871a881a787a3a381) = box17503_1_gram58_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa271a251725121a0a25051a850a8a1875187a08750a287a1a0817081a8718731803175a871a881a787a3a381 box17503_1_gram58_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa271a251725121a0a25051a850a8a1875187a08750a287a1a0817081 box17503_1_gram58_run8_eq (box17503_1_gram58_run16_eq))

def box17503_1_gram58 : Tree 11 := .close 22 0xa271a251725121a0a25051a850a8a1875187a08750a287a1a0817081a8718731803175a871a881a787a3a381
private theorem box17503_1_gram58_checked : box17503_1_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram56_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram58_run (by decide +kernel)

def box17503_1_gram56 : Tree 11 := .split 6 0xa04190414031438184a1a371 8 10 (-117323378788146) box17503_1_gram57 box17503_1_gram58
private theorem box17503_1_gram56_checked : box17503_1_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram55_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram56_run box17503_1_gram56_left_eq box17503_1_gram56_right_eq box17503_1_gram57_checked box17503_1_gram58_checked

private def box17503_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram55_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_1_gram59_run0 : Option (Grid 11) := box17503_1_gram59_run0Rows.map Grid.ofRows
private theorem box17503_1_gram59_run0_eq : (box17503_1_gram55_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_1_gram59_run0 := by decide +kernel

private theorem box17503_1_gram59_run : box17503_1_gram55_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_1_gram59_run0 :=
  box17503_1_gram59_run0_eq

private def box17503_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram59_run0 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram59_left : Option (Grid 11) := box17503_1_gram59_leftRows.map Grid.ofRows
private theorem box17503_1_gram59_left_eq : splitChild? row17503Orientation.signs box17503_1_gram59_run0 0 0 8 10 (-117323378788146) false = box17503_1_gram59_left := by decide +kernel

private def box17503_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram59_run0 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram59_right : Option (Grid 11) := box17503_1_gram59_rightRows.map Grid.ofRows
private theorem box17503_1_gram59_right_eq : splitChild? row17503Orientation.signs box17503_1_gram59_run0 0 0 8 10 (-117323378788146) true = box17503_1_gram59_right := by decide +kernel

private theorem box17503_1_gram60_run : box17503_1_gram59_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram59_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram59_left

private def box17503_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram59_left 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram60_left : Option (Grid 11) := box17503_1_gram60_leftRows.map Grid.ofRows
private theorem box17503_1_gram60_left_eq : splitChild? row17503Orientation.signs box17503_1_gram59_left 0 0 1 8 (170019590148610) false = box17503_1_gram60_left := by decide +kernel

private def box17503_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram59_left 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram60_right : Option (Grid 11) := box17503_1_gram60_rightRows.map Grid.ofRows
private theorem box17503_1_gram60_right_eq : splitChild? row17503Orientation.signs box17503_1_gram59_left 0 0 1 8 (170019590148610) true = box17503_1_gram60_right := by decide +kernel

private def box17503_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram60_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a2515187a0877083a07387a175a8918487a384a1a3818031))).map Grid.toRows)
private def box17503_1_gram61_run0 : Option (Grid 11) := box17503_1_gram61_run0Rows.map Grid.ofRows
private theorem box17503_1_gram61_run0_eq : (box17503_1_gram60_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a2515187a0877083a07387a175a8918487a384a1a3818031)) = box17503_1_gram61_run0 := by decide +kernel

private def box17503_1_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram61_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a2515187a0877083))).map Grid.toRows)
private def box17503_1_gram61_run8 : Option (Grid 11) := box17503_1_gram61_run8Rows.map Grid.ofRows
private theorem box17503_1_gram61_run8_eq : (box17503_1_gram61_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a2515187a0877083)) = box17503_1_gram61_run8 := by decide +kernel

private def box17503_1_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram61_run8.bind (run row17503Orientation.signs 4 0xa21021a99276a974))).map Grid.toRows)
private def box17503_1_gram61_run16 : Option (Grid 11) := box17503_1_gram61_run16Rows.map Grid.ofRows
private theorem box17503_1_gram61_run16_eq : (box17503_1_gram61_run8.bind (run row17503Orientation.signs 4 0xa21021a99276a974)) = box17503_1_gram61_run16 := by decide +kernel

private theorem box17503_1_gram61_run : box17503_1_gram60_left.bind (run row17503Orientation.signs 20 0xa21021a99276a97474a172a197817481a2515187a0877083a07387a175a8918487a384a1a3818031) = box17503_1_gram61_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a97474a172a197817481a2515187a0877083a07387a175a8918487a384a1a3818031 box17503_1_gram61_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a97474a172a197817481a2515187a0877083 box17503_1_gram61_run8_eq (box17503_1_gram61_run16_eq))

def box17503_1_gram61 : Tree 11 := .close 20 0xa21021a99276a97474a172a197817481a2515187a0877083a07387a175a8918487a384a1a3818031
private theorem box17503_1_gram61_checked : box17503_1_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram60_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram61_run (by decide +kernel)

private def box17503_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram60_right.bind (run row17503Orientation.signs 8 0x512050a8a04140314381518384a1a08184318031))).map Grid.toRows)
private def box17503_1_gram62_run0 : Option (Grid 11) := box17503_1_gram62_run0Rows.map Grid.ofRows
private theorem box17503_1_gram62_run0_eq : (box17503_1_gram60_right.bind (run row17503Orientation.signs 8 0x512050a8a04140314381518384a1a08184318031)) = box17503_1_gram62_run0 := by decide +kernel

private def box17503_1_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram62_run0.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_1_gram62_run8 : Option (Grid 11) := box17503_1_gram62_run8Rows.map Grid.ofRows
private theorem box17503_1_gram62_run8_eq : (box17503_1_gram62_run0.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_1_gram62_run8 := by decide +kernel

private theorem box17503_1_gram62_run : box17503_1_gram60_right.bind (run row17503Orientation.signs 10 0x512050a8a04140314381518384a1a08184318031) = box17503_1_gram62_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512050a8a04140314381518384a1a08184318031 box17503_1_gram62_run0_eq (box17503_1_gram62_run8_eq)

private def box17503_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram62_run8 0 0 1 10 (26610279301584) false).map Grid.toRows)
private def box17503_1_gram62_left : Option (Grid 11) := box17503_1_gram62_leftRows.map Grid.ofRows
private theorem box17503_1_gram62_left_eq : splitChild? row17503Orientation.signs box17503_1_gram62_run8 0 0 1 10 (26610279301584) false = box17503_1_gram62_left := by decide +kernel

private def box17503_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram62_run8 0 0 1 10 (26610279301584) true).map Grid.toRows)
private def box17503_1_gram62_right : Option (Grid 11) := box17503_1_gram62_rightRows.map Grid.ofRows
private theorem box17503_1_gram62_right_eq : splitChild? row17503Orientation.signs box17503_1_gram62_run8 0 0 1 10 (26610279301584) true = box17503_1_gram62_right := by decide +kernel

private def box17503_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram62_left.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087708387a175a1a25151a85187a984918487a375a184a1a381))).map Grid.toRows)
private def box17503_1_gram63_run0 : Option (Grid 11) := box17503_1_gram63_run0Rows.map Grid.ofRows
private theorem box17503_1_gram63_run0_eq : (box17503_1_gram62_left.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087708387a175a1a25151a85187a984918487a375a184a1a381)) = box17503_1_gram63_run0 := by decide +kernel

private def box17503_1_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram63_run0.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087708387a175a1a251))).map Grid.toRows)
private def box17503_1_gram63_run8 : Option (Grid 11) := box17503_1_gram63_run8Rows.map Grid.ofRows
private theorem box17503_1_gram63_run8_eq : (box17503_1_gram63_run0.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087708387a175a1a251)) = box17503_1_gram63_run8 := by decide +kernel

private def box17503_1_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram63_run8.bind (run row17503Orientation.signs 4 0x729692a172a19781))).map Grid.toRows)
private def box17503_1_gram63_run16 : Option (Grid 11) := box17503_1_gram63_run16Rows.map Grid.ofRows
private theorem box17503_1_gram63_run16_eq : (box17503_1_gram63_run8.bind (run row17503Orientation.signs 4 0x729692a172a19781)) = box17503_1_gram63_run16 := by decide +kernel

private theorem box17503_1_gram63_run : box17503_1_gram62_left.bind (run row17503Orientation.signs 20 0x729692a172a19781a25121a05187a087708387a175a1a25151a85187a984918487a375a184a1a381) = box17503_1_gram63_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x729692a172a19781a25121a05187a087708387a175a1a25151a85187a984918487a375a184a1a381 box17503_1_gram63_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x729692a172a19781a25121a05187a087708387a175a1a251 box17503_1_gram63_run8_eq (box17503_1_gram63_run16_eq))

def box17503_1_gram63 : Tree 11 := .close 20 0x729692a172a19781a25121a05187a087708387a175a1a25151a85187a984918487a375a184a1a381
private theorem box17503_1_gram63_checked : box17503_1_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram62_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram63_run (by decide +kernel)

private def box17503_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram62_right.bind (run row17503Orientation.signs 7 0x75a1512050a851a887a3a381a081))).map Grid.toRows)
private def box17503_1_gram64_run0 : Option (Grid 11) := box17503_1_gram64_run0Rows.map Grid.ofRows
private theorem box17503_1_gram64_run0_eq : (box17503_1_gram62_right.bind (run row17503Orientation.signs 7 0x75a1512050a851a887a3a381a081)) = box17503_1_gram64_run0 := by decide +kernel

private theorem box17503_1_gram64_run : box17503_1_gram62_right.bind (run row17503Orientation.signs 7 0x75a1512050a851a887a3a381a081) = box17503_1_gram64_run0 :=
  box17503_1_gram64_run0_eq

private def box17503_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram64_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram64_left : Option (Grid 11) := box17503_1_gram64_leftRows.map Grid.ofRows
private theorem box17503_1_gram64_left_eq : splitChild? row17503Orientation.signs box17503_1_gram64_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram64_left := by decide +kernel

private def box17503_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram64_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram64_right : Option (Grid 11) := box17503_1_gram64_rightRows.map Grid.ofRows
private theorem box17503_1_gram64_right_eq : splitChild? row17503Orientation.signs box17503_1_gram64_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram64_right := by decide +kernel

private def box17503_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram64_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a197817481a25151a85187a984918487a184a1a081))).map Grid.toRows)
private def box17503_1_gram65_run0 : Option (Grid 11) := box17503_1_gram65_run0Rows.map Grid.ofRows
private theorem box17503_1_gram65_run0_eq : (box17503_1_gram64_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a197817481a25151a85187a984918487a184a1a081)) = box17503_1_gram65_run0 := by decide +kernel

private def box17503_1_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram65_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a197817481))).map Grid.toRows)
private def box17503_1_gram65_run8 : Option (Grid 11) := box17503_1_gram65_run8Rows.map Grid.ofRows
private theorem box17503_1_gram65_run8_eq : (box17503_1_gram65_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a197817481)) = box17503_1_gram65_run8 := by decide +kernel

private def box17503_1_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram65_run8.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_1_gram65_run16 : Option (Grid 11) := box17503_1_gram65_run16Rows.map Grid.ofRows
private theorem box17503_1_gram65_run16_eq : (box17503_1_gram65_run8.bind (run row17503Orientation.signs 1 0xa210)) = box17503_1_gram65_run16 := by decide +kernel

private theorem box17503_1_gram65_run : box17503_1_gram64_left.bind (run row17503Orientation.signs 17 0xa21021a99276a97497a174a172a197817481a25151a85187a984918487a184a1a081) = box17503_1_gram65_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a97497a174a172a197817481a25151a85187a984918487a184a1a081 box17503_1_gram65_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a97497a174a172a197817481 box17503_1_gram65_run8_eq (box17503_1_gram65_run16_eq))

def box17503_1_gram65 : Tree 11 := .close 17 0xa21021a99276a97497a174a172a197817481a25151a85187a984918487a184a1a081
private theorem box17503_1_gram65_checked : box17503_1_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram64_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram65_run (by decide +kernel)

private def box17503_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram64_right.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a25151a8a087918487a184a1))).map Grid.toRows)
private def box17503_1_gram66_run0 : Option (Grid 11) := box17503_1_gram66_run0Rows.map Grid.ofRows
private theorem box17503_1_gram66_run0_eq : (box17503_1_gram64_right.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a25151a8a087918487a184a1)) = box17503_1_gram66_run0 := by decide +kernel

private def box17503_1_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram66_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a97474a172a1))).map Grid.toRows)
private def box17503_1_gram66_run8 : Option (Grid 11) := box17503_1_gram66_run8Rows.map Grid.ofRows
private theorem box17503_1_gram66_run8_eq : (box17503_1_gram66_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a97474a172a1)) = box17503_1_gram66_run8 := by decide +kernel

private theorem box17503_1_gram66_run : box17503_1_gram64_right.bind (run row17503Orientation.signs 14 0xa21021a99276a97474a172a197817481a25151a8a087918487a184a1) = box17503_1_gram66_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a97474a172a197817481a25151a8a087918487a184a1 box17503_1_gram66_run0_eq (box17503_1_gram66_run8_eq)

def box17503_1_gram66 : Tree 11 := .close 14 0xa21021a99276a97474a172a197817481a25151a8a087918487a184a1
private theorem box17503_1_gram66_checked : box17503_1_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram66_run (by decide +kernel)

def box17503_1_gram64 : Tree 11 := .split 7 0x75a1512050a851a887a3a381a081 8 10 (-130282393000512) box17503_1_gram65 box17503_1_gram66
private theorem box17503_1_gram64_checked : box17503_1_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram62_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram64_run box17503_1_gram64_left_eq box17503_1_gram64_right_eq box17503_1_gram65_checked box17503_1_gram66_checked

def box17503_1_gram62 : Tree 11 := .split 10 0x512050a8a04140314381518384a1a08184318031 1 10 (26610279301584) box17503_1_gram63 box17503_1_gram64
private theorem box17503_1_gram62_checked : box17503_1_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram60_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram62_run box17503_1_gram62_left_eq box17503_1_gram62_right_eq box17503_1_gram63_checked box17503_1_gram64_checked

def box17503_1_gram60 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram61 box17503_1_gram62
private theorem box17503_1_gram60_checked : box17503_1_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram59_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram60_run box17503_1_gram60_left_eq box17503_1_gram60_right_eq box17503_1_gram61_checked box17503_1_gram62_checked

private def box17503_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram59_right.bind (run row17503Orientation.signs 6 0x87a575a1518375a853a8a381))).map Grid.toRows)
private def box17503_1_gram67_run0 : Option (Grid 11) := box17503_1_gram67_run0Rows.map Grid.ofRows
private theorem box17503_1_gram67_run0_eq : (box17503_1_gram59_right.bind (run row17503Orientation.signs 6 0x87a575a1518375a853a8a381)) = box17503_1_gram67_run0 := by decide +kernel

private theorem box17503_1_gram67_run : box17503_1_gram59_right.bind (run row17503Orientation.signs 6 0x87a575a1518375a853a8a381) = box17503_1_gram67_run0 :=
  box17503_1_gram67_run0_eq

private def box17503_1_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram67_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram67_left : Option (Grid 11) := box17503_1_gram67_leftRows.map Grid.ofRows
private theorem box17503_1_gram67_left_eq : splitChild? row17503Orientation.signs box17503_1_gram67_run0 0 0 1 8 (170019590148610) false = box17503_1_gram67_left := by decide +kernel

private def box17503_1_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram67_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram67_right : Option (Grid 11) := box17503_1_gram67_rightRows.map Grid.ofRows
private theorem box17503_1_gram67_right_eq : splitChild? row17503Orientation.signs box17503_1_gram67_run0 0 0 1 8 (170019590148610) true = box17503_1_gram67_right := by decide +kernel

private def box17503_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram67_left.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251215050a8a1875187a08750879183718370838173807387a193818031))).map Grid.toRows)
private def box17503_1_gram68_run0 : Option (Grid 11) := box17503_1_gram68_run0Rows.map Grid.ofRows
private theorem box17503_1_gram68_run0_eq : (box17503_1_gram67_left.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251215050a8a1875187a08750879183718370838173807387a193818031)) = box17503_1_gram68_run0 := by decide +kernel

private def box17503_1_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram68_run0.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251215050a8a1875187a0875087))).map Grid.toRows)
private def box17503_1_gram68_run8 : Option (Grid 11) := box17503_1_gram68_run8Rows.map Grid.ofRows
private theorem box17503_1_gram68_run8_eq : (box17503_1_gram68_run0.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251215050a8a1875187a0875087)) = box17503_1_gram68_run8 := by decide +kernel

private def box17503_1_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram68_run8.bind (run row17503Orientation.signs 5 0x976292a172a1a9819781))).map Grid.toRows)
private def box17503_1_gram68_run16 : Option (Grid 11) := box17503_1_gram68_run16Rows.map Grid.ofRows
private theorem box17503_1_gram68_run16_eq : (box17503_1_gram68_run8.bind (run row17503Orientation.signs 5 0x976292a172a1a9819781)) = box17503_1_gram68_run16 := by decide +kernel

private theorem box17503_1_gram68_run : box17503_1_gram67_left.bind (run row17503Orientation.signs 21 0x976292a172a1a9819781a871a251215050a8a1875187a08750879183718370838173807387a193818031) = box17503_1_gram68_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x976292a172a1a9819781a871a251215050a8a1875187a08750879183718370838173807387a193818031 box17503_1_gram68_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x976292a172a1a9819781a871a251215050a8a1875187a0875087 box17503_1_gram68_run8_eq (box17503_1_gram68_run16_eq))

def box17503_1_gram68 : Tree 11 := .close 21 0x976292a172a1a9819781a871a251215050a8a1875187a08750879183718370838173807387a193818031
private theorem box17503_1_gram68_checked : box17503_1_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram67_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram68_run (by decide +kernel)

private def box17503_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram67_right.bind (run row17503Orientation.signs 8 0x21a7729692a19781a25121a0a9805187a0879183708387a175a1a081a2519041403171a851a8938487a3a08384a1a381438184318031))).map Grid.toRows)
private def box17503_1_gram69_run0 : Option (Grid 11) := box17503_1_gram69_run0Rows.map Grid.ofRows
private theorem box17503_1_gram69_run0_eq : (box17503_1_gram67_right.bind (run row17503Orientation.signs 8 0x21a7729692a19781a25121a0a9805187a0879183708387a175a1a081a2519041403171a851a8938487a3a08384a1a381438184318031)) = box17503_1_gram69_run0 := by decide +kernel

private def box17503_1_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram69_run0.bind (run row17503Orientation.signs 8 0x21a7729692a19781a25121a0a9805187a0879183708387a175a1a081a2519041403171a851a8))).map Grid.toRows)
private def box17503_1_gram69_run8 : Option (Grid 11) := box17503_1_gram69_run8Rows.map Grid.ofRows
private theorem box17503_1_gram69_run8_eq : (box17503_1_gram69_run0.bind (run row17503Orientation.signs 8 0x21a7729692a19781a25121a0a9805187a0879183708387a175a1a081a2519041403171a851a8)) = box17503_1_gram69_run8 := by decide +kernel

private def box17503_1_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram69_run8.bind (run row17503Orientation.signs 8 0x21a7729692a19781a25121a0a9805187a08791837083))).map Grid.toRows)
private def box17503_1_gram69_run16 : Option (Grid 11) := box17503_1_gram69_run16Rows.map Grid.ofRows
private theorem box17503_1_gram69_run16_eq : (box17503_1_gram69_run8.bind (run row17503Orientation.signs 8 0x21a7729692a19781a25121a0a9805187a08791837083)) = box17503_1_gram69_run16 := by decide +kernel

private def box17503_1_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram69_run16.bind (run row17503Orientation.signs 3 0x21a7729692a1))).map Grid.toRows)
private def box17503_1_gram69_run24 : Option (Grid 11) := box17503_1_gram69_run24Rows.map Grid.ofRows
private theorem box17503_1_gram69_run24_eq : (box17503_1_gram69_run16.bind (run row17503Orientation.signs 3 0x21a7729692a1)) = box17503_1_gram69_run24 := by decide +kernel

private theorem box17503_1_gram69_run : box17503_1_gram67_right.bind (run row17503Orientation.signs 27 0x21a7729692a19781a25121a0a9805187a0879183708387a175a1a081a2519041403171a851a8938487a3a08384a1a381438184318031) = box17503_1_gram69_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7729692a19781a25121a0a9805187a0879183708387a175a1a081a2519041403171a851a8938487a3a08384a1a381438184318031 box17503_1_gram69_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7729692a19781a25121a0a9805187a0879183708387a175a1a081a2519041403171a851a8 box17503_1_gram69_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7729692a19781a25121a0a9805187a08791837083 box17503_1_gram69_run16_eq (box17503_1_gram69_run24_eq)))

def box17503_1_gram69 : Tree 11 := .close 27 0x21a7729692a19781a25121a0a9805187a0879183708387a175a1a081a2519041403171a851a8938487a3a08384a1a381438184318031
private theorem box17503_1_gram69_checked : box17503_1_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram67_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram69_run (by decide +kernel)

def box17503_1_gram67 : Tree 11 := .split 6 0x87a575a1518375a853a8a381 1 8 (170019590148610) box17503_1_gram68 box17503_1_gram69
private theorem box17503_1_gram67_checked : box17503_1_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram59_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram67_run box17503_1_gram67_left_eq box17503_1_gram67_right_eq box17503_1_gram68_checked box17503_1_gram69_checked

def box17503_1_gram59 : Tree 11 := .split 1 0x84a1 8 10 (-117323378788146) box17503_1_gram60 box17503_1_gram67
private theorem box17503_1_gram59_checked : box17503_1_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram55_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram59_run box17503_1_gram59_left_eq box17503_1_gram59_right_eq box17503_1_gram60_checked box17503_1_gram67_checked

def box17503_1_gram55 : Tree 11 := .split 3 0x918384318031 1 10 (13651265089218) box17503_1_gram56 box17503_1_gram59
private theorem box17503_1_gram55_checked : box17503_1_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram51_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram55_run box17503_1_gram55_left_eq box17503_1_gram55_right_eq box17503_1_gram56_checked box17503_1_gram59_checked

def box17503_1_gram51 : Tree 11 := .split 0 0x0 1 8 (144961716234878) box17503_1_gram52 box17503_1_gram55
private theorem box17503_1_gram51_checked : box17503_1_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram51_run box17503_1_gram51_left_eq box17503_1_gram51_right_eq box17503_1_gram52_checked box17503_1_gram55_checked

def box17503_1_gram21 : Tree 11 := .split 0 0x0 8 10 (-143241407212878) box17503_1_gram22 box17503_1_gram51
theorem box17503_1_gram21_checked : box17503_1_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram21_run box17503_1_gram21_left_eq box17503_1_gram21_right_eq box17503_1_gram22_checked box17503_1_gram51_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
