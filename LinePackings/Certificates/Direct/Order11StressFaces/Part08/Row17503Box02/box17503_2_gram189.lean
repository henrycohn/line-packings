module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram188_left.bind (run row17503Orientation.signs 3 0x75a882a5a285))).map Grid.toRows)
private def box17503_2_gram189_run0 : Option (Grid 11) := box17503_2_gram189_run0Rows.map Grid.ofRows
private theorem box17503_2_gram189_run0_eq : (box17503_2_gram188_left.bind (run row17503Orientation.signs 3 0x75a882a5a285)) = box17503_2_gram189_run0 := by decide +kernel

private theorem box17503_2_gram189_run : box17503_2_gram188_left.bind (run row17503Orientation.signs 3 0x75a882a5a285) = box17503_2_gram189_run0 :=
  box17503_2_gram189_run0_eq

private def box17503_2_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram189_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram189_left : Option (Grid 11) := box17503_2_gram189_leftRows.map Grid.ofRows
private theorem box17503_2_gram189_left_eq : splitChild? row17503Orientation.signs box17503_2_gram189_run0 0 0 1 8 (170531361739392) false = box17503_2_gram189_left := by decide +kernel

private def box17503_2_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram189_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram189_right : Option (Grid 11) := box17503_2_gram189_rightRows.map Grid.ofRows
private theorem box17503_2_gram189_right_eq : splitChild? row17503Orientation.signs box17503_2_gram189_run0 0 0 1 8 (170531361739392) true = box17503_2_gram189_right := by decide +kernel

private def box17503_2_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram189_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram190_run0 : Option (Grid 11) := box17503_2_gram190_run0Rows.map Grid.ofRows
private theorem box17503_2_gram190_run0_eq : (box17503_2_gram189_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram190_run0 := by decide +kernel

private theorem box17503_2_gram190_run : box17503_2_gram189_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram190_run0 :=
  box17503_2_gram190_run0_eq

private def box17503_2_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram190_run0 0 0 1 10 (79303983267751) false).map Grid.toRows)
private def box17503_2_gram190_left : Option (Grid 11) := box17503_2_gram190_leftRows.map Grid.ofRows
private theorem box17503_2_gram190_left_eq : splitChild? row17503Orientation.signs box17503_2_gram190_run0 0 0 1 10 (79303983267751) false = box17503_2_gram190_left := by decide +kernel

private def box17503_2_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram190_run0 0 0 1 10 (79303983267751) true).map Grid.toRows)
private def box17503_2_gram190_right : Option (Grid 11) := box17503_2_gram190_rightRows.map Grid.ofRows
private theorem box17503_2_gram190_right_eq : splitChild? row17503Orientation.signs box17503_2_gram190_run0 0 0 1 10 (79303983267751) true = box17503_2_gram190_right := by decide +kernel

private def box17503_2_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram190_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_2_gram191_run0 : Option (Grid 11) := box17503_2_gram191_run0Rows.map Grid.ofRows
private theorem box17503_2_gram191_run0_eq : (box17503_2_gram190_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_2_gram191_run0 := by decide +kernel

private theorem box17503_2_gram191_run : box17503_2_gram190_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_2_gram191_run0 :=
  box17503_2_gram191_run0_eq

private def box17503_2_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram191_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram191_left : Option (Grid 11) := box17503_2_gram191_leftRows.map Grid.ofRows
private theorem box17503_2_gram191_left_eq : splitChild? row17503Orientation.signs box17503_2_gram191_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram191_left := by decide +kernel

private def box17503_2_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram191_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram191_right : Option (Grid 11) := box17503_2_gram191_rightRows.map Grid.ofRows
private theorem box17503_2_gram191_right_eq : splitChild? row17503Orientation.signs box17503_2_gram191_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram191_right := by decide +kernel

private def box17503_2_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram191_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a03151a8a285a381a081))).map Grid.toRows)
private def box17503_2_gram192_run0 : Option (Grid 11) := box17503_2_gram192_run0Rows.map Grid.ofRows
private theorem box17503_2_gram192_run0_eq : (box17503_2_gram191_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a03151a8a285a381a081)) = box17503_2_gram192_run0 := by decide +kernel

private theorem box17503_2_gram192_run : box17503_2_gram191_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a03151a8a285a381a081) = box17503_2_gram192_run0 :=
  box17503_2_gram192_run0_eq

private def box17503_2_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram192_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram192_left : Option (Grid 11) := box17503_2_gram192_leftRows.map Grid.ofRows
private theorem box17503_2_gram192_left_eq : splitChild? row17503Orientation.signs box17503_2_gram192_run0 0 0 1 8 (158043378044919) false = box17503_2_gram192_left := by decide +kernel

private def box17503_2_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram192_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram192_right : Option (Grid 11) := box17503_2_gram192_rightRows.map Grid.ofRows
private theorem box17503_2_gram192_right_eq : splitChild? row17503Orientation.signs box17503_2_gram192_run0 0 0 1 8 (158043378044919) true = box17503_2_gram192_right := by decide +kernel

private def box17503_2_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram192_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a081))).map Grid.toRows)
private def box17503_2_gram193_run0 : Option (Grid 11) := box17503_2_gram193_run0Rows.map Grid.ofRows
private theorem box17503_2_gram193_run0_eq : (box17503_2_gram192_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a081)) = box17503_2_gram193_run0 := by decide +kernel

private def box17503_2_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram193_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a981a2512150))).map Grid.toRows)
private def box17503_2_gram193_run8 : Option (Grid 11) := box17503_2_gram193_run8Rows.map Grid.ofRows
private theorem box17503_2_gram193_run8_eq : (box17503_2_gram193_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a981a2512150)) = box17503_2_gram193_run8 := by decide +kernel

private theorem box17503_2_gram193_run : box17503_2_gram192_left.bind (run row17503Orientation.signs 15 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a081) = box17503_2_gram193_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a081 box17503_2_gram193_run0_eq (box17503_2_gram193_run8_eq)

def box17503_2_gram193 : Tree 11 := .close 15 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a081
private theorem box17503_2_gram193_checked : box17503_2_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram192_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram193_run (by decide +kernel)

private def box17503_2_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram192_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a051a85187918487a387a184a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram194_run0 : Option (Grid 11) := box17503_2_gram194_run0Rows.map Grid.ofRows
private theorem box17503_2_gram194_run0_eq : (box17503_2_gram192_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a051a85187918487a387a184a1a381a0818031)) = box17503_2_gram194_run0 := by decide +kernel

private def box17503_2_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram194_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a051a8))).map Grid.toRows)
private def box17503_2_gram194_run8 : Option (Grid 11) := box17503_2_gram194_run8Rows.map Grid.ofRows
private theorem box17503_2_gram194_run8_eq : (box17503_2_gram194_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a051a8)) = box17503_2_gram194_run8 := by decide +kernel

private theorem box17503_2_gram194_run : box17503_2_gram192_right.bind (run row17503Orientation.signs 16 0x927697a192a172a1a251a94121a051a85187918487a387a184a1a381a0818031) = box17503_2_gram194_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a251a94121a051a85187918487a387a184a1a381a0818031 box17503_2_gram194_run0_eq (box17503_2_gram194_run8_eq)

def box17503_2_gram194 : Tree 11 := .close 16 0x927697a192a172a1a251a94121a051a85187918487a387a184a1a381a0818031
private theorem box17503_2_gram194_checked : box17503_2_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram192_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram194_run (by decide +kernel)

def box17503_2_gram192 : Tree 11 := .split 8 0x75a1512050a8a03151a8a285a381a081 1 8 (158043378044919) box17503_2_gram193 box17503_2_gram194
private theorem box17503_2_gram192_checked : box17503_2_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram191_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram192_run box17503_2_gram192_left_eq box17503_2_gram192_right_eq box17503_2_gram193_checked box17503_2_gram194_checked

private def box17503_2_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram191_right.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a597a4a97475a174a154a19781a251725175a851a8518771a487a174a174814381918487a384a1a381))).map Grid.toRows)
private def box17503_2_gram195_run0 : Option (Grid 11) := box17503_2_gram195_run0Rows.map Grid.ofRows
private theorem box17503_2_gram195_run0_eq : (box17503_2_gram191_right.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a597a4a97475a174a154a19781a251725175a851a8518771a487a174a174814381918487a384a1a381)) = box17503_2_gram195_run0 := by decide +kernel

private def box17503_2_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram195_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a597a4a97475a174a154a19781a251725175a851a8518771a4))).map Grid.toRows)
private def box17503_2_gram195_run8 : Option (Grid 11) := box17503_2_gram195_run8Rows.map Grid.ofRows
private theorem box17503_2_gram195_run8_eq : (box17503_2_gram195_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a597a4a97475a174a154a19781a251725175a851a8518771a4)) = box17503_2_gram195_run8 := by decide +kernel

private def box17503_2_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram195_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a597a4a97475a174a1))).map Grid.toRows)
private def box17503_2_gram195_run16 : Option (Grid 11) := box17503_2_gram195_run16Rows.map Grid.ofRows
private theorem box17503_2_gram195_run16_eq : (box17503_2_gram195_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a597a4a97475a174a1)) = box17503_2_gram195_run16 := by decide +kernel

private def box17503_2_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram195_run16.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a9))).map Grid.toRows)
private def box17503_2_gram195_run24 : Option (Grid 11) := box17503_2_gram195_run24Rows.map Grid.ofRows
private theorem box17503_2_gram195_run24_eq : (box17503_2_gram195_run16.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a9)) = box17503_2_gram195_run24 := by decide +kernel

private theorem box17503_2_gram195_run : box17503_2_gram191_right.bind (run row17503Orientation.signs 32 0x9183934242a1a25142512130321021a942985187927682a597a4a97475a174a154a19781a251725175a851a8518771a487a174a174814381918487a384a1a381) = box17503_2_gram195_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9183934242a1a25142512130321021a942985187927682a597a4a97475a174a154a19781a251725175a851a8518771a487a174a174814381918487a384a1a381 box17503_2_gram195_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9183934242a1a25142512130321021a942985187927682a597a4a97475a174a154a19781a251725175a851a8518771a4 box17503_2_gram195_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9183934242a1a25142512130321021a942985187927682a597a4a97475a174a1 box17503_2_gram195_run16_eq (box17503_2_gram195_run24_eq)))

def box17503_2_gram195 : Tree 11 := .close 32 0x9183934242a1a25142512130321021a942985187927682a597a4a97475a174a154a19781a251725175a851a8518771a487a174a174814381918487a384a1a381
private theorem box17503_2_gram195_checked : box17503_2_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram191_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram195_run (by decide +kernel)

def box17503_2_gram191 : Tree 11 := .split 1 0xa371 8 10 (-130949914761346) box17503_2_gram192 box17503_2_gram195
private theorem box17503_2_gram191_checked : box17503_2_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram190_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram191_run box17503_2_gram191_left_eq box17503_2_gram191_right_eq box17503_2_gram192_checked box17503_2_gram195_checked

private def box17503_2_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram190_right.bind (run row17503Orientation.signs 3 0x75a151a851a4))).map Grid.toRows)
private def box17503_2_gram196_run0 : Option (Grid 11) := box17503_2_gram196_run0Rows.map Grid.ofRows
private theorem box17503_2_gram196_run0_eq : (box17503_2_gram190_right.bind (run row17503Orientation.signs 3 0x75a151a851a4)) = box17503_2_gram196_run0 := by decide +kernel

private theorem box17503_2_gram196_run : box17503_2_gram190_right.bind (run row17503Orientation.signs 3 0x75a151a851a4) = box17503_2_gram196_run0 :=
  box17503_2_gram196_run0_eq

private def box17503_2_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram196_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram196_left : Option (Grid 11) := box17503_2_gram196_leftRows.map Grid.ofRows
private theorem box17503_2_gram196_left_eq : splitChild? row17503Orientation.signs box17503_2_gram196_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram196_left := by decide +kernel

private def box17503_2_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram196_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram196_right : Option (Grid 11) := box17503_2_gram196_rightRows.map Grid.ofRows
private theorem box17503_2_gram196_right_eq : splitChild? row17503Orientation.signs box17503_2_gram196_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram196_right := by decide +kernel

private def box17503_2_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram196_left.bind (run row17503Orientation.signs 8 0xa041403154a1438153a882a5a28584a1))).map Grid.toRows)
private def box17503_2_gram197_run0 : Option (Grid 11) := box17503_2_gram197_run0Rows.map Grid.ofRows
private theorem box17503_2_gram197_run0_eq : (box17503_2_gram196_left.bind (run row17503Orientation.signs 8 0xa041403154a1438153a882a5a28584a1)) = box17503_2_gram197_run0 := by decide +kernel

private theorem box17503_2_gram197_run : box17503_2_gram196_left.bind (run row17503Orientation.signs 8 0xa041403154a1438153a882a5a28584a1) = box17503_2_gram197_run0 :=
  box17503_2_gram197_run0_eq

private def box17503_2_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram197_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram197_left : Option (Grid 11) := box17503_2_gram197_leftRows.map Grid.ofRows
private theorem box17503_2_gram197_left_eq : splitChild? row17503Orientation.signs box17503_2_gram197_run0 0 0 1 8 (158043378044919) false = box17503_2_gram197_left := by decide +kernel

private def box17503_2_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram197_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram197_right : Option (Grid 11) := box17503_2_gram197_rightRows.map Grid.ofRows
private theorem box17503_2_gram197_right_eq : splitChild? row17503Orientation.signs box17503_2_gram197_run0 0 0 1 8 (158043378044919) true = box17503_2_gram197_right := by decide +kernel

private def box17503_2_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram197_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a2512180215051a850a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram198_run0 : Option (Grid 11) := box17503_2_gram198_run0Rows.map Grid.ofRows
private theorem box17503_2_gram198_run0_eq : (box17503_2_gram197_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a2512180215051a850a85187918487a384a1a381a0818031)) = box17503_2_gram198_run0 := by decide +kernel

private def box17503_2_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram198_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a2512180215051a8))).map Grid.toRows)
private def box17503_2_gram198_run8 : Option (Grid 11) := box17503_2_gram198_run8Rows.map Grid.ofRows
private theorem box17503_2_gram198_run8_eq : (box17503_2_gram198_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a2512180215051a8)) = box17503_2_gram198_run8 := by decide +kernel

private def box17503_2_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram198_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_2_gram198_run16 : Option (Grid 11) := box17503_2_gram198_run16Rows.map Grid.ofRows
private theorem box17503_2_gram198_run16_eq : (box17503_2_gram198_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_2_gram198_run16 := by decide +kernel

private theorem box17503_2_gram198_run : box17503_2_gram197_left.bind (run row17503Orientation.signs 17 0x927697a192a172a1a981a2512180215051a850a85187918487a384a1a381a0818031) = box17503_2_gram198_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927697a192a172a1a981a2512180215051a850a85187918487a384a1a381a0818031 box17503_2_gram198_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a172a1a981a2512180215051a8 box17503_2_gram198_run8_eq (box17503_2_gram198_run16_eq))

def box17503_2_gram198 : Tree 11 := .close 17 0x927697a192a172a1a981a2512180215051a850a85187918487a384a1a381a0818031
private theorem box17503_2_gram198_checked : box17503_2_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram197_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram198_run (by decide +kernel)

private def box17503_2_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram197_right.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a25121a051a8519871a4954397a174a154a174819381a081a941a03153a891a851a887a3745384a1a38143818031))).map Grid.toRows)
private def box17503_2_gram199_run0 : Option (Grid 11) := box17503_2_gram199_run0Rows.map Grid.ofRows
private theorem box17503_2_gram199_run0_eq : (box17503_2_gram197_right.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a25121a051a8519871a4954397a174a154a174819381a081a941a03153a891a851a887a3745384a1a38143818031)) = box17503_2_gram199_run0 := by decide +kernel

private def box17503_2_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram199_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a25121a051a8519871a4954397a174a154a174819381a081a941a03153a8))).map Grid.toRows)
private def box17503_2_gram199_run8 : Option (Grid 11) := box17503_2_gram199_run8Rows.map Grid.ofRows
private theorem box17503_2_gram199_run8_eq : (box17503_2_gram199_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a25121a051a8519871a4954397a174a154a174819381a081a941a03153a8)) = box17503_2_gram199_run8 := by decide +kernel

private def box17503_2_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram199_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a25121a051a8519871a4954397a1))).map Grid.toRows)
private def box17503_2_gram199_run16 : Option (Grid 11) := box17503_2_gram199_run16Rows.map Grid.ofRows
private theorem box17503_2_gram199_run16_eq : (box17503_2_gram199_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a25121a051a8519871a4954397a1)) = box17503_2_gram199_run16 := by decide +kernel

private def box17503_2_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram199_run16.bind (run row17503Orientation.signs 5 0x21a921a77296927692a1))).map Grid.toRows)
private def box17503_2_gram199_run24 : Option (Grid 11) := box17503_2_gram199_run24Rows.map Grid.ofRows
private theorem box17503_2_gram199_run24_eq : (box17503_2_gram199_run16.bind (run row17503Orientation.signs 5 0x21a921a77296927692a1)) = box17503_2_gram199_run24 := by decide +kernel

private theorem box17503_2_gram199_run : box17503_2_gram197_right.bind (run row17503Orientation.signs 29 0x21a921a77296927692a172a1a25121a051a8519871a4954397a174a154a174819381a081a941a03153a891a851a887a3745384a1a38143818031) = box17503_2_gram199_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a921a77296927692a172a1a25121a051a8519871a4954397a174a154a174819381a081a941a03153a891a851a887a3745384a1a38143818031 box17503_2_gram199_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a921a77296927692a172a1a25121a051a8519871a4954397a174a154a174819381a081a941a03153a8 box17503_2_gram199_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a77296927692a172a1a25121a051a8519871a4954397a1 box17503_2_gram199_run16_eq (box17503_2_gram199_run24_eq)))

def box17503_2_gram199 : Tree 11 := .close 29 0x21a921a77296927692a172a1a25121a051a8519871a4954397a174a154a174819381a081a941a03153a891a851a887a3745384a1a38143818031
private theorem box17503_2_gram199_checked : box17503_2_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram197_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram199_run (by decide +kernel)

def box17503_2_gram197 : Tree 11 := .split 8 0xa041403154a1438153a882a5a28584a1 1 8 (158043378044919) box17503_2_gram198 box17503_2_gram199
private theorem box17503_2_gram197_checked : box17503_2_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram196_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram197_run box17503_2_gram197_left_eq box17503_2_gram197_right_eq box17503_2_gram198_checked box17503_2_gram199_checked

private def box17503_2_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram196_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_2_gram200_run0 : Option (Grid 11) := box17503_2_gram200_run0Rows.map Grid.ofRows
private theorem box17503_2_gram200_run0_eq : (box17503_2_gram196_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_2_gram200_run0 := by decide +kernel

private theorem box17503_2_gram200_run : box17503_2_gram196_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_2_gram200_run0 :=
  box17503_2_gram200_run0_eq

private def box17503_2_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram200_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram200_left : Option (Grid 11) := box17503_2_gram200_leftRows.map Grid.ofRows
private theorem box17503_2_gram200_left_eq : splitChild? row17503Orientation.signs box17503_2_gram200_run0 0 0 1 8 (158043378044919) false = box17503_2_gram200_left := by decide +kernel

private def box17503_2_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram200_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram200_right : Option (Grid 11) := box17503_2_gram200_rightRows.map Grid.ofRows
private theorem box17503_2_gram200_right_eq : splitChild? row17503Orientation.signs box17503_2_gram200_run0 0 0 1 8 (158043378044919) true = box17503_2_gram200_right := by decide +kernel

private def box17503_2_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram200_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_2_gram201_run0 : Option (Grid 11) := box17503_2_gram201_run0Rows.map Grid.ofRows
private theorem box17503_2_gram201_run0_eq : (box17503_2_gram200_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a081)) = box17503_2_gram201_run0 := by decide +kernel

private def box17503_2_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram201_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_2_gram201_run8 : Option (Grid 11) := box17503_2_gram201_run8Rows.map Grid.ofRows
private theorem box17503_2_gram201_run8_eq : (box17503_2_gram201_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_2_gram201_run8 := by decide +kernel

private theorem box17503_2_gram201_run : box17503_2_gram200_left.bind (run row17503Orientation.signs 12 0x927697a192a172a1a981a251215051a850a8918484a1a081) = box17503_2_gram201_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a981a251215051a850a8918484a1a081 box17503_2_gram201_run0_eq (box17503_2_gram201_run8_eq)

def box17503_2_gram201 : Tree 11 := .close 12 0x927697a192a172a1a981a251215051a850a8918484a1a081
private theorem box17503_2_gram201_checked : box17503_2_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram200_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram201_run (by decide +kernel)

private def box17503_2_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram200_right.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a932a8927672a5a985a28592859084954397a175a154a190a1a98193814381903182a021a0512053a851a850a8918484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_2_gram202_run0 : Option (Grid 11) := box17503_2_gram202_run0Rows.map Grid.ofRows
private theorem box17503_2_gram202_run0_eq : (box17503_2_gram200_right.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a932a8927672a5a985a28592859084954397a175a154a190a1a98193814381903182a021a0512053a851a850a8918484a140a1a3819381a0818031)) = box17503_2_gram202_run0 := by decide +kernel

private def box17503_2_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram202_run0.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a932a8927672a5a985a28592859084954397a175a154a190a1a98193814381903182a021a0512053a851a8))).map Grid.toRows)
private def box17503_2_gram202_run8 : Option (Grid 11) := box17503_2_gram202_run8Rows.map Grid.ofRows
private theorem box17503_2_gram202_run8_eq : (box17503_2_gram202_run0.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a932a8927672a5a985a28592859084954397a175a154a190a1a98193814381903182a021a0512053a851a8)) = box17503_2_gram202_run8 := by decide +kernel

private def box17503_2_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram202_run8.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a932a8927672a5a985a28592859084954397a175a154a190a1a981))).map Grid.toRows)
private def box17503_2_gram202_run16 : Option (Grid 11) := box17503_2_gram202_run16Rows.map Grid.ofRows
private theorem box17503_2_gram202_run16_eq : (box17503_2_gram202_run8.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a932a8927672a5a985a28592859084954397a175a154a190a1a981)) = box17503_2_gram202_run16 := by decide +kernel

private def box17503_2_gram202_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram202_run16.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a932a8927672a5a985a285))).map Grid.toRows)
private def box17503_2_gram202_run24 : Option (Grid 11) := box17503_2_gram202_run24Rows.map Grid.ofRows
private theorem box17503_2_gram202_run24_eq : (box17503_2_gram202_run16.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a932a8927672a5a985a285)) = box17503_2_gram202_run24 := by decide +kernel

private def box17503_2_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram202_run24.bind (run row17503Orientation.signs 5 0x92a1a251a921a9802130))).map Grid.toRows)
private def box17503_2_gram202_run32 : Option (Grid 11) := box17503_2_gram202_run32Rows.map Grid.ofRows
private theorem box17503_2_gram202_run32_eq : (box17503_2_gram202_run24.bind (run row17503Orientation.signs 5 0x92a1a251a921a9802130)) = box17503_2_gram202_run32 := by decide +kernel

private theorem box17503_2_gram202_run : box17503_2_gram200_right.bind (run row17503Orientation.signs 37 0x92a1a251a921a98021305120321021a932a8927672a5a985a28592859084954397a175a154a190a1a98193814381903182a021a0512053a851a850a8918484a140a1a3819381a0818031) = box17503_2_gram202_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x92a1a251a921a98021305120321021a932a8927672a5a985a28592859084954397a175a154a190a1a98193814381903182a021a0512053a851a850a8918484a140a1a3819381a0818031 box17503_2_gram202_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x92a1a251a921a98021305120321021a932a8927672a5a985a28592859084954397a175a154a190a1a98193814381903182a021a0512053a851a8 box17503_2_gram202_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x92a1a251a921a98021305120321021a932a8927672a5a985a28592859084954397a175a154a190a1a981 box17503_2_gram202_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x92a1a251a921a98021305120321021a932a8927672a5a985a285 box17503_2_gram202_run24_eq (box17503_2_gram202_run32_eq))))

def box17503_2_gram202 : Tree 11 := .close 37 0x92a1a251a921a98021305120321021a932a8927672a5a985a28592859084954397a175a154a190a1a98193814381903182a021a0512053a851a850a8918484a140a1a3819381a0818031
private theorem box17503_2_gram202_checked : box17503_2_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram200_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram202_run (by decide +kernel)

def box17503_2_gram200 : Tree 11 := .split 2 0xa083a381 1 8 (158043378044919) box17503_2_gram201 box17503_2_gram202
private theorem box17503_2_gram200_checked : box17503_2_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram196_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram200_run box17503_2_gram200_left_eq box17503_2_gram200_right_eq box17503_2_gram201_checked box17503_2_gram202_checked

def box17503_2_gram196 : Tree 11 := .split 3 0x75a151a851a4 8 10 (-130949914761346) box17503_2_gram197 box17503_2_gram200
private theorem box17503_2_gram196_checked : box17503_2_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram190_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram196_run box17503_2_gram196_left_eq box17503_2_gram196_right_eq box17503_2_gram197_checked box17503_2_gram200_checked

def box17503_2_gram190 : Tree 11 := .split 1 0x8031 1 10 (79303983267751) box17503_2_gram191 box17503_2_gram196
private theorem box17503_2_gram190_checked : box17503_2_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram189_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram190_run box17503_2_gram190_left_eq box17503_2_gram190_right_eq box17503_2_gram191_checked box17503_2_gram196_checked

private def box17503_2_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram189_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_2_gram203_run0 : Option (Grid 11) := box17503_2_gram203_run0Rows.map Grid.ofRows
private theorem box17503_2_gram203_run0_eq : (box17503_2_gram189_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_2_gram203_run0 := by decide +kernel

private theorem box17503_2_gram203_run : box17503_2_gram189_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_2_gram203_run0 :=
  box17503_2_gram203_run0_eq

private def box17503_2_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram203_run0 0 0 1 10 (79303983267751) false).map Grid.toRows)
private def box17503_2_gram203_left : Option (Grid 11) := box17503_2_gram203_leftRows.map Grid.ofRows
private theorem box17503_2_gram203_left_eq : splitChild? row17503Orientation.signs box17503_2_gram203_run0 0 0 1 10 (79303983267751) false = box17503_2_gram203_left := by decide +kernel

private def box17503_2_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram203_run0 0 0 1 10 (79303983267751) true).map Grid.toRows)
private def box17503_2_gram203_right : Option (Grid 11) := box17503_2_gram203_rightRows.map Grid.ofRows
private theorem box17503_2_gram203_right_eq : splitChild? row17503Orientation.signs box17503_2_gram203_run0 0 0 1 10 (79303983267751) true = box17503_2_gram203_right := by decide +kernel

private def box17503_2_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram203_left.bind (run row17503Orientation.signs 7 0xa341a0414031438184a140a1a371))).map Grid.toRows)
private def box17503_2_gram204_run0 : Option (Grid 11) := box17503_2_gram204_run0Rows.map Grid.ofRows
private theorem box17503_2_gram204_run0_eq : (box17503_2_gram203_left.bind (run row17503Orientation.signs 7 0xa341a0414031438184a140a1a371)) = box17503_2_gram204_run0 := by decide +kernel

private theorem box17503_2_gram204_run : box17503_2_gram203_left.bind (run row17503Orientation.signs 7 0xa341a0414031438184a140a1a371) = box17503_2_gram204_run0 :=
  box17503_2_gram204_run0_eq

private def box17503_2_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram204_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram204_left : Option (Grid 11) := box17503_2_gram204_leftRows.map Grid.ofRows
private theorem box17503_2_gram204_left_eq : splitChild? row17503Orientation.signs box17503_2_gram204_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram204_left := by decide +kernel

private def box17503_2_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram204_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram204_right : Option (Grid 11) := box17503_2_gram204_rightRows.map Grid.ofRows
private theorem box17503_2_gram204_right_eq : splitChild? row17503Orientation.signs box17503_2_gram204_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram204_right := by decide +kernel

private def box17503_2_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram204_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210729692a172a1a37121a071a474a1a341a0414031745397a175a154a14381a941512053a891a851a850a8a28584a1a081))).map Grid.toRows)
private def box17503_2_gram205_run0 : Option (Grid 11) := box17503_2_gram205_run0Rows.map Grid.ofRows
private theorem box17503_2_gram205_run0_eq : (box17503_2_gram204_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210729692a172a1a37121a071a474a1a341a0414031745397a175a154a14381a941512053a891a851a850a8a28584a1a081)) = box17503_2_gram205_run0 := by decide +kernel

private def box17503_2_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram205_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210729692a172a1a37121a071a474a1a341a0414031745397a175a154a14381a941))).map Grid.toRows)
private def box17503_2_gram205_run8 : Option (Grid 11) := box17503_2_gram205_run8Rows.map Grid.ofRows
private theorem box17503_2_gram205_run8_eq : (box17503_2_gram205_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210729692a172a1a37121a071a474a1a341a0414031745397a175a154a14381a941)) = box17503_2_gram205_run8 := by decide +kernel

private def box17503_2_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram205_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210729692a172a1a37121a071a474a1a341))).map Grid.toRows)
private def box17503_2_gram205_run16 : Option (Grid 11) := box17503_2_gram205_run16Rows.map Grid.ofRows
private theorem box17503_2_gram205_run16_eq : (box17503_2_gram205_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210729692a172a1a37121a071a474a1a341)) = box17503_2_gram205_run16 := by decide +kernel

private def box17503_2_gram205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram205_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210))).map Grid.toRows)
private def box17503_2_gram205_run24 : Option (Grid 11) := box17503_2_gram205_run24Rows.map Grid.ofRows
private theorem box17503_2_gram205_run24_eq : (box17503_2_gram205_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210)) = box17503_2_gram205_run24 := by decide +kernel

private def box17503_2_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram205_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a8))).map Grid.toRows)
private def box17503_2_gram205_run32 : Option (Grid 11) := box17503_2_gram205_run32Rows.map Grid.ofRows
private theorem box17503_2_gram205_run32_eq : (box17503_2_gram205_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a8)) = box17503_2_gram205_run32 := by decide +kernel

private def box17503_2_gram205_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram205_run32.bind (run row17503Orientation.signs 6 0x321021a932a8927682a5a285))).map Grid.toRows)
private def box17503_2_gram205_run40 : Option (Grid 11) := box17503_2_gram205_run40Rows.map Grid.ofRows
private theorem box17503_2_gram205_run40_eq : (box17503_2_gram205_run32.bind (run row17503Orientation.signs 6 0x321021a932a8927682a5a285)) = box17503_2_gram205_run40 := by decide +kernel

private theorem box17503_2_gram205_run : box17503_2_gram204_left.bind (run row17503Orientation.signs 46 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210729692a172a1a37121a071a474a1a341a0414031745397a175a154a14381a941512053a891a851a850a8a28584a1a081) = box17503_2_gram205_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210729692a172a1a37121a071a474a1a341a0414031745397a175a154a14381a941512053a891a851a850a8a28584a1a081 box17503_2_gram205_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210729692a172a1a37121a071a474a1a341a0414031745397a175a154a14381a941 box17503_2_gram205_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210729692a172a1a37121a071a474a1a341 box17503_2_gram205_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210 box17503_2_gram205_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a8 box17503_2_gram205_run32_eq (box17503_2_gram205_run40_eq)))))

def box17503_2_gram205 : Tree 11 := .close 46 0x321021a932a8927682a5a28572a1a271a25182312130512032a850a882a5a082a271729682a592a1a2713210729692a172a1a37121a071a474a1a341a0414031745397a175a154a14381a941512053a891a851a850a8a28584a1a081
private theorem box17503_2_gram205_checked : box17503_2_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram204_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram205_run (by decide +kernel)

private def box17503_2_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram204_right.bind (run row17503Orientation.signs 3 0xa941904191a8))).map Grid.toRows)
private def box17503_2_gram206_run0 : Option (Grid 11) := box17503_2_gram206_run0Rows.map Grid.ofRows
private theorem box17503_2_gram206_run0_eq : (box17503_2_gram204_right.bind (run row17503Orientation.signs 3 0xa941904191a8)) = box17503_2_gram206_run0 := by decide +kernel

private theorem box17503_2_gram206_run : box17503_2_gram204_right.bind (run row17503Orientation.signs 3 0xa941904191a8) = box17503_2_gram206_run0 :=
  box17503_2_gram206_run0_eq

private def box17503_2_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram206_run0 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram206_left : Option (Grid 11) := box17503_2_gram206_leftRows.map Grid.ofRows
private theorem box17503_2_gram206_left_eq : splitChild? row17503Orientation.signs box17503_2_gram206_run0 0 0 1 8 (183019345433864) false = box17503_2_gram206_left := by decide +kernel

private def box17503_2_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram206_run0 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram206_right : Option (Grid 11) := box17503_2_gram206_rightRows.map Grid.ofRows
private theorem box17503_2_gram206_right_eq : splitChild? row17503Orientation.signs box17503_2_gram206_run0 0 0 1 8 (183019345433864) true = box17503_2_gram206_right := by decide +kernel

private def box17503_2_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram206_left.bind (run row17503Orientation.signs 8 0x907390a270929762905292a172a1a25121a051a872969276938497a192a172a14381a25121a0a980512051a850a89184908484a190a170a140a1a0818031))).map Grid.toRows)
private def box17503_2_gram207_run0 : Option (Grid 11) := box17503_2_gram207_run0Rows.map Grid.ofRows
private theorem box17503_2_gram207_run0_eq : (box17503_2_gram206_left.bind (run row17503Orientation.signs 8 0x907390a270929762905292a172a1a25121a051a872969276938497a192a172a14381a25121a0a980512051a850a89184908484a190a170a140a1a0818031)) = box17503_2_gram207_run0 := by decide +kernel

private def box17503_2_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram207_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905292a172a1a25121a051a872969276938497a192a172a14381a25121a0a980512051a850a8))).map Grid.toRows)
private def box17503_2_gram207_run8 : Option (Grid 11) := box17503_2_gram207_run8Rows.map Grid.ofRows
private theorem box17503_2_gram207_run8_eq : (box17503_2_gram207_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905292a172a1a25121a051a872969276938497a192a172a14381a25121a0a980512051a850a8)) = box17503_2_gram207_run8 := by decide +kernel

private def box17503_2_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram207_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905292a172a1a25121a051a872969276938497a192a1))).map Grid.toRows)
private def box17503_2_gram207_run16 : Option (Grid 11) := box17503_2_gram207_run16Rows.map Grid.ofRows
private theorem box17503_2_gram207_run16_eq : (box17503_2_gram207_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905292a172a1a25121a051a872969276938497a192a1)) = box17503_2_gram207_run16 := by decide +kernel

private def box17503_2_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram207_run16.bind (run row17503Orientation.signs 7 0x907390a270929762905292a172a1))).map Grid.toRows)
private def box17503_2_gram207_run24 : Option (Grid 11) := box17503_2_gram207_run24Rows.map Grid.ofRows
private theorem box17503_2_gram207_run24_eq : (box17503_2_gram207_run16.bind (run row17503Orientation.signs 7 0x907390a270929762905292a172a1)) = box17503_2_gram207_run24 := by decide +kernel

private theorem box17503_2_gram207_run : box17503_2_gram206_left.bind (run row17503Orientation.signs 31 0x907390a270929762905292a172a1a25121a051a872969276938497a192a172a14381a25121a0a980512051a850a89184908484a190a170a140a1a0818031) = box17503_2_gram207_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x907390a270929762905292a172a1a25121a051a872969276938497a192a172a14381a25121a0a980512051a850a89184908484a190a170a140a1a0818031 box17503_2_gram207_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x907390a270929762905292a172a1a25121a051a872969276938497a192a172a14381a25121a0a980512051a850a8 box17503_2_gram207_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x907390a270929762905292a172a1a25121a051a872969276938497a192a1 box17503_2_gram207_run16_eq (box17503_2_gram207_run24_eq)))

def box17503_2_gram207 : Tree 11 := .close 31 0x907390a270929762905292a172a1a25121a051a872969276938497a192a172a14381a25121a0a980512051a850a89184908484a190a170a140a1a0818031
private theorem box17503_2_gram207_checked : box17503_2_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram206_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram207_run (by decide +kernel)

private def box17503_2_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram206_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a091a851a8a985954354a1a251a041403121a0512053a851a850a8938484a14381a08184318031))).map Grid.toRows)
private def box17503_2_gram208_run0 : Option (Grid 11) := box17503_2_gram208_run0Rows.map Grid.ofRows
private theorem box17503_2_gram208_run0_eq : (box17503_2_gram206_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a091a851a8a985954354a1a251a041403121a0512053a851a850a8938484a14381a08184318031)) = box17503_2_gram208_run0 := by decide +kernel

private def box17503_2_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram208_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a091a851a8a985954354a1a251a041403121a0512053a8))).map Grid.toRows)
private def box17503_2_gram208_run8 : Option (Grid 11) := box17503_2_gram208_run8Rows.map Grid.ofRows
private theorem box17503_2_gram208_run8_eq : (box17503_2_gram208_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a091a851a8a985954354a1a251a041403121a0512053a8)) = box17503_2_gram208_run8 := by decide +kernel

private def box17503_2_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram208_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a091a851a8a985))).map Grid.toRows)
private def box17503_2_gram208_run16 : Option (Grid 11) := box17503_2_gram208_run16Rows.map Grid.ofRows
private theorem box17503_2_gram208_run16_eq : (box17503_2_gram208_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a091a851a8a985)) = box17503_2_gram208_run16 := by decide +kernel

private def box17503_2_gram208_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram208_run16.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_2_gram208_run24 : Option (Grid 11) := box17503_2_gram208_run24Rows.map Grid.ofRows
private theorem box17503_2_gram208_run24_eq : (box17503_2_gram208_run16.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_2_gram208_run24 := by decide +kernel

private theorem box17503_2_gram208_run : box17503_2_gram206_right.bind (run row17503Orientation.signs 26 0x927697a192a172a1a251a94121a091a851a8a985954354a1a251a041403121a0512053a851a850a8938484a14381a08184318031) = box17503_2_gram208_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x927697a192a172a1a251a94121a091a851a8a985954354a1a251a041403121a0512053a851a850a8938484a14381a08184318031 box17503_2_gram208_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x927697a192a172a1a251a94121a091a851a8a985954354a1a251a041403121a0512053a8 box17503_2_gram208_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a251a94121a091a851a8a985 box17503_2_gram208_run16_eq (box17503_2_gram208_run24_eq)))

def box17503_2_gram208 : Tree 11 := .close 26 0x927697a192a172a1a251a94121a091a851a8a985954354a1a251a041403121a0512053a851a850a8938484a14381a08184318031
private theorem box17503_2_gram208_checked : box17503_2_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram206_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram208_run (by decide +kernel)

def box17503_2_gram206 : Tree 11 := .split 3 0xa941904191a8 1 8 (183019345433864) box17503_2_gram207 box17503_2_gram208
private theorem box17503_2_gram206_checked : box17503_2_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram204_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram206_run box17503_2_gram206_left_eq box17503_2_gram206_right_eq box17503_2_gram207_checked box17503_2_gram208_checked

def box17503_2_gram204 : Tree 11 := .split 7 0xa341a0414031438184a140a1a371 8 10 (-130949914761346) box17503_2_gram205 box17503_2_gram206
private theorem box17503_2_gram204_checked : box17503_2_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram203_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram204_run box17503_2_gram204_left_eq box17503_2_gram204_right_eq box17503_2_gram205_checked box17503_2_gram206_checked

private def box17503_2_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram203_right.bind (run row17503Orientation.signs 8 0xa341a041403175a1438151a891a451a484a1a371))).map Grid.toRows)
private def box17503_2_gram209_run0 : Option (Grid 11) := box17503_2_gram209_run0Rows.map Grid.ofRows
private theorem box17503_2_gram209_run0_eq : (box17503_2_gram203_right.bind (run row17503Orientation.signs 8 0xa341a041403175a1438151a891a451a484a1a371)) = box17503_2_gram209_run0 := by decide +kernel

private def box17503_2_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram209_run0.bind (run row17503Orientation.signs 2 0xa341a041))).map Grid.toRows)
private def box17503_2_gram209_run8 : Option (Grid 11) := box17503_2_gram209_run8Rows.map Grid.ofRows
private theorem box17503_2_gram209_run8_eq : (box17503_2_gram209_run0.bind (run row17503Orientation.signs 2 0xa341a041)) = box17503_2_gram209_run8 := by decide +kernel

private theorem box17503_2_gram209_run : box17503_2_gram203_right.bind (run row17503Orientation.signs 10 0xa341a041403175a1438151a891a451a484a1a371) = box17503_2_gram209_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa341a041403175a1438151a891a451a484a1a371 box17503_2_gram209_run0_eq (box17503_2_gram209_run8_eq)

private def box17503_2_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram209_run8 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram209_left : Option (Grid 11) := box17503_2_gram209_leftRows.map Grid.ofRows
private theorem box17503_2_gram209_left_eq : splitChild? row17503Orientation.signs box17503_2_gram209_run8 0 0 8 10 (-130949914761346) false = box17503_2_gram209_left := by decide +kernel

private def box17503_2_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram209_run8 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram209_right : Option (Grid 11) := box17503_2_gram209_rightRows.map Grid.ofRows
private theorem box17503_2_gram209_right_eq : splitChild? row17503Orientation.signs box17503_2_gram209_run8 0 0 8 10 (-130949914761346) true = box17503_2_gram209_right := by decide +kernel

private def box17503_2_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram209_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a94121a0a31053a891a851a8a28584a1a081))).map Grid.toRows)
private def box17503_2_gram210_run0 : Option (Grid 11) := box17503_2_gram210_run0Rows.map Grid.ofRows
private theorem box17503_2_gram210_run0_eq : (box17503_2_gram209_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a94121a0a31053a891a851a8a28584a1a081)) = box17503_2_gram210_run0 := by decide +kernel

private def box17503_2_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram210_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a941))).map Grid.toRows)
private def box17503_2_gram210_run8 : Option (Grid 11) := box17503_2_gram210_run8Rows.map Grid.ofRows
private theorem box17503_2_gram210_run8_eq : (box17503_2_gram210_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a941)) = box17503_2_gram210_run8 := by decide +kernel

private def box17503_2_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram210_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453))).map Grid.toRows)
private def box17503_2_gram210_run16 : Option (Grid 11) := box17503_2_gram210_run16Rows.map Grid.ofRows
private theorem box17503_2_gram210_run16_eq : (box17503_2_gram210_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453)) = box17503_2_gram210_run16 := by decide +kernel

private def box17503_2_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram210_run16.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a1))).map Grid.toRows)
private def box17503_2_gram210_run24 : Option (Grid 11) := box17503_2_gram210_run24Rows.map Grid.ofRows
private theorem box17503_2_gram210_run24_eq : (box17503_2_gram210_run16.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a1)) = box17503_2_gram210_run24 := by decide +kernel

private def box17503_2_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram210_run24.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1))).map Grid.toRows)
private def box17503_2_gram210_run32 : Option (Grid 11) := box17503_2_gram210_run32Rows.map Grid.ofRows
private theorem box17503_2_gram210_run32_eq : (box17503_2_gram210_run24.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1)) = box17503_2_gram210_run32 := by decide +kernel

private def box17503_2_gram210_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram210_run32.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a8))).map Grid.toRows)
private def box17503_2_gram210_run40 : Option (Grid 11) := box17503_2_gram210_run40Rows.map Grid.ofRows
private theorem box17503_2_gram210_run40_eq : (box17503_2_gram210_run32.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a8)) = box17503_2_gram210_run40 := by decide +kernel

private def box17503_2_gram210_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram210_run40.bind (run row17503Orientation.signs 7 0x219882a721a77296927682a5a285))).map Grid.toRows)
private def box17503_2_gram210_run48 : Option (Grid 11) := box17503_2_gram210_run48Rows.map Grid.ofRows
private theorem box17503_2_gram210_run48_eq : (box17503_2_gram210_run40.bind (run row17503Orientation.signs 7 0x219882a721a77296927682a5a285)) = box17503_2_gram210_run48 := by decide +kernel

private theorem box17503_2_gram210_run : box17503_2_gram209_left.bind (run row17503Orientation.signs 55 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a94121a0a31053a891a851a8a28584a1a081) = box17503_2_gram210_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a94121a0a31053a891a851a8a28584a1a081 box17503_2_gram210_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a941 box17503_2_gram210_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453 box17503_2_gram210_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a1 box17503_2_gram210_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1 box17503_2_gram210_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a8 box17503_2_gram210_run40_eq (box17503_2_gram210_run48_eq))))))

def box17503_2_gram210 : Tree 11 := .close 55 0x219882a721a77296927682a5a28592a1a271a251725182312130321032a85198729682a5954387a175a154a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a94121a0a31053a891a851a8a28584a1a081
private theorem box17503_2_gram210_checked : box17503_2_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram209_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram210_run (by decide +kernel)

private def box17503_2_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram209_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8))).map Grid.toRows)
private def box17503_2_gram211_run0 : Option (Grid 11) := box17503_2_gram211_run0Rows.map Grid.ofRows
private theorem box17503_2_gram211_run0_eq : (box17503_2_gram209_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8)) = box17503_2_gram211_run0 := by decide +kernel

private theorem box17503_2_gram211_run : box17503_2_gram209_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8) = box17503_2_gram211_run0 :=
  box17503_2_gram211_run0_eq

private def box17503_2_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram211_run0 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram211_left : Option (Grid 11) := box17503_2_gram211_leftRows.map Grid.ofRows
private theorem box17503_2_gram211_left_eq : splitChild? row17503Orientation.signs box17503_2_gram211_run0 0 0 1 8 (183019345433864) false = box17503_2_gram211_left := by decide +kernel

private def box17503_2_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram211_run0 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram211_right : Option (Grid 11) := box17503_2_gram211_rightRows.map Grid.ofRows
private theorem box17503_2_gram211_right_eq : splitChild? row17503Orientation.signs box17503_2_gram211_run0 0 0 1 8 (183019345433864) true = box17503_2_gram211_right := by decide +kernel

private def box17503_2_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram211_left.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a251a041403151a85198954393814381a0818031))).map Grid.toRows)
private def box17503_2_gram212_run0 : Option (Grid 11) := box17503_2_gram212_run0Rows.map Grid.ofRows
private theorem box17503_2_gram212_run0_eq : (box17503_2_gram211_left.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a251a041403151a85198954393814381a0818031)) = box17503_2_gram212_run0 := by decide +kernel

private def box17503_2_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram212_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a251a041))).map Grid.toRows)
private def box17503_2_gram212_run8 : Option (Grid 11) := box17503_2_gram212_run8Rows.map Grid.ofRows
private theorem box17503_2_gram212_run8_eq : (box17503_2_gram212_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a251a041)) = box17503_2_gram212_run8 := by decide +kernel

private def box17503_2_gram212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram212_run8.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8))).map Grid.toRows)
private def box17503_2_gram212_run16 : Option (Grid 11) := box17503_2_gram212_run16Rows.map Grid.ofRows
private theorem box17503_2_gram212_run16_eq : (box17503_2_gram212_run8.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8)) = box17503_2_gram212_run16 := by decide +kernel

private theorem box17503_2_gram212_run : box17503_2_gram211_left.bind (run row17503Orientation.signs 24 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a251a041403151a85198954393814381a0818031) = box17503_2_gram212_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a251a041403151a85198954393814381a0818031 box17503_2_gram212_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a251a041 box17503_2_gram212_run8_eq (box17503_2_gram212_run16_eq))

def box17503_2_gram212 : Tree 11 := .close 24 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a251a041403151a85198954393814381a0818031
private theorem box17503_2_gram212_checked : box17503_2_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram211_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram212_run (by decide +kernel)

private def box17503_2_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram211_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031512091a851a850a874534381a08184318031))).map Grid.toRows)
private def box17503_2_gram213_run0 : Option (Grid 11) := box17503_2_gram213_run0Rows.map Grid.ofRows
private theorem box17503_2_gram213_run0_eq : (box17503_2_gram211_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031512091a851a850a874534381a08184318031)) = box17503_2_gram213_run0 := by decide +kernel

private def box17503_2_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram213_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98571a4954375a174a154a19381a04140315120))).map Grid.toRows)
private def box17503_2_gram213_run8 : Option (Grid 11) := box17503_2_gram213_run8Rows.map Grid.ofRows
private theorem box17503_2_gram213_run8_eq : (box17503_2_gram213_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98571a4954375a174a154a19381a04140315120)) = box17503_2_gram213_run8 := by decide +kernel

private def box17503_2_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram213_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98571a4))).map Grid.toRows)
private def box17503_2_gram213_run16 : Option (Grid 11) := box17503_2_gram213_run16Rows.map Grid.ofRows
private theorem box17503_2_gram213_run16_eq : (box17503_2_gram213_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a85198a98571a4)) = box17503_2_gram213_run16 := by decide +kernel

private def box17503_2_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram213_run16.bind (run row17503Orientation.signs 4 0x927697a474a192a1))).map Grid.toRows)
private def box17503_2_gram213_run24 : Option (Grid 11) := box17503_2_gram213_run24Rows.map Grid.ofRows
private theorem box17503_2_gram213_run24_eq : (box17503_2_gram213_run16.bind (run row17503Orientation.signs 4 0x927697a474a192a1)) = box17503_2_gram213_run24 := by decide +kernel

private theorem box17503_2_gram213_run : box17503_2_gram211_right.bind (run row17503Orientation.signs 28 0x927697a474a192a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031512091a851a850a874534381a08184318031) = box17503_2_gram213_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x927697a474a192a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031512091a851a850a874534381a08184318031 box17503_2_gram213_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x927697a474a192a1a2517251a94121a091a85198a98571a4954375a174a154a19381a04140315120 box17503_2_gram213_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a474a192a1a2517251a94121a091a85198a98571a4 box17503_2_gram213_run16_eq (box17503_2_gram213_run24_eq)))

def box17503_2_gram213 : Tree 11 := .close 28 0x927697a474a192a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031512091a851a850a874534381a08184318031
private theorem box17503_2_gram213_checked : box17503_2_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram211_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram213_run (by decide +kernel)

def box17503_2_gram211 : Tree 11 := .split 4 0x54a153a891a851a8 1 8 (183019345433864) box17503_2_gram212 box17503_2_gram213
private theorem box17503_2_gram211_checked : box17503_2_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram209_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram211_run box17503_2_gram211_left_eq box17503_2_gram211_right_eq box17503_2_gram212_checked box17503_2_gram213_checked

def box17503_2_gram209 : Tree 11 := .split 10 0xa341a041403175a1438151a891a451a484a1a371 8 10 (-130949914761346) box17503_2_gram210 box17503_2_gram211
private theorem box17503_2_gram209_checked : box17503_2_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram203_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram209_run box17503_2_gram209_left_eq box17503_2_gram209_right_eq box17503_2_gram210_checked box17503_2_gram211_checked

def box17503_2_gram203 : Tree 11 := .split 3 0xa08184318031 1 10 (79303983267751) box17503_2_gram204 box17503_2_gram209
private theorem box17503_2_gram203_checked : box17503_2_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram189_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram203_run box17503_2_gram203_left_eq box17503_2_gram203_right_eq box17503_2_gram204_checked box17503_2_gram209_checked

def box17503_2_gram189 : Tree 11 := .split 3 0x75a882a5a285 1 8 (170531361739392) box17503_2_gram190 box17503_2_gram203
theorem box17503_2_gram189_checked : box17503_2_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram188_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram189_run box17503_2_gram189_left_eq box17503_2_gram189_right_eq box17503_2_gram190_checked box17503_2_gram203_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
