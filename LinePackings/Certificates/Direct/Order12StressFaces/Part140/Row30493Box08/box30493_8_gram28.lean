module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

/-! # Gram checks for row 30493 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_8_gram28_run : box30493_8_gram27_left.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram27_left :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram27_left

private def box30493_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram27_left 0 0 2 3 (80006588117722) false).map Grid.toRows)
private def box30493_8_gram28_left : Option (Grid 12) := box30493_8_gram28_leftRows.map Grid.ofRows
private theorem box30493_8_gram28_left_eq : splitChild? row30493Orientation.signs box30493_8_gram27_left 0 0 2 3 (80006588117722) false = box30493_8_gram28_left := by decide +kernel

private def box30493_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram27_left 0 0 2 3 (80006588117722) true).map Grid.toRows)
private def box30493_8_gram28_right : Option (Grid 12) := box30493_8_gram28_rightRows.map Grid.ofRows
private theorem box30493_8_gram28_right_eq : splitChild? row30493Orientation.signs box30493_8_gram27_left 0 0 2 3 (80006588117722) true = box30493_8_gram28_right := by decide +kernel

private def box30493_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram28_left.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
private def box30493_8_gram29_run0 : Option (Grid 12) := box30493_8_gram29_run0Rows.map Grid.ofRows
private theorem box30493_8_gram29_run0_eq : (box30493_8_gram28_left.bind (run row30493Orientation.signs 1 0x8720)) = box30493_8_gram29_run0 := by decide +kernel

private theorem box30493_8_gram29_run : box30493_8_gram28_left.bind (run row30493Orientation.signs 1 0x8720) = box30493_8_gram29_run0 :=
  box30493_8_gram29_run0_eq

private def box30493_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram29_run0 0 0 3 5 (-103116809605574) false).map Grid.toRows)
private def box30493_8_gram29_left : Option (Grid 12) := box30493_8_gram29_leftRows.map Grid.ofRows
private theorem box30493_8_gram29_left_eq : splitChild? row30493Orientation.signs box30493_8_gram29_run0 0 0 3 5 (-103116809605574) false = box30493_8_gram29_left := by decide +kernel

private def box30493_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram29_run0 0 0 3 5 (-103116809605574) true).map Grid.toRows)
private def box30493_8_gram29_right : Option (Grid 12) := box30493_8_gram29_rightRows.map Grid.ofRows
private theorem box30493_8_gram29_right_eq : splitChild? row30493Orientation.signs box30493_8_gram29_run0 0 0 3 5 (-103116809605574) true = box30493_8_gram29_right := by decide +kernel

private theorem box30493_8_gram30_run : box30493_8_gram29_left.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram29_left :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram29_left

private def box30493_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram29_left 0 0 2 3 (74229032745759) false).map Grid.toRows)
private def box30493_8_gram30_left : Option (Grid 12) := box30493_8_gram30_leftRows.map Grid.ofRows
private theorem box30493_8_gram30_left_eq : splitChild? row30493Orientation.signs box30493_8_gram29_left 0 0 2 3 (74229032745759) false = box30493_8_gram30_left := by decide +kernel

private def box30493_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram29_left 0 0 2 3 (74229032745759) true).map Grid.toRows)
private def box30493_8_gram30_right : Option (Grid 12) := box30493_8_gram30_rightRows.map Grid.ofRows
private theorem box30493_8_gram30_right_eq : splitChild? row30493Orientation.signs box30493_8_gram29_left 0 0 2 3 (74229032745759) true = box30493_8_gram30_right := by decide +kernel

private def box30493_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram30_left.bind (run row30493Orientation.signs 10 0xb075807387538653635260529832753270325032))).map Grid.toRows)
private def box30493_8_gram31_run0 : Option (Grid 12) := box30493_8_gram31_run0Rows.map Grid.ofRows
private theorem box30493_8_gram31_run0_eq : (box30493_8_gram30_left.bind (run row30493Orientation.signs 10 0xb075807387538653635260529832753270325032)) = box30493_8_gram31_run0 := by decide +kernel

private theorem box30493_8_gram31_run : box30493_8_gram30_left.bind (run row30493Orientation.signs 10 0xb075807387538653635260529832753270325032) = box30493_8_gram31_run0 :=
  box30493_8_gram31_run0_eq

private def box30493_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram31_run0 0 0 3 5 (-108894364977537) false).map Grid.toRows)
private def box30493_8_gram31_left : Option (Grid 12) := box30493_8_gram31_leftRows.map Grid.ofRows
private theorem box30493_8_gram31_left_eq : splitChild? row30493Orientation.signs box30493_8_gram31_run0 0 0 3 5 (-108894364977537) false = box30493_8_gram31_left := by decide +kernel

private def box30493_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram31_run0 0 0 3 5 (-108894364977537) true).map Grid.toRows)
private def box30493_8_gram31_right : Option (Grid 12) := box30493_8_gram31_rightRows.map Grid.ofRows
private theorem box30493_8_gram31_right_eq : splitChild? row30493Orientation.signs box30493_8_gram31_run0 0 0 3 5 (-108894364977537) true = box30493_8_gram31_right := by decide +kernel

private def box30493_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram31_left.bind (run row30493Orientation.signs 32 0x319691a4a194a1b3b1a3a982a3829832a941b1609286a1859185b3756175b075a5b3a2b38173b253a253b560b23071203120a3b8b375b0759853b860b560816076502150b0758073956387538653825363526052953275325032b560))).map Grid.toRows)
private def box30493_8_gram32_run0 : Option (Grid 12) := box30493_8_gram32_run0Rows.map Grid.ofRows
private theorem box30493_8_gram32_run0_eq : (box30493_8_gram31_left.bind (run row30493Orientation.signs 32 0x319691a4a194a1b3b1a3a982a3829832a941b1609286a1859185b3756175b075a5b3a2b38173b253a253b560b23071203120a3b8b375b0759853b860b560816076502150b0758073956387538653825363526052953275325032b560)) = box30493_8_gram32_run0 := by decide +kernel

private def box30493_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram32_run0.bind (run row30493Orientation.signs 14 0x319691a4a194a1b3b1a3a982a3829832a941b1609286a1859185b375))).map Grid.toRows)
private def box30493_8_gram32_run32 : Option (Grid 12) := box30493_8_gram32_run32Rows.map Grid.ofRows
private theorem box30493_8_gram32_run32_eq : (box30493_8_gram32_run0.bind (run row30493Orientation.signs 14 0x319691a4a194a1b3b1a3a982a3829832a941b1609286a1859185b375)) = box30493_8_gram32_run32 := by decide +kernel

private theorem box30493_8_gram32_run : box30493_8_gram31_left.bind (run row30493Orientation.signs 46 0x319691a4a194a1b3b1a3a982a3829832a941b1609286a1859185b3756175b075a5b3a2b38173b253a253b560b23071203120a3b8b375b0759853b860b560816076502150b0758073956387538653825363526052953275325032b560) = box30493_8_gram32_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x319691a4a194a1b3b1a3a982a3829832a941b1609286a1859185b3756175b075a5b3a2b38173b253a253b560b23071203120a3b8b375b0759853b860b560816076502150b0758073956387538653825363526052953275325032b560 box30493_8_gram32_run0_eq (box30493_8_gram32_run32_eq)

def box30493_8_gram32 : Tree 12 := .close 46 0x319691a4a194a1b3b1a3a982a3829832a941b1609286a1859185b3756175b075a5b3a2b38173b253a253b560b23071203120a3b8b375b0759853b860b560816076502150b0758073956387538653825363526052953275325032b560
private theorem box30493_8_gram32_checked : box30493_8_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram32_run (by decide +kernel)

private def box30493_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram31_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b38173a982b860b56071203120a3b892869185b075a2b3a283b2639853b86081602150a3b8b896b975b375978380739863956387538653825363526052953275325032b860b560))).map Grid.toRows)
private def box30493_8_gram33_run0 : Option (Grid 12) := box30493_8_gram33_run0Rows.map Grid.ofRows
private theorem box30493_8_gram33_run0_eq : (box30493_8_gram31_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b38173a982b860b56071203120a3b892869185b075a2b3a283b2639853b86081602150a3b8b896b975b375978380739863956387538653825363526052953275325032b860b560)) = box30493_8_gram33_run0 := by decide +kernel

private def box30493_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram33_run0.bind (run row30493Orientation.signs 9 0x81bab1a8a185b175a194a5b38173a982b860))).map Grid.toRows)
private def box30493_8_gram33_run32 : Option (Grid 12) := box30493_8_gram33_run32Rows.map Grid.ofRows
private theorem box30493_8_gram33_run32_eq : (box30493_8_gram33_run0.bind (run row30493Orientation.signs 9 0x81bab1a8a185b175a194a5b38173a982b860)) = box30493_8_gram33_run32 := by decide +kernel

private theorem box30493_8_gram33_run : box30493_8_gram31_right.bind (run row30493Orientation.signs 41 0x81bab1a8a185b175a194a5b38173a982b860b56071203120a3b892869185b075a2b3a283b2639853b86081602150a3b8b896b975b375978380739863956387538653825363526052953275325032b860b560) = box30493_8_gram33_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x81bab1a8a185b175a194a5b38173a982b860b56071203120a3b892869185b075a2b3a283b2639853b86081602150a3b8b896b975b375978380739863956387538653825363526052953275325032b860b560 box30493_8_gram33_run0_eq (box30493_8_gram33_run32_eq)

def box30493_8_gram33 : Tree 12 := .close 41 0x81bab1a8a185b175a194a5b38173a982b860b56071203120a3b892869185b075a2b3a283b2639853b86081602150a3b8b896b975b375978380739863956387538653825363526052953275325032b860b560
private theorem box30493_8_gram33_checked : box30493_8_gram33.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram33_run (by decide +kernel)

def box30493_8_gram31 : Tree 12 := .split 10 0xb075807387538653635260529832753270325032 3 5 (-108894364977537) box30493_8_gram32 box30493_8_gram33
private theorem box30493_8_gram31_checked : box30493_8_gram31.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram31_run box30493_8_gram31_left_eq box30493_8_gram31_right_eq box30493_8_gram32_checked box30493_8_gram33_checked

private def box30493_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram30_right.bind (run row30493Orientation.signs 7 0xb560b375b0756052753270325032))).map Grid.toRows)
private def box30493_8_gram34_run0 : Option (Grid 12) := box30493_8_gram34_run0Rows.map Grid.ofRows
private theorem box30493_8_gram34_run0_eq : (box30493_8_gram30_right.bind (run row30493Orientation.signs 7 0xb560b375b0756052753270325032)) = box30493_8_gram34_run0 := by decide +kernel

private theorem box30493_8_gram34_run : box30493_8_gram30_right.bind (run row30493Orientation.signs 7 0xb560b375b0756052753270325032) = box30493_8_gram34_run0 :=
  box30493_8_gram34_run0_eq

private def box30493_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram34_run0 0 0 3 5 (-108894364977537) false).map Grid.toRows)
private def box30493_8_gram34_left : Option (Grid 12) := box30493_8_gram34_leftRows.map Grid.ofRows
private theorem box30493_8_gram34_left_eq : splitChild? row30493Orientation.signs box30493_8_gram34_run0 0 0 3 5 (-108894364977537) false = box30493_8_gram34_left := by decide +kernel

private def box30493_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram34_run0 0 0 3 5 (-108894364977537) true).map Grid.toRows)
private def box30493_8_gram34_right : Option (Grid 12) := box30493_8_gram34_rightRows.map Grid.ofRows
private theorem box30493_8_gram34_right_eq : splitChild? row30493Orientation.signs box30493_8_gram34_run0 0 0 3 5 (-108894364977537) true = box30493_8_gram34_right := by decide +kernel

private def box30493_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram34_left.bind (run row30493Orientation.signs 32 0x81baa185a5b3a382a581b860b560b16081baa185b375b075a5b3a2b3a253b560b160b230a3b8b375b275b0758173b860b560816061503120b0758073875386538253715321536352605275325032))).map Grid.toRows)
private def box30493_8_gram35_run0 : Option (Grid 12) := box30493_8_gram35_run0Rows.map Grid.ofRows
private theorem box30493_8_gram35_run0_eq : (box30493_8_gram34_left.bind (run row30493Orientation.signs 32 0x81baa185a5b3a382a581b860b560b16081baa185b375b075a5b3a2b3a253b560b160b230a3b8b375b275b0758173b860b560816061503120b0758073875386538253715321536352605275325032)) = box30493_8_gram35_run0 := by decide +kernel

private def box30493_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram35_run0.bind (run row30493Orientation.signs 7 0x81baa185a5b3a382a581b860b560))).map Grid.toRows)
private def box30493_8_gram35_run32 : Option (Grid 12) := box30493_8_gram35_run32Rows.map Grid.ofRows
private theorem box30493_8_gram35_run32_eq : (box30493_8_gram35_run0.bind (run row30493Orientation.signs 7 0x81baa185a5b3a382a581b860b560)) = box30493_8_gram35_run32 := by decide +kernel

private theorem box30493_8_gram35_run : box30493_8_gram34_left.bind (run row30493Orientation.signs 39 0x81baa185a5b3a382a581b860b560b16081baa185b375b075a5b3a2b3a253b560b160b230a3b8b375b275b0758173b860b560816061503120b0758073875386538253715321536352605275325032) = box30493_8_gram35_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x81baa185a5b3a382a581b860b560b16081baa185b375b075a5b3a2b3a253b560b160b230a3b8b375b275b0758173b860b560816061503120b0758073875386538253715321536352605275325032 box30493_8_gram35_run0_eq (box30493_8_gram35_run32_eq)

def box30493_8_gram35 : Tree 12 := .close 39 0x81baa185a5b3a382a581b860b560b16081baa185b375b075a5b3a2b3a253b560b160b230a3b8b375b275b0758173b860b560816061503120b0758073875386538253715321536352605275325032
private theorem box30493_8_gram35_checked : box30493_8_gram35.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram35_run (by decide +kernel)

private def box30493_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram34_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a5b3a9829175a2b38173b2539732b280b860b16071203120a3b89286b375b075a2839853b860b56081602150a3b8b375b07580739563b85387538653825363526052953275325032))).map Grid.toRows)
private def box30493_8_gram36_run0 : Option (Grid 12) := box30493_8_gram36_run0Rows.map Grid.ofRows
private theorem box30493_8_gram36_run0_eq : (box30493_8_gram34_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a5b3a9829175a2b38173b2539732b280b860b16071203120a3b89286b375b075a2839853b860b56081602150a3b8b375b07580739563b85387538653825363526052953275325032)) = box30493_8_gram36_run0 := by decide +kernel

private def box30493_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram36_run0.bind (run row30493Orientation.signs 8 0x81bab1a8a185a194a5b3a9829175a2b3))).map Grid.toRows)
private def box30493_8_gram36_run32 : Option (Grid 12) := box30493_8_gram36_run32Rows.map Grid.ofRows
private theorem box30493_8_gram36_run32_eq : (box30493_8_gram36_run0.bind (run row30493Orientation.signs 8 0x81bab1a8a185a194a5b3a9829175a2b3)) = box30493_8_gram36_run32 := by decide +kernel

private theorem box30493_8_gram36_run : box30493_8_gram34_right.bind (run row30493Orientation.signs 40 0x81bab1a8a185a194a5b3a9829175a2b38173b2539732b280b860b16071203120a3b89286b375b075a2839853b860b56081602150a3b8b375b07580739563b85387538653825363526052953275325032) = box30493_8_gram36_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x81bab1a8a185a194a5b3a9829175a2b38173b2539732b280b860b16071203120a3b89286b375b075a2839853b860b56081602150a3b8b375b07580739563b85387538653825363526052953275325032 box30493_8_gram36_run0_eq (box30493_8_gram36_run32_eq)

def box30493_8_gram36 : Tree 12 := .close 40 0x81bab1a8a185a194a5b3a9829175a2b38173b2539732b280b860b16071203120a3b89286b375b075a2839853b860b56081602150a3b8b375b07580739563b85387538653825363526052953275325032
private theorem box30493_8_gram36_checked : box30493_8_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram36_run (by decide +kernel)

def box30493_8_gram34 : Tree 12 := .split 7 0xb560b375b0756052753270325032 3 5 (-108894364977537) box30493_8_gram35 box30493_8_gram36
private theorem box30493_8_gram34_checked : box30493_8_gram34.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram34_run box30493_8_gram34_left_eq box30493_8_gram34_right_eq box30493_8_gram35_checked box30493_8_gram36_checked

def box30493_8_gram30 : Tree 12 := .split 0 0x0 2 3 (74229032745759) box30493_8_gram31 box30493_8_gram34
private theorem box30493_8_gram30_checked : box30493_8_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram30_run box30493_8_gram30_left_eq box30493_8_gram30_right_eq box30493_8_gram31_checked box30493_8_gram34_checked

private theorem box30493_8_gram37_run : box30493_8_gram29_right.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram29_right :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram29_right

private def box30493_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram29_right 0 0 2 3 (74229032745759) false).map Grid.toRows)
private def box30493_8_gram37_left : Option (Grid 12) := box30493_8_gram37_leftRows.map Grid.ofRows
private theorem box30493_8_gram37_left_eq : splitChild? row30493Orientation.signs box30493_8_gram29_right 0 0 2 3 (74229032745759) false = box30493_8_gram37_left := by decide +kernel

private def box30493_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram29_right 0 0 2 3 (74229032745759) true).map Grid.toRows)
private def box30493_8_gram37_right : Option (Grid 12) := box30493_8_gram37_rightRows.map Grid.ofRows
private theorem box30493_8_gram37_right_eq : splitChild? row30493Orientation.signs box30493_8_gram29_right 0 0 2 3 (74229032745759) true = box30493_8_gram37_right := by decide +kernel

private def box30493_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram37_left.bind (run row30493Orientation.signs 8 0x98322150b37582539532753270325032))).map Grid.toRows)
private def box30493_8_gram38_run0 : Option (Grid 12) := box30493_8_gram38_run0Rows.map Grid.ofRows
private theorem box30493_8_gram38_run0_eq : (box30493_8_gram37_left.bind (run row30493Orientation.signs 8 0x98322150b37582539532753270325032)) = box30493_8_gram38_run0 := by decide +kernel

private theorem box30493_8_gram38_run : box30493_8_gram37_left.bind (run row30493Orientation.signs 8 0x98322150b37582539532753270325032) = box30493_8_gram38_run0 :=
  box30493_8_gram38_run0_eq

private def box30493_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram38_run0 0 0 3 5 (-97339254233611) false).map Grid.toRows)
private def box30493_8_gram38_left : Option (Grid 12) := box30493_8_gram38_leftRows.map Grid.ofRows
private theorem box30493_8_gram38_left_eq : splitChild? row30493Orientation.signs box30493_8_gram38_run0 0 0 3 5 (-97339254233611) false = box30493_8_gram38_left := by decide +kernel

private def box30493_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram38_run0 0 0 3 5 (-97339254233611) true).map Grid.toRows)
private def box30493_8_gram38_right : Option (Grid 12) := box30493_8_gram38_rightRows.map Grid.ofRows
private theorem box30493_8_gram38_right_eq : splitChild? row30493Orientation.signs box30493_8_gram38_run0 0 0 3 5 (-97339254233611) true = box30493_8_gram38_right := by decide +kernel

private def box30493_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram38_left.bind (run row30493Orientation.signs 32 0x31bab1a8b175a1948173a98271203120a3b892869175a2b3a2839853b860b56021507120a3b8b896b276b975b375b0759783768380739563b853875386537653825321536352605275325032))).map Grid.toRows)
private def box30493_8_gram39_run0 : Option (Grid 12) := box30493_8_gram39_run0Rows.map Grid.ofRows
private theorem box30493_8_gram39_run0_eq : (box30493_8_gram38_left.bind (run row30493Orientation.signs 32 0x31bab1a8b175a1948173a98271203120a3b892869175a2b3a2839853b860b56021507120a3b8b896b276b975b375b0759783768380739563b853875386537653825321536352605275325032)) = box30493_8_gram39_run0 := by decide +kernel

private def box30493_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram39_run0.bind (run row30493Orientation.signs 6 0x31bab1a8b175a1948173a982))).map Grid.toRows)
private def box30493_8_gram39_run32 : Option (Grid 12) := box30493_8_gram39_run32Rows.map Grid.ofRows
private theorem box30493_8_gram39_run32_eq : (box30493_8_gram39_run0.bind (run row30493Orientation.signs 6 0x31bab1a8b175a1948173a982)) = box30493_8_gram39_run32 := by decide +kernel

private theorem box30493_8_gram39_run : box30493_8_gram38_left.bind (run row30493Orientation.signs 38 0x31bab1a8b175a1948173a98271203120a3b892869175a2b3a2839853b860b56021507120a3b8b896b276b975b375b0759783768380739563b853875386537653825321536352605275325032) = box30493_8_gram39_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x31bab1a8b175a1948173a98271203120a3b892869175a2b3a2839853b860b56021507120a3b8b896b276b975b375b0759783768380739563b853875386537653825321536352605275325032 box30493_8_gram39_run0_eq (box30493_8_gram39_run32_eq)

def box30493_8_gram39 : Tree 12 := .close 38 0x31bab1a8b175a1948173a98271203120a3b892869175a2b3a2839853b860b56021507120a3b8b896b276b975b375b0759783768380739563b853875386537653825321536352605275325032
private theorem box30493_8_gram39_checked : box30493_8_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram39_run (by decide +kernel)

private def box30493_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram38_right.bind (run row30493Orientation.signs 31 0xa194a1b3a982a38231209286b1759175b194a2b3a283b953985321507120a3b8b896b276b975b3759175978376839563b853875386538253635275325032))).map Grid.toRows)
private def box30493_8_gram40_run0 : Option (Grid 12) := box30493_8_gram40_run0Rows.map Grid.ofRows
private theorem box30493_8_gram40_run0_eq : (box30493_8_gram38_right.bind (run row30493Orientation.signs 31 0xa194a1b3a982a38231209286b1759175b194a2b3a283b953985321507120a3b8b896b276b975b3759175978376839563b853875386538253635275325032)) = box30493_8_gram40_run0 := by decide +kernel

private theorem box30493_8_gram40_run : box30493_8_gram38_right.bind (run row30493Orientation.signs 31 0xa194a1b3a982a38231209286b1759175b194a2b3a283b953985321507120a3b8b896b276b975b3759175978376839563b853875386538253635275325032) = box30493_8_gram40_run0 :=
  box30493_8_gram40_run0_eq

def box30493_8_gram40 : Tree 12 := .close 31 0xa194a1b3a982a38231209286b1759175b194a2b3a283b953985321507120a3b8b896b276b975b3759175978376839563b853875386538253635275325032
private theorem box30493_8_gram40_checked : box30493_8_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram40_run (by decide +kernel)

def box30493_8_gram38 : Tree 12 := .split 8 0x98322150b37582539532753270325032 3 5 (-97339254233611) box30493_8_gram39 box30493_8_gram40
private theorem box30493_8_gram38_checked : box30493_8_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram38_run box30493_8_gram38_left_eq box30493_8_gram38_right_eq box30493_8_gram39_checked box30493_8_gram40_checked

private def box30493_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram37_right.bind (run row30493Orientation.signs 6 0x2150b3759532753270325032))).map Grid.toRows)
private def box30493_8_gram41_run0 : Option (Grid 12) := box30493_8_gram41_run0Rows.map Grid.ofRows
private theorem box30493_8_gram41_run0_eq : (box30493_8_gram37_right.bind (run row30493Orientation.signs 6 0x2150b3759532753270325032)) = box30493_8_gram41_run0 := by decide +kernel

private theorem box30493_8_gram41_run : box30493_8_gram37_right.bind (run row30493Orientation.signs 6 0x2150b3759532753270325032) = box30493_8_gram41_run0 :=
  box30493_8_gram41_run0_eq

private def box30493_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram41_run0 0 0 3 5 (-97339254233611) false).map Grid.toRows)
private def box30493_8_gram41_left : Option (Grid 12) := box30493_8_gram41_leftRows.map Grid.ofRows
private theorem box30493_8_gram41_left_eq : splitChild? row30493Orientation.signs box30493_8_gram41_run0 0 0 3 5 (-97339254233611) false = box30493_8_gram41_left := by decide +kernel

private def box30493_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram41_run0 0 0 3 5 (-97339254233611) true).map Grid.toRows)
private def box30493_8_gram41_right : Option (Grid 12) := box30493_8_gram41_rightRows.map Grid.ofRows
private theorem box30493_8_gram41_right_eq : splitChild? row30493Orientation.signs box30493_8_gram41_run0 0 0 3 5 (-97339254233611) true = box30493_8_gram41_right := by decide +kernel

private def box30493_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram41_left.bind (run row30493Orientation.signs 32 0x31bab175a194a1b3a982a382a2b371203120a3b89286b375b1759175a2839853b25398329732b860b56021507120a3b8b07580739563a263b85387538653825321536352605275325032))).map Grid.toRows)
private def box30493_8_gram42_run0 : Option (Grid 12) := box30493_8_gram42_run0Rows.map Grid.ofRows
private theorem box30493_8_gram42_run0_eq : (box30493_8_gram41_left.bind (run row30493Orientation.signs 32 0x31bab175a194a1b3a982a382a2b371203120a3b89286b375b1759175a2839853b25398329732b860b56021507120a3b8b07580739563a263b85387538653825321536352605275325032)) = box30493_8_gram42_run0 := by decide +kernel

private def box30493_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram42_run0.bind (run row30493Orientation.signs 5 0x31bab175a194a1b3a982))).map Grid.toRows)
private def box30493_8_gram42_run32 : Option (Grid 12) := box30493_8_gram42_run32Rows.map Grid.ofRows
private theorem box30493_8_gram42_run32_eq : (box30493_8_gram42_run0.bind (run row30493Orientation.signs 5 0x31bab175a194a1b3a982)) = box30493_8_gram42_run32 := by decide +kernel

private theorem box30493_8_gram42_run : box30493_8_gram41_left.bind (run row30493Orientation.signs 37 0x31bab175a194a1b3a982a382a2b371203120a3b89286b375b1759175a2839853b25398329732b860b56021507120a3b8b07580739563a263b85387538653825321536352605275325032) = box30493_8_gram42_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x31bab175a194a1b3a982a382a2b371203120a3b89286b375b1759175a2839853b25398329732b860b56021507120a3b8b07580739563a263b85387538653825321536352605275325032 box30493_8_gram42_run0_eq (box30493_8_gram42_run32_eq)

def box30493_8_gram42 : Tree 12 := .close 37 0x31bab175a194a1b3a982a382a2b371203120a3b89286b375b1759175a2839853b25398329732b860b56021507120a3b8b07580739563a263b85387538653825321536352605275325032
private theorem box30493_8_gram42_checked : box30493_8_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram42_run (by decide +kernel)

private def box30493_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram41_right.bind (run row30493Orientation.signs 32 0x81bab175b194a194a1b38173a98271203120a3b89286b1759175a2b3a283b953985397539832b86021507120a3b8b896b975b375b0759783807398639563b263b85398538753865382536352605275325032))).map Grid.toRows)
private def box30493_8_gram43_run0 : Option (Grid 12) := box30493_8_gram43_run0Rows.map Grid.ofRows
private theorem box30493_8_gram43_run0_eq : (box30493_8_gram41_right.bind (run row30493Orientation.signs 32 0x81bab175b194a194a1b38173a98271203120a3b89286b1759175a2b3a283b953985397539832b86021507120a3b8b896b975b375b0759783807398639563b263b85398538753865382536352605275325032)) = box30493_8_gram43_run0 := by decide +kernel

private def box30493_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram43_run0.bind (run row30493Orientation.signs 9 0x81bab175b194a194a1b38173a98271203120))).map Grid.toRows)
private def box30493_8_gram43_run32 : Option (Grid 12) := box30493_8_gram43_run32Rows.map Grid.ofRows
private theorem box30493_8_gram43_run32_eq : (box30493_8_gram43_run0.bind (run row30493Orientation.signs 9 0x81bab175b194a194a1b38173a98271203120)) = box30493_8_gram43_run32 := by decide +kernel

private theorem box30493_8_gram43_run : box30493_8_gram41_right.bind (run row30493Orientation.signs 41 0x81bab175b194a194a1b38173a98271203120a3b89286b1759175a2b3a283b953985397539832b86021507120a3b8b896b975b375b0759783807398639563b263b85398538753865382536352605275325032) = box30493_8_gram43_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x81bab175b194a194a1b38173a98271203120a3b89286b1759175a2b3a283b953985397539832b86021507120a3b8b896b975b375b0759783807398639563b263b85398538753865382536352605275325032 box30493_8_gram43_run0_eq (box30493_8_gram43_run32_eq)

def box30493_8_gram43 : Tree 12 := .close 41 0x81bab175b194a194a1b38173a98271203120a3b89286b1759175a2b3a283b953985397539832b86021507120a3b8b896b975b375b0759783807398639563b263b85398538753865382536352605275325032
private theorem box30493_8_gram43_checked : box30493_8_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram43_run (by decide +kernel)

def box30493_8_gram41 : Tree 12 := .split 6 0x2150b3759532753270325032 3 5 (-97339254233611) box30493_8_gram42 box30493_8_gram43
private theorem box30493_8_gram41_checked : box30493_8_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram41_run box30493_8_gram41_left_eq box30493_8_gram41_right_eq box30493_8_gram42_checked box30493_8_gram43_checked

def box30493_8_gram37 : Tree 12 := .split 0 0x0 2 3 (74229032745759) box30493_8_gram38 box30493_8_gram41
private theorem box30493_8_gram37_checked : box30493_8_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram37_run box30493_8_gram37_left_eq box30493_8_gram37_right_eq box30493_8_gram38_checked box30493_8_gram41_checked

def box30493_8_gram29 : Tree 12 := .split 1 0x8720 3 5 (-103116809605574) box30493_8_gram30 box30493_8_gram37
private theorem box30493_8_gram29_checked : box30493_8_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram29_run box30493_8_gram29_left_eq box30493_8_gram29_right_eq box30493_8_gram30_checked box30493_8_gram37_checked

private def box30493_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram28_right.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
private def box30493_8_gram44_run0 : Option (Grid 12) := box30493_8_gram44_run0Rows.map Grid.ofRows
private theorem box30493_8_gram44_run0_eq : (box30493_8_gram28_right.bind (run row30493Orientation.signs 1 0x8720)) = box30493_8_gram44_run0 := by decide +kernel

private theorem box30493_8_gram44_run : box30493_8_gram28_right.bind (run row30493Orientation.signs 1 0x8720) = box30493_8_gram44_run0 :=
  box30493_8_gram44_run0_eq

private def box30493_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram44_run0 0 0 3 5 (-103116809605574) false).map Grid.toRows)
private def box30493_8_gram44_left : Option (Grid 12) := box30493_8_gram44_leftRows.map Grid.ofRows
private theorem box30493_8_gram44_left_eq : splitChild? row30493Orientation.signs box30493_8_gram44_run0 0 0 3 5 (-103116809605574) false = box30493_8_gram44_left := by decide +kernel

private def box30493_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram44_run0 0 0 3 5 (-103116809605574) true).map Grid.toRows)
private def box30493_8_gram44_right : Option (Grid 12) := box30493_8_gram44_rightRows.map Grid.ofRows
private theorem box30493_8_gram44_right_eq : splitChild? row30493Orientation.signs box30493_8_gram44_run0 0 0 3 5 (-103116809605574) true = box30493_8_gram44_right := by decide +kernel

private def box30493_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram44_left.bind (run row30493Orientation.signs 5 0x61527650215363525032))).map Grid.toRows)
private def box30493_8_gram45_run0 : Option (Grid 12) := box30493_8_gram45_run0Rows.map Grid.ofRows
private theorem box30493_8_gram45_run0_eq : (box30493_8_gram44_left.bind (run row30493Orientation.signs 5 0x61527650215363525032)) = box30493_8_gram45_run0 := by decide +kernel

private theorem box30493_8_gram45_run : box30493_8_gram44_left.bind (run row30493Orientation.signs 5 0x61527650215363525032) = box30493_8_gram45_run0 :=
  box30493_8_gram45_run0_eq

private def box30493_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram45_run0 0 0 2 3 (85784143489685) false).map Grid.toRows)
private def box30493_8_gram45_left : Option (Grid 12) := box30493_8_gram45_leftRows.map Grid.ofRows
private theorem box30493_8_gram45_left_eq : splitChild? row30493Orientation.signs box30493_8_gram45_run0 0 0 2 3 (85784143489685) false = box30493_8_gram45_left := by decide +kernel

private def box30493_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram45_run0 0 0 2 3 (85784143489685) true).map Grid.toRows)
private def box30493_8_gram45_right : Option (Grid 12) := box30493_8_gram45_rightRows.map Grid.ofRows
private theorem box30493_8_gram45_right_eq : splitChild? row30493Orientation.signs box30493_8_gram45_run0 0 0 2 3 (85784143489685) true = box30493_8_gram45_right := by decide +kernel

private def box30493_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram45_left.bind (run row30493Orientation.signs 32 0x84bab560b160b4505481b86084baa3b8b375b075b4505481b860b56084bab450b075548184ba4031b860b560b45043925481423184bab075b860b560b450b07554814031b56081608650b075817380738753849243929832753271204210825375626052763270325032423140313120))).map Grid.toRows)
private def box30493_8_gram46_run0 : Option (Grid 12) := box30493_8_gram46_run0Rows.map Grid.ofRows
private theorem box30493_8_gram46_run0_eq : (box30493_8_gram45_left.bind (run row30493Orientation.signs 32 0x84bab560b160b4505481b86084baa3b8b375b075b4505481b860b56084bab450b075548184ba4031b860b560b45043925481423184bab075b860b560b450b07554814031b56081608650b075817380738753849243929832753271204210825375626052763270325032423140313120)) = box30493_8_gram46_run0 := by decide +kernel

private def box30493_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram46_run0.bind (run row30493Orientation.signs 24 0x84bab560b160b4505481b86084baa3b8b375b075b4505481b860b56084bab450b075548184ba4031b860b560b4504392))).map Grid.toRows)
private def box30493_8_gram46_run32 : Option (Grid 12) := box30493_8_gram46_run32Rows.map Grid.ofRows
private theorem box30493_8_gram46_run32_eq : (box30493_8_gram46_run0.bind (run row30493Orientation.signs 24 0x84bab560b160b4505481b86084baa3b8b375b075b4505481b860b56084bab450b075548184ba4031b860b560b4504392)) = box30493_8_gram46_run32 := by decide +kernel

private theorem box30493_8_gram46_run : box30493_8_gram45_left.bind (run row30493Orientation.signs 56 0x84bab560b160b4505481b86084baa3b8b375b075b4505481b860b56084bab450b075548184ba4031b860b560b45043925481423184bab075b860b560b450b07554814031b56081608650b075817380738753849243929832753271204210825375626052763270325032423140313120) = box30493_8_gram46_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0x84bab560b160b4505481b86084baa3b8b375b075b4505481b860b56084bab450b075548184ba4031b860b560b45043925481423184bab075b860b560b450b07554814031b56081608650b075817380738753849243929832753271204210825375626052763270325032423140313120 box30493_8_gram46_run0_eq (box30493_8_gram46_run32_eq)

private def box30493_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram46_run32 0 0 3 5 (-108894364977537) false).map Grid.toRows)
private def box30493_8_gram46_left : Option (Grid 12) := box30493_8_gram46_leftRows.map Grid.ofRows
private theorem box30493_8_gram46_left_eq : splitChild? row30493Orientation.signs box30493_8_gram46_run32 0 0 3 5 (-108894364977537) false = box30493_8_gram46_left := by decide +kernel

private def box30493_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram46_run32 0 0 3 5 (-108894364977537) true).map Grid.toRows)
private def box30493_8_gram46_right : Option (Grid 12) := box30493_8_gram46_rightRows.map Grid.ofRows
private theorem box30493_8_gram46_right_eq : splitChild? row30493Orientation.signs box30493_8_gram46_run32 0 0 3 5 (-108894364977537) true = box30493_8_gram46_right := by decide +kernel

private def box30493_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram46_left.bind (run row30493Orientation.signs 28 0x821081baa1b8b1a4a1b3b8a0b860b1608160b450b075a0414031b56086503120b075a1b3a083817380738753b15321536052753250325481))).map Grid.toRows)
private def box30493_8_gram47_run0 : Option (Grid 12) := box30493_8_gram47_run0Rows.map Grid.ofRows
private theorem box30493_8_gram47_run0_eq : (box30493_8_gram46_left.bind (run row30493Orientation.signs 28 0x821081baa1b8b1a4a1b3b8a0b860b1608160b450b075a0414031b56086503120b075a1b3a083817380738753b15321536052753250325481)) = box30493_8_gram47_run0 := by decide +kernel

private theorem box30493_8_gram47_run : box30493_8_gram46_left.bind (run row30493Orientation.signs 28 0x821081baa1b8b1a4a1b3b8a0b860b1608160b450b075a0414031b56086503120b075a1b3a083817380738753b15321536052753250325481) = box30493_8_gram47_run0 :=
  box30493_8_gram47_run0_eq

def box30493_8_gram47 : Tree 12 := .close 28 0x821081baa1b8b1a4a1b3b8a0b860b1608160b450b075a0414031b56086503120b075a1b3a083817380738753b15321536052753250325481
private theorem box30493_8_gram47_checked : box30493_8_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram47_run (by decide +kernel)

private def box30493_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram46_right.bind (run row30493Orientation.signs 32 0x821081baa185a5b3b860b560b16081baa3b8a185b375b075b1a4a5b3a1b3b860b560b1608160b4506150a3b8b375b0758173807387538653715363526052753250325481))).map Grid.toRows)
private def box30493_8_gram48_run0 : Option (Grid 12) := box30493_8_gram48_run0Rows.map Grid.ofRows
private theorem box30493_8_gram48_run0_eq : (box30493_8_gram46_right.bind (run row30493Orientation.signs 32 0x821081baa185a5b3b860b560b16081baa3b8a185b375b075b1a4a5b3a1b3b860b560b1608160b4506150a3b8b375b0758173807387538653715363526052753250325481)) = box30493_8_gram48_run0 := by decide +kernel

private def box30493_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram48_run0.bind (run row30493Orientation.signs 2 0x821081ba))).map Grid.toRows)
private def box30493_8_gram48_run32 : Option (Grid 12) := box30493_8_gram48_run32Rows.map Grid.ofRows
private theorem box30493_8_gram48_run32_eq : (box30493_8_gram48_run0.bind (run row30493Orientation.signs 2 0x821081ba)) = box30493_8_gram48_run32 := by decide +kernel

private theorem box30493_8_gram48_run : box30493_8_gram46_right.bind (run row30493Orientation.signs 34 0x821081baa185a5b3b860b560b16081baa3b8a185b375b075b1a4a5b3a1b3b860b560b1608160b4506150a3b8b375b0758173807387538653715363526052753250325481) = box30493_8_gram48_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x821081baa185a5b3b860b560b16081baa3b8a185b375b075b1a4a5b3a1b3b860b560b1608160b4506150a3b8b375b0758173807387538653715363526052753250325481 box30493_8_gram48_run0_eq (box30493_8_gram48_run32_eq)

def box30493_8_gram48 : Tree 12 := .close 34 0x821081baa185a5b3b860b560b16081baa3b8a185b375b075b1a4a5b3a1b3b860b560b1608160b4506150a3b8b375b0758173807387538653715363526052753250325481
private theorem box30493_8_gram48_checked : box30493_8_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram48_run (by decide +kernel)

def box30493_8_gram46 : Tree 12 := .split 56 0x84bab560b160b4505481b86084baa3b8b375b075b4505481b860b56084bab450b075548184ba4031b860b560b45043925481423184bab075b860b560b450b07554814031b56081608650b075817380738753849243929832753271204210825375626052763270325032423140313120 3 5 (-108894364977537) box30493_8_gram47 box30493_8_gram48
private theorem box30493_8_gram46_checked : box30493_8_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram46_run box30493_8_gram46_left_eq box30493_8_gram46_right_eq box30493_8_gram47_checked box30493_8_gram48_checked

private def box30493_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram45_right.bind (run row30493Orientation.signs 32 0xb0a880a6a061a6b0b860a0b8b0a8a086a063a061a6b0b8a0b075a0414031a680a1b3a083b1534392b560b160a3b8b375b0754231b860b5608650b075807387534392607275626152763250616153215363527032503242313120))).map Grid.toRows)
private def box30493_8_gram49_run0 : Option (Grid 12) := box30493_8_gram49_run0Rows.map Grid.ofRows
private theorem box30493_8_gram49_run0_eq : (box30493_8_gram45_right.bind (run row30493Orientation.signs 32 0xb0a880a6a061a6b0b860a0b8b0a8a086a063a061a6b0b8a0b075a0414031a680a1b3a083b1534392b560b160a3b8b375b0754231b860b5608650b075807387534392607275626152763250616153215363527032503242313120)) = box30493_8_gram49_run0 := by decide +kernel

private def box30493_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram49_run0.bind (run row30493Orientation.signs 13 0xb0a880a6a061a6b0b860a0b8b0a8a086a063a061a6b0b8a0b075))).map Grid.toRows)
private def box30493_8_gram49_run32 : Option (Grid 12) := box30493_8_gram49_run32Rows.map Grid.ofRows
private theorem box30493_8_gram49_run32_eq : (box30493_8_gram49_run0.bind (run row30493Orientation.signs 13 0xb0a880a6a061a6b0b860a0b8b0a8a086a063a061a6b0b8a0b075)) = box30493_8_gram49_run32 := by decide +kernel

private theorem box30493_8_gram49_run : box30493_8_gram45_right.bind (run row30493Orientation.signs 45 0xb0a880a6a061a6b0b860a0b8b0a8a086a063a061a6b0b8a0b075a0414031a680a1b3a083b1534392b560b160a3b8b375b0754231b860b5608650b075807387534392607275626152763250616153215363527032503242313120) = box30493_8_gram49_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0xb0a880a6a061a6b0b860a0b8b0a8a086a063a061a6b0b8a0b075a0414031a680a1b3a083b1534392b560b160a3b8b375b0754231b860b5608650b075807387534392607275626152763250616153215363527032503242313120 box30493_8_gram49_run0_eq (box30493_8_gram49_run32_eq)

def box30493_8_gram49 : Tree 12 := .close 45 0xb0a880a6a061a6b0b860a0b8b0a8a086a063a061a6b0b8a0b075a0414031a680a1b3a083b1534392b560b160a3b8b375b0754231b860b5608650b075807387534392607275626152763250616153215363527032503242313120
private theorem box30493_8_gram49_checked : box30493_8_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram49_run (by decide +kernel)

def box30493_8_gram45 : Tree 12 := .split 5 0x61527650215363525032 2 3 (85784143489685) box30493_8_gram46 box30493_8_gram49
private theorem box30493_8_gram45_checked : box30493_8_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram45_run box30493_8_gram45_left_eq box30493_8_gram45_right_eq box30493_8_gram46_checked box30493_8_gram49_checked

private theorem box30493_8_gram50_run : box30493_8_gram44_right.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram44_right :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram44_right

private def box30493_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram44_right 0 0 2 3 (85784143489685) false).map Grid.toRows)
private def box30493_8_gram50_left : Option (Grid 12) := box30493_8_gram50_leftRows.map Grid.ofRows
private theorem box30493_8_gram50_left_eq : splitChild? row30493Orientation.signs box30493_8_gram44_right 0 0 2 3 (85784143489685) false = box30493_8_gram50_left := by decide +kernel

private def box30493_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram44_right 0 0 2 3 (85784143489685) true).map Grid.toRows)
private def box30493_8_gram50_right : Option (Grid 12) := box30493_8_gram50_rightRows.map Grid.ofRows
private theorem box30493_8_gram50_right_eq : splitChild? row30493Orientation.signs box30493_8_gram44_right 0 0 2 3 (85784143489685) true = box30493_8_gram50_right := by decide +kernel

private def box30493_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram50_left.bind (run row30493Orientation.signs 3 0x215070325032))).map Grid.toRows)
private def box30493_8_gram51_run0 : Option (Grid 12) := box30493_8_gram51_run0Rows.map Grid.ofRows
private theorem box30493_8_gram51_run0_eq : (box30493_8_gram50_left.bind (run row30493Orientation.signs 3 0x215070325032)) = box30493_8_gram51_run0 := by decide +kernel

private theorem box30493_8_gram51_run : box30493_8_gram50_left.bind (run row30493Orientation.signs 3 0x215070325032) = box30493_8_gram51_run0 :=
  box30493_8_gram51_run0_eq

private def box30493_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram51_run0 0 0 3 5 (-97339254233611) false).map Grid.toRows)
private def box30493_8_gram51_left : Option (Grid 12) := box30493_8_gram51_leftRows.map Grid.ofRows
private theorem box30493_8_gram51_left_eq : splitChild? row30493Orientation.signs box30493_8_gram51_run0 0 0 3 5 (-97339254233611) false = box30493_8_gram51_left := by decide +kernel

private def box30493_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram51_run0 0 0 3 5 (-97339254233611) true).map Grid.toRows)
private def box30493_8_gram51_right : Option (Grid 12) := box30493_8_gram51_rightRows.map Grid.ofRows
private theorem box30493_8_gram51_right_eq : splitChild? row30493Orientation.signs box30493_8_gram51_run0 0 0 3 5 (-97339254233611) true = box30493_8_gram51_right := by decide +kernel

private def box30493_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram51_left.bind (run row30493Orientation.signs 24 0x821081bab1a8a185a5b38173b560b16071203120a3b8b375b075b860b5608160b0758073875386536352605275325032))).map Grid.toRows)
private def box30493_8_gram52_run0 : Option (Grid 12) := box30493_8_gram52_run0Rows.map Grid.ofRows
private theorem box30493_8_gram52_run0_eq : (box30493_8_gram51_left.bind (run row30493Orientation.signs 24 0x821081bab1a8a185a5b38173b560b16071203120a3b8b375b075b860b5608160b0758073875386536352605275325032)) = box30493_8_gram52_run0 := by decide +kernel

private theorem box30493_8_gram52_run : box30493_8_gram51_left.bind (run row30493Orientation.signs 24 0x821081bab1a8a185a5b38173b560b16071203120a3b8b375b075b860b5608160b0758073875386536352605275325032) = box30493_8_gram52_run0 :=
  box30493_8_gram52_run0_eq

def box30493_8_gram52 : Tree 12 := .close 24 0x821081bab1a8a185a5b38173b560b16071203120a3b8b375b075b860b5608160b0758073875386536352605275325032
private theorem box30493_8_gram52_checked : box30493_8_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram52_run (by decide +kernel)

private def box30493_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram51_right.bind (run row30493Orientation.signs 32 0x821081baa185b175b194a5b38173b953b860b560816071203120a3b8b3759175b07597839832b860b56021507120b075807398639563875386536352605275325032))).map Grid.toRows)
private def box30493_8_gram53_run0 : Option (Grid 12) := box30493_8_gram53_run0Rows.map Grid.ofRows
private theorem box30493_8_gram53_run0_eq : (box30493_8_gram51_right.bind (run row30493Orientation.signs 32 0x821081baa185b175b194a5b38173b953b860b560816071203120a3b8b3759175b07597839832b860b56021507120b075807398639563875386536352605275325032)) = box30493_8_gram53_run0 := by decide +kernel

private def box30493_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram53_run0.bind (run row30493Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30493_8_gram53_run32 : Option (Grid 12) := box30493_8_gram53_run32Rows.map Grid.ofRows
private theorem box30493_8_gram53_run32_eq : (box30493_8_gram53_run0.bind (run row30493Orientation.signs 1 0x8210)) = box30493_8_gram53_run32 := by decide +kernel

private theorem box30493_8_gram53_run : box30493_8_gram51_right.bind (run row30493Orientation.signs 33 0x821081baa185b175b194a5b38173b953b860b560816071203120a3b8b3759175b07597839832b860b56021507120b075807398639563875386536352605275325032) = box30493_8_gram53_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x821081baa185b175b194a5b38173b953b860b560816071203120a3b8b3759175b07597839832b860b56021507120b075807398639563875386536352605275325032 box30493_8_gram53_run0_eq (box30493_8_gram53_run32_eq)

def box30493_8_gram53 : Tree 12 := .close 33 0x821081baa185b175b194a5b38173b953b860b560816071203120a3b8b3759175b07597839832b860b56021507120b075807398639563875386536352605275325032
private theorem box30493_8_gram53_checked : box30493_8_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram53_run (by decide +kernel)

def box30493_8_gram51 : Tree 12 := .split 3 0x215070325032 3 5 (-97339254233611) box30493_8_gram52 box30493_8_gram53
private theorem box30493_8_gram51_checked : box30493_8_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram51_run box30493_8_gram51_left_eq box30493_8_gram51_right_eq box30493_8_gram52_checked box30493_8_gram53_checked

private def box30493_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram50_right.bind (run row30493Orientation.signs 4 0x4031312021537032))).map Grid.toRows)
private def box30493_8_gram54_run0 : Option (Grid 12) := box30493_8_gram54_run0Rows.map Grid.ofRows
private theorem box30493_8_gram54_run0_eq : (box30493_8_gram50_right.bind (run row30493Orientation.signs 4 0x4031312021537032)) = box30493_8_gram54_run0 := by decide +kernel

private theorem box30493_8_gram54_run : box30493_8_gram50_right.bind (run row30493Orientation.signs 4 0x4031312021537032) = box30493_8_gram54_run0 :=
  box30493_8_gram54_run0_eq

private def box30493_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram54_run0 0 0 3 5 (-97339254233611) false).map Grid.toRows)
private def box30493_8_gram54_left : Option (Grid 12) := box30493_8_gram54_leftRows.map Grid.ofRows
private theorem box30493_8_gram54_left_eq : splitChild? row30493Orientation.signs box30493_8_gram54_run0 0 0 3 5 (-97339254233611) false = box30493_8_gram54_left := by decide +kernel

private def box30493_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram54_run0 0 0 3 5 (-97339254233611) true).map Grid.toRows)
private def box30493_8_gram54_right : Option (Grid 12) := box30493_8_gram54_rightRows.map Grid.ofRows
private theorem box30493_8_gram54_right_eq : splitChild? row30493Orientation.signs box30493_8_gram54_run0 0 0 3 5 (-97339254233611) true = box30493_8_gram54_right := by decide +kernel

private def box30493_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram54_left.bind (run row30493Orientation.signs 22 0x821081bab1a8a185a5b38173b1607120a3b8b375b075b860b5608160b0758073875386536352605275325032))).map Grid.toRows)
private def box30493_8_gram55_run0 : Option (Grid 12) := box30493_8_gram55_run0Rows.map Grid.ofRows
private theorem box30493_8_gram55_run0_eq : (box30493_8_gram54_left.bind (run row30493Orientation.signs 22 0x821081bab1a8a185a5b38173b1607120a3b8b375b075b860b5608160b0758073875386536352605275325032)) = box30493_8_gram55_run0 := by decide +kernel

private theorem box30493_8_gram55_run : box30493_8_gram54_left.bind (run row30493Orientation.signs 22 0x821081bab1a8a185a5b38173b1607120a3b8b375b075b860b5608160b0758073875386536352605275325032) = box30493_8_gram55_run0 :=
  box30493_8_gram55_run0_eq

def box30493_8_gram55 : Tree 12 := .close 22 0x821081bab1a8a185a5b38173b1607120a3b8b375b075b860b5608160b0758073875386536352605275325032
private theorem box30493_8_gram55_checked : box30493_8_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram55_run (by decide +kernel)

private def box30493_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram54_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b38173b480b560712084baa3b8b1a8b496b975b375b075b860b560816021506410b075978380739863956398538753865363526052953275325032))).map Grid.toRows)
private def box30493_8_gram56_run0 : Option (Grid 12) := box30493_8_gram56_run0Rows.map Grid.ofRows
private theorem box30493_8_gram56_run0_eq : (box30493_8_gram54_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b38173b480b560712084baa3b8b1a8b496b975b375b075b860b560816021506410b075978380739863956398538753865363526052953275325032)) = box30493_8_gram56_run0 := by decide +kernel

private def box30493_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram56_run0.bind (run row30493Orientation.signs 3 0x81baa185b175))).map Grid.toRows)
private def box30493_8_gram56_run32 : Option (Grid 12) := box30493_8_gram56_run32Rows.map Grid.ofRows
private theorem box30493_8_gram56_run32_eq : (box30493_8_gram56_run0.bind (run row30493Orientation.signs 3 0x81baa185b175)) = box30493_8_gram56_run32 := by decide +kernel

private theorem box30493_8_gram56_run : box30493_8_gram54_right.bind (run row30493Orientation.signs 35 0x81baa185b175b1a4a5b3a1b38173b480b560712084baa3b8b1a8b496b975b375b075b860b560816021506410b075978380739863956398538753865363526052953275325032) = box30493_8_gram56_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x81baa185b175b1a4a5b3a1b38173b480b560712084baa3b8b1a8b496b975b375b075b860b560816021506410b075978380739863956398538753865363526052953275325032 box30493_8_gram56_run0_eq (box30493_8_gram56_run32_eq)

def box30493_8_gram56 : Tree 12 := .close 35 0x81baa185b175b1a4a5b3a1b38173b480b560712084baa3b8b1a8b496b975b375b075b860b560816021506410b075978380739863956398538753865363526052953275325032
private theorem box30493_8_gram56_checked : box30493_8_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram56_run (by decide +kernel)

def box30493_8_gram54 : Tree 12 := .split 4 0x4031312021537032 3 5 (-97339254233611) box30493_8_gram55 box30493_8_gram56
private theorem box30493_8_gram54_checked : box30493_8_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram54_run box30493_8_gram54_left_eq box30493_8_gram54_right_eq box30493_8_gram55_checked box30493_8_gram56_checked

def box30493_8_gram50 : Tree 12 := .split 0 0x0 2 3 (85784143489685) box30493_8_gram51 box30493_8_gram54
private theorem box30493_8_gram50_checked : box30493_8_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram50_run box30493_8_gram50_left_eq box30493_8_gram50_right_eq box30493_8_gram51_checked box30493_8_gram54_checked

def box30493_8_gram44 : Tree 12 := .split 1 0x8720 3 5 (-103116809605574) box30493_8_gram45 box30493_8_gram50
private theorem box30493_8_gram44_checked : box30493_8_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram44_run box30493_8_gram44_left_eq box30493_8_gram44_right_eq box30493_8_gram45_checked box30493_8_gram50_checked

def box30493_8_gram28 : Tree 12 := .split 0 0x0 2 3 (80006588117722) box30493_8_gram29 box30493_8_gram44
theorem box30493_8_gram28_checked : box30493_8_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram28_run box30493_8_gram28_left_eq box30493_8_gram28_right_eq box30493_8_gram29_checked box30493_8_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
