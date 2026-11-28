module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

/-! # Gram checks for row 30493 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram20_left.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_11_gram21_run0 : Option (Grid 12) := box30493_11_gram21_run0Rows.map Grid.ofRows
private theorem box30493_11_gram21_run0_eq : (box30493_11_gram20_left.bind (run row30493Orientation.signs 1 0x2153)) = box30493_11_gram21_run0 := by decide +kernel

private theorem box30493_11_gram21_run : box30493_11_gram20_left.bind (run row30493Orientation.signs 1 0x2153) = box30493_11_gram21_run0 :=
  box30493_11_gram21_run0_eq

private def box30493_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram21_run0 0 0 2 3 (73648891120961) false).map Grid.toRows)
private def box30493_11_gram21_left : Option (Grid 12) := box30493_11_gram21_leftRows.map Grid.ofRows
private theorem box30493_11_gram21_left_eq : splitChild? row30493Orientation.signs box30493_11_gram21_run0 0 0 2 3 (73648891120961) false = box30493_11_gram21_left := by decide +kernel

private def box30493_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram21_run0 0 0 2 3 (73648891120961) true).map Grid.toRows)
private def box30493_11_gram21_right : Option (Grid 12) := box30493_11_gram21_rightRows.map Grid.ofRows
private theorem box30493_11_gram21_right_eq : splitChild? row30493Orientation.signs box30493_11_gram21_run0 0 0 2 3 (73648891120961) true = box30493_11_gram21_right := by decide +kernel

private def box30493_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram21_left.bind (run row30493Orientation.signs 6 0x872075207120b36270325032))).map Grid.toRows)
private def box30493_11_gram22_run0 : Option (Grid 12) := box30493_11_gram22_run0Rows.map Grid.ofRows
private theorem box30493_11_gram22_run0_eq : (box30493_11_gram21_left.bind (run row30493Orientation.signs 6 0x872075207120b36270325032)) = box30493_11_gram22_run0 := by decide +kernel

private theorem box30493_11_gram22_run : box30493_11_gram21_left.bind (run row30493Orientation.signs 6 0x872075207120b36270325032) = box30493_11_gram22_run0 :=
  box30493_11_gram22_run0_eq

private def box30493_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram22_run0 0 0 3 5 (-111148381475384) false).map Grid.toRows)
private def box30493_11_gram22_left : Option (Grid 12) := box30493_11_gram22_leftRows.map Grid.ofRows
private theorem box30493_11_gram22_left_eq : splitChild? row30493Orientation.signs box30493_11_gram22_run0 0 0 3 5 (-111148381475384) false = box30493_11_gram22_left := by decide +kernel

private def box30493_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram22_run0 0 0 3 5 (-111148381475384) true).map Grid.toRows)
private def box30493_11_gram22_right : Option (Grid 12) := box30493_11_gram22_rightRows.map Grid.ofRows
private theorem box30493_11_gram22_right_eq : splitChild? row30493Orientation.signs box30493_11_gram22_run0 0 0 3 5 (-111148381475384) true = box30493_11_gram22_right := by decide +kernel

private def box30493_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram22_left.bind (run row30493Orientation.signs 32 0xb375b075a2b3a382b560b075a2b3a382b560b230b375b075a2b3b560b230a3b8b375b075a283b253b860b560b230a3b8b375b0759853b860b5608650b0758073956387538653825371536352605275325032))).map Grid.toRows)
private def box30493_11_gram23_run0 : Option (Grid 12) := box30493_11_gram23_run0Rows.map Grid.ofRows
private theorem box30493_11_gram23_run0_eq : (box30493_11_gram22_left.bind (run row30493Orientation.signs 32 0xb375b075a2b3a382b560b075a2b3a382b560b230b375b075a2b3b560b230a3b8b375b075a283b253b860b560b230a3b8b375b0759853b860b5608650b0758073956387538653825371536352605275325032)) = box30493_11_gram23_run0 := by decide +kernel

private def box30493_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram23_run0.bind (run row30493Orientation.signs 9 0xb375b075a2b3a382b560b075a2b3a382b560))).map Grid.toRows)
private def box30493_11_gram23_run32 : Option (Grid 12) := box30493_11_gram23_run32Rows.map Grid.ofRows
private theorem box30493_11_gram23_run32_eq : (box30493_11_gram23_run0.bind (run row30493Orientation.signs 9 0xb375b075a2b3a382b560b075a2b3a382b560)) = box30493_11_gram23_run32 := by decide +kernel

private theorem box30493_11_gram23_run : box30493_11_gram22_left.bind (run row30493Orientation.signs 41 0xb375b075a2b3a382b560b075a2b3a382b560b230b375b075a2b3b560b230a3b8b375b075a283b253b860b560b230a3b8b375b0759853b860b5608650b0758073956387538653825371536352605275325032) = box30493_11_gram23_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0xb375b075a2b3a382b560b075a2b3a382b560b230b375b075a2b3b560b230a3b8b375b075a283b253b860b560b230a3b8b375b0759853b860b5608650b0758073956387538653825371536352605275325032 box30493_11_gram23_run0_eq (box30493_11_gram23_run32_eq)

private def box30493_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram23_run32 0 0 2 3 (68833599049375) false).map Grid.toRows)
private def box30493_11_gram23_left : Option (Grid 12) := box30493_11_gram23_leftRows.map Grid.ofRows
private theorem box30493_11_gram23_left_eq : splitChild? row30493Orientation.signs box30493_11_gram23_run32 0 0 2 3 (68833599049375) false = box30493_11_gram23_left := by decide +kernel

private def box30493_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram23_run32 0 0 2 3 (68833599049375) true).map Grid.toRows)
private def box30493_11_gram23_right : Option (Grid 12) := box30493_11_gram23_rightRows.map Grid.ofRows
private theorem box30493_11_gram23_right_eq : splitChild? row30493Orientation.signs box30493_11_gram23_run32 0 0 2 3 (68833599049375) true = box30493_11_gram23_right := by decide +kernel

private def box30493_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram23_left.bind (run row30493Orientation.signs 1 0x7320))).map Grid.toRows)
private def box30493_11_gram24_run0 : Option (Grid 12) := box30493_11_gram24_run0Rows.map Grid.ofRows
private theorem box30493_11_gram24_run0_eq : (box30493_11_gram23_left.bind (run row30493Orientation.signs 1 0x7320)) = box30493_11_gram24_run0 := by decide +kernel

private theorem box30493_11_gram24_run : box30493_11_gram23_left.bind (run row30493Orientation.signs 1 0x7320) = box30493_11_gram24_run0 :=
  box30493_11_gram24_run0_eq

def box30493_11_gram24 : Tree 12 := .close 1 0x7320
private theorem box30493_11_gram24_checked : box30493_11_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram24_run (by decide +kernel)

private def box30493_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram23_right.bind (run row30493Orientation.signs 32 0x81baa194a1b3b1a3a982a3829832a280b860b160a0b892869185b3753175b075a2b38173b263a3829832a0414031b860b560b23071209286b3753175b075a2b3a1b39853b2534392a3824231b560b1608160865061502150b23071209286b375b1753175b075a2b380739563b263a2638753865382532153a382635260529532753270325032b560b230))).map Grid.toRows)
private def box30493_11_gram25_run0 : Option (Grid 12) := box30493_11_gram25_run0Rows.map Grid.ofRows
private theorem box30493_11_gram25_run0_eq : (box30493_11_gram23_right.bind (run row30493Orientation.signs 32 0x81baa194a1b3b1a3a982a3829832a280b860b160a0b892869185b3753175b075a2b38173b263a3829832a0414031b860b560b23071209286b3753175b075a2b3a1b39853b2534392a3824231b560b1608160865061502150b23071209286b375b1753175b075a2b380739563b263a2638753865382532153a382635260529532753270325032b560b230)) = box30493_11_gram25_run0 := by decide +kernel

private def box30493_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram25_run0.bind (run row30493Orientation.signs 32 0x81baa194a1b3b1a3a982a3829832a280b860b160a0b892869185b3753175b075a2b38173b263a3829832a0414031b860b560b23071209286b3753175b075a2b3a1b39853b2534392a382))).map Grid.toRows)
private def box30493_11_gram25_run32 : Option (Grid 12) := box30493_11_gram25_run32Rows.map Grid.ofRows
private theorem box30493_11_gram25_run32_eq : (box30493_11_gram25_run0.bind (run row30493Orientation.signs 32 0x81baa194a1b3b1a3a982a3829832a280b860b160a0b892869185b3753175b075a2b38173b263a3829832a0414031b860b560b23071209286b3753175b075a2b3a1b39853b2534392a382)) = box30493_11_gram25_run32 := by decide +kernel

private def box30493_11_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram25_run32.bind (run row30493Orientation.signs 5 0x81baa194a1b3b1a3a982))).map Grid.toRows)
private def box30493_11_gram25_run64 : Option (Grid 12) := box30493_11_gram25_run64Rows.map Grid.ofRows
private theorem box30493_11_gram25_run64_eq : (box30493_11_gram25_run32.bind (run row30493Orientation.signs 5 0x81baa194a1b3b1a3a982)) = box30493_11_gram25_run64 := by decide +kernel

private theorem box30493_11_gram25_run : box30493_11_gram23_right.bind (run row30493Orientation.signs 69 0x81baa194a1b3b1a3a982a3829832a280b860b160a0b892869185b3753175b075a2b38173b263a3829832a0414031b860b560b23071209286b3753175b075a2b3a1b39853b2534392a3824231b560b1608160865061502150b23071209286b375b1753175b075a2b380739563b263a2638753865382532153a382635260529532753270325032b560b230) = box30493_11_gram25_run64 :=
  run_from_eq row30493Orientation.signs 32 37 0x81baa194a1b3b1a3a982a3829832a280b860b160a0b892869185b3753175b075a2b38173b263a3829832a0414031b860b560b23071209286b3753175b075a2b3a1b39853b2534392a3824231b560b1608160865061502150b23071209286b375b1753175b075a2b380739563b263a2638753865382532153a382635260529532753270325032b560b230 box30493_11_gram25_run0_eq (run_from_eq row30493Orientation.signs 32 5 0x81baa194a1b3b1a3a982a3829832a280b860b160a0b892869185b3753175b075a2b38173b263a3829832a0414031b860b560b23071209286b3753175b075a2b3a1b39853b2534392a382 box30493_11_gram25_run32_eq (box30493_11_gram25_run64_eq))

def box30493_11_gram25 : Tree 12 := .close 69 0x81baa194a1b3b1a3a982a3829832a280b860b160a0b892869185b3753175b075a2b38173b263a3829832a0414031b860b560b23071209286b3753175b075a2b3a1b39853b2534392a3824231b560b1608160865061502150b23071209286b375b1753175b075a2b380739563b263a2638753865382532153a382635260529532753270325032b560b230
private theorem box30493_11_gram25_checked : box30493_11_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram25_run (by decide +kernel)

def box30493_11_gram23 : Tree 12 := .split 41 0xb375b075a2b3a382b560b075a2b3a382b560b230b375b075a2b3b560b230a3b8b375b075a283b253b860b560b230a3b8b375b0759853b860b5608650b0758073956387538653825371536352605275325032 2 3 (68833599049375) box30493_11_gram24 box30493_11_gram25
private theorem box30493_11_gram23_checked : box30493_11_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram23_run box30493_11_gram23_left_eq box30493_11_gram23_right_eq box30493_11_gram24_checked box30493_11_gram25_checked

private def box30493_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram22_right.bind (run row30493Orientation.signs 9 0xa283a3b8b860b375b0758653635260527532))).map Grid.toRows)
private def box30493_11_gram26_run0 : Option (Grid 12) := box30493_11_gram26_run0Rows.map Grid.ofRows
private theorem box30493_11_gram26_run0_eq : (box30493_11_gram22_right.bind (run row30493Orientation.signs 9 0xa283a3b8b860b375b0758653635260527532)) = box30493_11_gram26_run0 := by decide +kernel

private theorem box30493_11_gram26_run : box30493_11_gram22_right.bind (run row30493Orientation.signs 9 0xa283a3b8b860b375b0758653635260527532) = box30493_11_gram26_run0 :=
  box30493_11_gram26_run0_eq

private def box30493_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram26_run0 0 0 2 3 (68833599049375) false).map Grid.toRows)
private def box30493_11_gram26_left : Option (Grid 12) := box30493_11_gram26_leftRows.map Grid.ofRows
private theorem box30493_11_gram26_left_eq : splitChild? row30493Orientation.signs box30493_11_gram26_run0 0 0 2 3 (68833599049375) false = box30493_11_gram26_left := by decide +kernel

private def box30493_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram26_run0 0 0 2 3 (68833599049375) true).map Grid.toRows)
private def box30493_11_gram26_right : Option (Grid 12) := box30493_11_gram26_rightRows.map Grid.ofRows
private theorem box30493_11_gram26_right_eq : splitChild? row30493Orientation.signs box30493_11_gram26_run0 0 0 2 3 (68833599049375) true = box30493_11_gram26_right := by decide +kernel

private def box30493_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram26_left.bind (run row30493Orientation.signs 1 0x7320))).map Grid.toRows)
private def box30493_11_gram27_run0 : Option (Grid 12) := box30493_11_gram27_run0Rows.map Grid.ofRows
private theorem box30493_11_gram27_run0_eq : (box30493_11_gram26_left.bind (run row30493Orientation.signs 1 0x7320)) = box30493_11_gram27_run0 := by decide +kernel

private theorem box30493_11_gram27_run : box30493_11_gram26_left.bind (run row30493Orientation.signs 1 0x7320) = box30493_11_gram27_run0 :=
  box30493_11_gram27_run0_eq

def box30493_11_gram27 : Tree 12 := .close 1 0x7320
private theorem box30493_11_gram27_checked : box30493_11_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram27_run (by decide +kernel)

private def box30493_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram26_right.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3a982a3829832a231b160a3b892869185b375b1756175b075a2b3a1b381739832b860b560b1608160b23071203120a3b89286b276b3756175b0759853b860b560865076502150b0758073956387538653825363526052983276329532753270325032))).map Grid.toRows)
private def box30493_11_gram28_run0 : Option (Grid 12) := box30493_11_gram28_run0Rows.map Grid.ofRows
private theorem box30493_11_gram28_run0_eq : (box30493_11_gram26_right.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3a982a3829832a231b160a3b892869185b375b1756175b075a2b3a1b381739832b860b560b1608160b23071203120a3b89286b276b3756175b0759853b860b560865076502150b0758073956387538653825363526052983276329532753270325032)) = box30493_11_gram28_run0 := by decide +kernel

private def box30493_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram28_run0.bind (run row30493Orientation.signs 22 0x31ba319691a4a194a1b3a982a3829832a231b160a3b892869185b375b1756175b075a2b3a1b381739832b860))).map Grid.toRows)
private def box30493_11_gram28_run32 : Option (Grid 12) := box30493_11_gram28_run32Rows.map Grid.ofRows
private theorem box30493_11_gram28_run32_eq : (box30493_11_gram28_run0.bind (run row30493Orientation.signs 22 0x31ba319691a4a194a1b3a982a3829832a231b160a3b892869185b375b1756175b075a2b3a1b381739832b860)) = box30493_11_gram28_run32 := by decide +kernel

private theorem box30493_11_gram28_run : box30493_11_gram26_right.bind (run row30493Orientation.signs 54 0x31ba319691a4a194a1b3a982a3829832a231b160a3b892869185b375b1756175b075a2b3a1b381739832b860b560b1608160b23071203120a3b89286b276b3756175b0759853b860b560865076502150b0758073956387538653825363526052983276329532753270325032) = box30493_11_gram28_run32 :=
  run_from_eq row30493Orientation.signs 32 22 0x31ba319691a4a194a1b3a982a3829832a231b160a3b892869185b375b1756175b075a2b3a1b381739832b860b560b1608160b23071203120a3b89286b276b3756175b0759853b860b560865076502150b0758073956387538653825363526052983276329532753270325032 box30493_11_gram28_run0_eq (box30493_11_gram28_run32_eq)

def box30493_11_gram28 : Tree 12 := .close 54 0x31ba319691a4a194a1b3a982a3829832a231b160a3b892869185b375b1756175b075a2b3a1b381739832b860b560b1608160b23071203120a3b89286b276b3756175b0759853b860b560865076502150b0758073956387538653825363526052983276329532753270325032
private theorem box30493_11_gram28_checked : box30493_11_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram28_run (by decide +kernel)

def box30493_11_gram26 : Tree 12 := .split 9 0xa283a3b8b860b375b0758653635260527532 2 3 (68833599049375) box30493_11_gram27 box30493_11_gram28
private theorem box30493_11_gram26_checked : box30493_11_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram26_run box30493_11_gram26_left_eq box30493_11_gram26_right_eq box30493_11_gram27_checked box30493_11_gram28_checked

def box30493_11_gram22 : Tree 12 := .split 6 0x872075207120b36270325032 3 5 (-111148381475384) box30493_11_gram23 box30493_11_gram26
private theorem box30493_11_gram22_checked : box30493_11_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram22_run box30493_11_gram22_left_eq box30493_11_gram22_right_eq box30493_11_gram23_checked box30493_11_gram26_checked

private def box30493_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram21_right.bind (run row30493Orientation.signs 9 0x7562b36076508720b0752153763295325032))).map Grid.toRows)
private def box30493_11_gram29_run0 : Option (Grid 12) := box30493_11_gram29_run0Rows.map Grid.ofRows
private theorem box30493_11_gram29_run0_eq : (box30493_11_gram21_right.bind (run row30493Orientation.signs 9 0x7562b36076508720b0752153763295325032)) = box30493_11_gram29_run0 := by decide +kernel

private theorem box30493_11_gram29_run : box30493_11_gram21_right.bind (run row30493Orientation.signs 9 0x7562b36076508720b0752153763295325032) = box30493_11_gram29_run0 :=
  box30493_11_gram29_run0_eq

private def box30493_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram29_run0 0 0 3 5 (-111148381475384) false).map Grid.toRows)
private def box30493_11_gram29_left : Option (Grid 12) := box30493_11_gram29_leftRows.map Grid.ofRows
private theorem box30493_11_gram29_left_eq : splitChild? row30493Orientation.signs box30493_11_gram29_run0 0 0 3 5 (-111148381475384) false = box30493_11_gram29_left := by decide +kernel

private def box30493_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram29_run0 0 0 3 5 (-111148381475384) true).map Grid.toRows)
private def box30493_11_gram29_right : Option (Grid 12) := box30493_11_gram29_rightRows.map Grid.ofRows
private theorem box30493_11_gram29_right_eq : splitChild? row30493Orientation.signs box30493_11_gram29_run0 0 0 3 5 (-111148381475384) true = box30493_11_gram29_right := by decide +kernel

private def box30493_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram29_left.bind (run row30493Orientation.signs 5 0x75626152763221536352))).map Grid.toRows)
private def box30493_11_gram30_run0 : Option (Grid 12) := box30493_11_gram30_run0Rows.map Grid.ofRows
private theorem box30493_11_gram30_run0_eq : (box30493_11_gram29_left.bind (run row30493Orientation.signs 5 0x75626152763221536352)) = box30493_11_gram30_run0 := by decide +kernel

private theorem box30493_11_gram30_run : box30493_11_gram29_left.bind (run row30493Orientation.signs 5 0x75626152763221536352) = box30493_11_gram30_run0 :=
  box30493_11_gram30_run0_eq

private def box30493_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram30_run0 0 0 2 3 (78464183192547) false).map Grid.toRows)
private def box30493_11_gram30_left : Option (Grid 12) := box30493_11_gram30_leftRows.map Grid.ofRows
private theorem box30493_11_gram30_left_eq : splitChild? row30493Orientation.signs box30493_11_gram30_run0 0 0 2 3 (78464183192547) false = box30493_11_gram30_left := by decide +kernel

private def box30493_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram30_run0 0 0 2 3 (78464183192547) true).map Grid.toRows)
private def box30493_11_gram30_right : Option (Grid 12) := box30493_11_gram30_rightRows.map Grid.ofRows
private theorem box30493_11_gram30_right_eq : splitChild? row30493Orientation.signs box30493_11_gram30_run0 0 0 2 3 (78464183192547) true = box30493_11_gram30_right := by decide +kernel

private def box30493_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram30_left.bind (run row30493Orientation.signs 32 0x319663856185318591a4a982983286b0b8a0a2806180b860a160816081bab0a8a2869286a086b075a061a6b086b0b8a0a280b860b560b160a160b0a8a086a061a6b0a086a061a6b0b075a041b860b560a0b8b075a1b3a0834031b860b560b160a3b8b375b175b0758173985343924231b860b56086507120b0758073956387538653825343926352605275327032503242313120))).map Grid.toRows)
private def box30493_11_gram31_run0 : Option (Grid 12) := box30493_11_gram31_run0Rows.map Grid.ofRows
private theorem box30493_11_gram31_run0_eq : (box30493_11_gram30_left.bind (run row30493Orientation.signs 32 0x319663856185318591a4a982983286b0b8a0a2806180b860a160816081bab0a8a2869286a086b075a061a6b086b0b8a0a280b860b560b160a160b0a8a086a061a6b0a086a061a6b0b075a041b860b560a0b8b075a1b3a0834031b860b560b160a3b8b375b175b0758173985343924231b860b56086507120b0758073956387538653825343926352605275327032503242313120)) = box30493_11_gram31_run0 := by decide +kernel

private def box30493_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram31_run0.bind (run row30493Orientation.signs 32 0x319663856185318591a4a982983286b0b8a0a2806180b860a160816081bab0a8a2869286a086b075a061a6b086b0b8a0a280b860b560b160a160b0a8a086a061a6b0a086a061a6b0b075a041b860b560a0b8b075))).map Grid.toRows)
private def box30493_11_gram31_run32 : Option (Grid 12) := box30493_11_gram31_run32Rows.map Grid.ofRows
private theorem box30493_11_gram31_run32_eq : (box30493_11_gram31_run0.bind (run row30493Orientation.signs 32 0x319663856185318591a4a982983286b0b8a0a2806180b860a160816081bab0a8a2869286a086b075a061a6b086b0b8a0a280b860b560b160a160b0a8a086a061a6b0a086a061a6b0b075a041b860b560a0b8b075)) = box30493_11_gram31_run32 := by decide +kernel

private def box30493_11_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram31_run32.bind (run row30493Orientation.signs 10 0x319663856185318591a4a982983286b0b8a0a280))).map Grid.toRows)
private def box30493_11_gram31_run64 : Option (Grid 12) := box30493_11_gram31_run64Rows.map Grid.ofRows
private theorem box30493_11_gram31_run64_eq : (box30493_11_gram31_run32.bind (run row30493Orientation.signs 10 0x319663856185318591a4a982983286b0b8a0a280)) = box30493_11_gram31_run64 := by decide +kernel

private theorem box30493_11_gram31_run : box30493_11_gram30_left.bind (run row30493Orientation.signs 74 0x319663856185318591a4a982983286b0b8a0a2806180b860a160816081bab0a8a2869286a086b075a061a6b086b0b8a0a280b860b560b160a160b0a8a086a061a6b0a086a061a6b0b075a041b860b560a0b8b075a1b3a0834031b860b560b160a3b8b375b175b0758173985343924231b860b56086507120b0758073956387538653825343926352605275327032503242313120) = box30493_11_gram31_run64 :=
  run_from_eq row30493Orientation.signs 32 42 0x319663856185318591a4a982983286b0b8a0a2806180b860a160816081bab0a8a2869286a086b075a061a6b086b0b8a0a280b860b560b160a160b0a8a086a061a6b0a086a061a6b0b075a041b860b560a0b8b075a1b3a0834031b860b560b160a3b8b375b175b0758173985343924231b860b56086507120b0758073956387538653825343926352605275327032503242313120 box30493_11_gram31_run0_eq (run_from_eq row30493Orientation.signs 32 10 0x319663856185318591a4a982983286b0b8a0a2806180b860a160816081bab0a8a2869286a086b075a061a6b086b0b8a0a280b860b560b160a160b0a8a086a061a6b0a086a061a6b0b075a041b860b560a0b8b075 box30493_11_gram31_run32_eq (box30493_11_gram31_run64_eq))

def box30493_11_gram31 : Tree 12 := .close 74 0x319663856185318591a4a982983286b0b8a0a2806180b860a160816081bab0a8a2869286a086b075a061a6b086b0b8a0a280b860b560b160a160b0a8a086a061a6b0a086a061a6b0b075a041b860b560a0b8b075a1b3a0834031b860b560b160a3b8b375b175b0758173985343924231b860b56086507120b0758073956387538653825343926352605275327032503242313120
private theorem box30493_11_gram31_checked : box30493_11_gram31.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram31_run (by decide +kernel)

private def box30493_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram30_right.bind (run row30493Orientation.signs 32 0x81baa1b8b1a8a186a6b086b0b8a0a680b860b160b0a8b075a041a1b34031b860b560b160a3b8b375b175b07581738153b860b560865071203120b0758073875321536052753270325032))).map Grid.toRows)
private def box30493_11_gram32_run0 : Option (Grid 12) := box30493_11_gram32_run0Rows.map Grid.ofRows
private theorem box30493_11_gram32_run0_eq : (box30493_11_gram30_right.bind (run row30493Orientation.signs 32 0x81baa1b8b1a8a186a6b086b0b8a0a680b860b160b0a8b075a041a1b34031b860b560b160a3b8b375b175b07581738153b860b560865071203120b0758073875321536052753270325032)) = box30493_11_gram32_run0 := by decide +kernel

private def box30493_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram32_run0.bind (run row30493Orientation.signs 5 0x81baa1b8b1a8a186a6b0))).map Grid.toRows)
private def box30493_11_gram32_run32 : Option (Grid 12) := box30493_11_gram32_run32Rows.map Grid.ofRows
private theorem box30493_11_gram32_run32_eq : (box30493_11_gram32_run0.bind (run row30493Orientation.signs 5 0x81baa1b8b1a8a186a6b0)) = box30493_11_gram32_run32 := by decide +kernel

private theorem box30493_11_gram32_run : box30493_11_gram30_right.bind (run row30493Orientation.signs 37 0x81baa1b8b1a8a186a6b086b0b8a0a680b860b160b0a8b075a041a1b34031b860b560b160a3b8b375b175b07581738153b860b560865071203120b0758073875321536052753270325032) = box30493_11_gram32_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x81baa1b8b1a8a186a6b086b0b8a0a680b860b160b0a8b075a041a1b34031b860b560b160a3b8b375b175b07581738153b860b560865071203120b0758073875321536052753270325032 box30493_11_gram32_run0_eq (box30493_11_gram32_run32_eq)

def box30493_11_gram32 : Tree 12 := .close 37 0x81baa1b8b1a8a186a6b086b0b8a0a680b860b160b0a8b075a041a1b34031b860b560b160a3b8b375b175b07581738153b860b560865071203120b0758073875321536052753270325032
private theorem box30493_11_gram32_checked : box30493_11_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram32_run (by decide +kernel)

def box30493_11_gram30 : Tree 12 := .split 5 0x75626152763221536352 2 3 (78464183192547) box30493_11_gram31 box30493_11_gram32
private theorem box30493_11_gram30_checked : box30493_11_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram30_run box30493_11_gram30_left_eq box30493_11_gram30_right_eq box30493_11_gram31_checked box30493_11_gram32_checked

private def box30493_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram29_right.bind (run row30493Orientation.signs 7 0xb075b560b0755493605275325032))).map Grid.toRows)
private def box30493_11_gram33_run0 : Option (Grid 12) := box30493_11_gram33_run0Rows.map Grid.ofRows
private theorem box30493_11_gram33_run0_eq : (box30493_11_gram29_right.bind (run row30493Orientation.signs 7 0xb075b560b0755493605275325032)) = box30493_11_gram33_run0 := by decide +kernel

private theorem box30493_11_gram33_run : box30493_11_gram29_right.bind (run row30493Orientation.signs 7 0xb075b560b0755493605275325032) = box30493_11_gram33_run0 :=
  box30493_11_gram33_run0_eq

private def box30493_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram33_run0 0 0 2 3 (78464183192547) false).map Grid.toRows)
private def box30493_11_gram33_left : Option (Grid 12) := box30493_11_gram33_leftRows.map Grid.ofRows
private theorem box30493_11_gram33_left_eq : splitChild? row30493Orientation.signs box30493_11_gram33_run0 0 0 2 3 (78464183192547) false = box30493_11_gram33_left := by decide +kernel

private def box30493_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram33_run0 0 0 2 3 (78464183192547) true).map Grid.toRows)
private def box30493_11_gram33_right : Option (Grid 12) := box30493_11_gram33_rightRows.map Grid.ofRows
private theorem box30493_11_gram33_right_eq : splitChild? row30493Orientation.signs box30493_11_gram33_run0 0 0 2 3 (78464183192547) true = box30493_11_gram33_right := by decide +kernel

private def box30493_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram33_left.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3a3825481a041b860b560b160b450b23084ba4085b375b075a2b3a1b3a3825481b560b160b450b23084bab375b175b075a2b3b253a3825481b860b560b450b23084bab375b075a2b354814031b860b560b450b23084baa3b8b375b075a28343929732547142314031b860b560b450a3b874989286b2769185b075817398537453439298327632547142314031b860b56081606150712074869286b0757683807398639563985387538653745382534392635260527532703250324231b5603120))).map Grid.toRows)
private def box30493_11_gram34_run0 : Option (Grid 12) := box30493_11_gram34_run0Rows.map Grid.ofRows
private theorem box30493_11_gram34_run0_eq : (box30493_11_gram33_left.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3a3825481a041b860b560b160b450b23084ba4085b375b075a2b3a1b3a3825481b560b160b450b23084bab375b175b075a2b3b253a3825481b860b560b450b23084bab375b075a2b354814031b860b560b450b23084baa3b8b375b075a28343929732547142314031b860b560b450a3b874989286b2769185b075817398537453439298327632547142314031b860b56081606150712074869286b0757683807398639563985387538653745382534392635260527532703250324231b5603120)) = box30493_11_gram34_run0 := by decide +kernel

private def box30493_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram34_run0.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3a3825481a041b860b560b160b450b23084ba4085b375b075a2b3a1b3a3825481b560b160b450b23084bab375b175b075a2b3b253a3825481b860b560b450b23084bab375b075a2b354814031b860b560b450b23084baa3b8b375b075a28343929732547142314031b860b560b450a3b874989286b2769185b075817398537453))).map Grid.toRows)
private def box30493_11_gram34_run32 : Option (Grid 12) := box30493_11_gram34_run32Rows.map Grid.ofRows
private theorem box30493_11_gram34_run32_eq : (box30493_11_gram34_run0.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3a3825481a041b860b560b160b450b23084ba4085b375b075a2b3a1b3a3825481b560b160b450b23084bab375b175b075a2b3b253a3825481b860b560b450b23084bab375b075a2b354814031b860b560b450b23084baa3b8b375b075a28343929732547142314031b860b560b450a3b874989286b2769185b075817398537453)) = box30493_11_gram34_run32 := by decide +kernel

private def box30493_11_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram34_run32.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3a3825481a041b860b560b160b450b23084ba4085b375b075a2b3a1b3a3825481b560b160b450b23084bab375b175b075a2b3b253a3825481b860b560b450b230))).map Grid.toRows)
private def box30493_11_gram34_run64 : Option (Grid 12) := box30493_11_gram34_run64Rows.map Grid.ofRows
private theorem box30493_11_gram34_run64_eq : (box30493_11_gram34_run32.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3a3825481a041b860b560b160b450b23084ba4085b375b075a2b3a1b3a3825481b560b160b450b23084bab375b175b075a2b3b253a3825481b860b560b450b230)) = box30493_11_gram34_run64 := by decide +kernel

private def box30493_11_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram34_run64.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3))).map Grid.toRows)
private def box30493_11_gram34_run96 : Option (Grid 12) := box30493_11_gram34_run96Rows.map Grid.ofRows
private theorem box30493_11_gram34_run96_eq : (box30493_11_gram34_run64.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3)) = box30493_11_gram34_run96 := by decide +kernel

private def box30493_11_gram34_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram34_run96.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082))).map Grid.toRows)
private def box30493_11_gram34_run128 : Option (Grid 12) := box30493_11_gram34_run128Rows.map Grid.ofRows
private theorem box30493_11_gram34_run128_eq : (box30493_11_gram34_run96.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082)) = box30493_11_gram34_run128 := by decide +kernel

private def box30493_11_gram34_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram34_run128.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b8))).map Grid.toRows)
private def box30493_11_gram34_run160 : Option (Grid 12) := box30493_11_gram34_run160Rows.map Grid.ofRows
private theorem box30493_11_gram34_run160_eq : (box30493_11_gram34_run128.bind (run row30493Orientation.signs 32 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b8)) = box30493_11_gram34_run160 := by decide +kernel

private def box30493_11_gram34_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram34_run160.bind (run row30493Orientation.signs 20 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185))).map Grid.toRows)
private def box30493_11_gram34_run192 : Option (Grid 12) := box30493_11_gram34_run192Rows.map Grid.ofRows
private theorem box30493_11_gram34_run192_eq : (box30493_11_gram34_run160.bind (run row30493Orientation.signs 20 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185)) = box30493_11_gram34_run192 := by decide +kernel

private theorem box30493_11_gram34_run : box30493_11_gram33_left.bind (run row30493Orientation.signs 212 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3a3825481a041b860b560b160b450b23084ba4085b375b075a2b3a1b3a3825481b560b160b450b23084bab375b175b075a2b3b253a3825481b860b560b450b23084bab375b075a2b354814031b860b560b450b23084baa3b8b375b075a28343929732547142314031b860b560b450a3b874989286b2769185b075817398537453439298327632547142314031b860b56081606150712074869286b0757683807398639563985387538653745382534392635260527532703250324231b5603120) = box30493_11_gram34_run192 :=
  run_from_eq row30493Orientation.signs 32 180 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3a3825481a041b860b560b160b450b23084ba4085b375b075a2b3a1b3a3825481b560b160b450b23084bab375b175b075a2b3b253a3825481b860b560b450b23084bab375b075a2b354814031b860b560b450b23084baa3b8b375b075a28343929732547142314031b860b560b450a3b874989286b2769185b075817398537453439298327632547142314031b860b56081606150712074869286b0757683807398639563985387538653745382534392635260527532703250324231b5603120 box30493_11_gram34_run0_eq (run_from_eq row30493Orientation.signs 32 148 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3a3825481a041b860b560b160b450b23084ba4085b375b075a2b3a1b3a3825481b560b160b450b23084bab375b175b075a2b3b253a3825481b860b560b450b23084bab375b075a2b354814031b860b560b450b23084baa3b8b375b075a28343929732547142314031b860b560b450a3b874989286b2769185b075817398537453 box30493_11_gram34_run32_eq (run_from_eq row30493Orientation.signs 32 116 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3a3825481a041b860b560b160b450b23084ba4085b375b075a2b3a1b3a3825481b560b160b450b23084bab375b175b075a2b3b253a3825481b860b560b450b230 box30493_11_gram34_run64_eq (run_from_eq row30493Orientation.signs 32 84 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3 box30493_11_gram34_run96_eq (run_from_eq row30493Orientation.signs 32 52 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082 box30493_11_gram34_run128_eq (run_from_eq row30493Orientation.signs 32 20 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b8 box30493_11_gram34_run160_eq (box30493_11_gram34_run192_eq))))))

def box30493_11_gram34 : Tree 12 := .close 212 0xa194a16464934392a982438298426391a6b0a680a2804280641084bab4a84298a2869286a0869185b475b07591a4a194a964a1b3b1a364939563865384924392a982a382438240827432639195715471a041a6b0b8a0a680a2804280b860b5607450641084baa0b84298a286b475b375b07591a4a194a1b3b1a374538492a982a382438240825471a041a6b0b8a0a2804280b160a160745084baa0b84298a286b475745343824082a041a6b0b8a0a68054804280b860b560745084baa0b842984085b375b075a1b3a3825481a041b8a0b860b560b160b450421084ba74b54085b375b075a2b3a1b3a3825481a041b860b560b160b450b23084ba4085b375b075a2b3a1b3a3825481b560b160b450b23084bab375b175b075a2b3b253a3825481b860b560b450b23084bab375b075a2b354814031b860b560b450b23084baa3b8b375b075a28343929732547142314031b860b560b450a3b874989286b2769185b075817398537453439298327632547142314031b860b56081606150712074869286b0757683807398639563985387538653745382534392635260527532703250324231b5603120
private theorem box30493_11_gram34_checked : box30493_11_gram34.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram34_run (by decide +kernel)

private def box30493_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram33_right.bind (run row30493Orientation.signs 32 0x821081ba81a6a6b086b0b8a0a680b860b160a1608160b0a8a086a061a6b0b075a0414031b560a0b8a1b3a083a3b8b375b075b860b560b16061503120b0758073875386538253215343926352605275327032503242313120))).map Grid.toRows)
private def box30493_11_gram35_run0 : Option (Grid 12) := box30493_11_gram35_run0Rows.map Grid.ofRows
private theorem box30493_11_gram35_run0_eq : (box30493_11_gram33_right.bind (run row30493Orientation.signs 32 0x821081ba81a6a6b086b0b8a0a680b860b160a1608160b0a8a086a061a6b0b075a0414031b560a0b8a1b3a083a3b8b375b075b860b560b16061503120b0758073875386538253215343926352605275327032503242313120)) = box30493_11_gram35_run0 := by decide +kernel

private def box30493_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram35_run0.bind (run row30493Orientation.signs 12 0x821081ba81a6a6b086b0b8a0a680b860b160a1608160b0a8))).map Grid.toRows)
private def box30493_11_gram35_run32 : Option (Grid 12) := box30493_11_gram35_run32Rows.map Grid.ofRows
private theorem box30493_11_gram35_run32_eq : (box30493_11_gram35_run0.bind (run row30493Orientation.signs 12 0x821081ba81a6a6b086b0b8a0a680b860b160a1608160b0a8)) = box30493_11_gram35_run32 := by decide +kernel

private theorem box30493_11_gram35_run : box30493_11_gram33_right.bind (run row30493Orientation.signs 44 0x821081ba81a6a6b086b0b8a0a680b860b160a1608160b0a8a086a061a6b0b075a0414031b560a0b8a1b3a083a3b8b375b075b860b560b16061503120b0758073875386538253215343926352605275327032503242313120) = box30493_11_gram35_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x821081ba81a6a6b086b0b8a0a680b860b160a1608160b0a8a086a061a6b0b075a0414031b560a0b8a1b3a083a3b8b375b075b860b560b16061503120b0758073875386538253215343926352605275327032503242313120 box30493_11_gram35_run0_eq (box30493_11_gram35_run32_eq)

def box30493_11_gram35 : Tree 12 := .close 44 0x821081ba81a6a6b086b0b8a0a680b860b160a1608160b0a8a086a061a6b0b075a0414031b560a0b8a1b3a083a3b8b375b075b860b560b16061503120b0758073875386538253215343926352605275327032503242313120
private theorem box30493_11_gram35_checked : box30493_11_gram35.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram35_run (by decide +kernel)

def box30493_11_gram33 : Tree 12 := .split 7 0xb075b560b0755493605275325032 2 3 (78464183192547) box30493_11_gram34 box30493_11_gram35
private theorem box30493_11_gram33_checked : box30493_11_gram33.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram33_run box30493_11_gram33_left_eq box30493_11_gram33_right_eq box30493_11_gram34_checked box30493_11_gram35_checked

def box30493_11_gram29 : Tree 12 := .split 9 0x7562b36076508720b0752153763295325032 3 5 (-111148381475384) box30493_11_gram30 box30493_11_gram33
private theorem box30493_11_gram29_checked : box30493_11_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram29_run box30493_11_gram29_left_eq box30493_11_gram29_right_eq box30493_11_gram30_checked box30493_11_gram33_checked

def box30493_11_gram21 : Tree 12 := .split 1 0x2153 2 3 (73648891120961) box30493_11_gram22 box30493_11_gram29
theorem box30493_11_gram21_checked : box30493_11_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram21_run box30493_11_gram21_left_eq box30493_11_gram21_right_eq box30493_11_gram22_checked box30493_11_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
