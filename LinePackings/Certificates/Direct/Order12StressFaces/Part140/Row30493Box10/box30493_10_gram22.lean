module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

/-! # Gram checks for row 30493 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram21_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
private def box30493_10_gram22_run0 : Option (Grid 12) := box30493_10_gram22_run0Rows.map Grid.ofRows
private theorem box30493_10_gram22_run0_eq : (box30493_10_gram21_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_10_gram22_run0 := by decide +kernel

private theorem box30493_10_gram22_run : box30493_10_gram21_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_10_gram22_run0 :=
  box30493_10_gram22_run0_eq

private def box30493_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram22_run0 0 0 3 5 (-104663326036355) false).map Grid.toRows)
private def box30493_10_gram22_left : Option (Grid 12) := box30493_10_gram22_leftRows.map Grid.ofRows
private theorem box30493_10_gram22_left_eq : splitChild? row30493Orientation.signs box30493_10_gram22_run0 0 0 3 5 (-104663326036355) false = box30493_10_gram22_left := by decide +kernel

private def box30493_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram22_run0 0 0 3 5 (-104663326036355) true).map Grid.toRows)
private def box30493_10_gram22_right : Option (Grid 12) := box30493_10_gram22_rightRows.map Grid.ofRows
private theorem box30493_10_gram22_right_eq : splitChild? row30493Orientation.signs box30493_10_gram22_run0 0 0 3 5 (-104663326036355) true = box30493_10_gram22_right := by decide +kernel

private theorem box30493_10_gram23_run : box30493_10_gram22_left.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram22_left :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram22_left

private def box30493_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram22_left 0 0 2 3 (73348579527719) false).map Grid.toRows)
private def box30493_10_gram23_left : Option (Grid 12) := box30493_10_gram23_leftRows.map Grid.ofRows
private theorem box30493_10_gram23_left_eq : splitChild? row30493Orientation.signs box30493_10_gram22_left 0 0 2 3 (73348579527719) false = box30493_10_gram23_left := by decide +kernel

private def box30493_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram22_left 0 0 2 3 (73348579527719) true).map Grid.toRows)
private def box30493_10_gram23_right : Option (Grid 12) := box30493_10_gram23_rightRows.map Grid.ofRows
private theorem box30493_10_gram23_right_eq : splitChild? row30493Orientation.signs box30493_10_gram22_left 0 0 2 3 (73348579527719) true = box30493_10_gram23_right := by decide +kernel

private def box30493_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram23_left.bind (run row30493Orientation.signs 5 0xb3607520b07570325032))).map Grid.toRows)
private def box30493_10_gram24_run0 : Option (Grid 12) := box30493_10_gram24_run0Rows.map Grid.ofRows
private theorem box30493_10_gram24_run0_eq : (box30493_10_gram23_left.bind (run row30493Orientation.signs 5 0xb3607520b07570325032)) = box30493_10_gram24_run0 := by decide +kernel

private theorem box30493_10_gram24_run : box30493_10_gram23_left.bind (run row30493Orientation.signs 5 0xb3607520b07570325032) = box30493_10_gram24_run0 :=
  box30493_10_gram24_run0_eq

private def box30493_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram24_run0 0 0 3 5 (-110396012262934) false).map Grid.toRows)
private def box30493_10_gram24_left : Option (Grid 12) := box30493_10_gram24_leftRows.map Grid.ofRows
private theorem box30493_10_gram24_left_eq : splitChild? row30493Orientation.signs box30493_10_gram24_run0 0 0 3 5 (-110396012262934) false = box30493_10_gram24_left := by decide +kernel

private def box30493_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram24_run0 0 0 3 5 (-110396012262934) true).map Grid.toRows)
private def box30493_10_gram24_right : Option (Grid 12) := box30493_10_gram24_rightRows.map Grid.ofRows
private theorem box30493_10_gram24_right_eq : splitChild? row30493Orientation.signs box30493_10_gram24_run0 0 0 3 5 (-110396012262934) true = box30493_10_gram24_right := by decide +kernel

private def box30493_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram24_left.bind (run row30493Orientation.signs 32 0xa2b3a382b230b375b075a2b3a382b560b230b375b075a2b3b253b560b230a3b8b375b075a283b860b560a3b8b375b075b860b5608650b07580738753865382536352605275325032))).map Grid.toRows)
private def box30493_10_gram25_run0 : Option (Grid 12) := box30493_10_gram25_run0Rows.map Grid.ofRows
private theorem box30493_10_gram25_run0_eq : (box30493_10_gram24_left.bind (run row30493Orientation.signs 32 0xa2b3a382b230b375b075a2b3a382b560b230b375b075a2b3b253b560b230a3b8b375b075a283b860b560a3b8b375b075b860b5608650b07580738753865382536352605275325032)) = box30493_10_gram25_run0 := by decide +kernel

private def box30493_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram25_run0.bind (run row30493Orientation.signs 4 0xa2b3a382b230b375))).map Grid.toRows)
private def box30493_10_gram25_run32 : Option (Grid 12) := box30493_10_gram25_run32Rows.map Grid.ofRows
private theorem box30493_10_gram25_run32_eq : (box30493_10_gram25_run0.bind (run row30493Orientation.signs 4 0xa2b3a382b230b375)) = box30493_10_gram25_run32 := by decide +kernel

private theorem box30493_10_gram25_run : box30493_10_gram24_left.bind (run row30493Orientation.signs 36 0xa2b3a382b230b375b075a2b3a382b560b230b375b075a2b3b253b560b230a3b8b375b075a283b860b560a3b8b375b075b860b5608650b07580738753865382536352605275325032) = box30493_10_gram25_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xa2b3a382b230b375b075a2b3a382b560b230b375b075a2b3b253b560b230a3b8b375b075a283b860b560a3b8b375b075b860b5608650b07580738753865382536352605275325032 box30493_10_gram25_run0_eq (box30493_10_gram25_run32_eq)

private def box30493_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram25_run32 0 0 2 3 (68454293461372) false).map Grid.toRows)
private def box30493_10_gram25_left : Option (Grid 12) := box30493_10_gram25_leftRows.map Grid.ofRows
private theorem box30493_10_gram25_left_eq : splitChild? row30493Orientation.signs box30493_10_gram25_run32 0 0 2 3 (68454293461372) false = box30493_10_gram25_left := by decide +kernel

private def box30493_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram25_run32 0 0 2 3 (68454293461372) true).map Grid.toRows)
private def box30493_10_gram25_right : Option (Grid 12) := box30493_10_gram25_rightRows.map Grid.ofRows
private theorem box30493_10_gram25_right_eq : splitChild? row30493Orientation.signs box30493_10_gram25_run32 0 0 2 3 (68454293461372) true = box30493_10_gram25_right := by decide +kernel

private def box30493_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram25_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_10_gram26_run0 : Option (Grid 12) := box30493_10_gram26_run0Rows.map Grid.ofRows
private theorem box30493_10_gram26_run0_eq : (box30493_10_gram25_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_10_gram26_run0 := by decide +kernel

private theorem box30493_10_gram26_run : box30493_10_gram25_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_10_gram26_run0 :=
  box30493_10_gram26_run0_eq

def box30493_10_gram26 : Tree 12 := .close 1 0x7032
private theorem box30493_10_gram26_checked : box30493_10_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram26_run (by decide +kernel)

private def box30493_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram25_right.bind (run row30493Orientation.signs 32 0x81baa194a1b38173a982a3829832b860b1607120312092869185b375b175b075a2b38173b2639853a3829832b5608160865061502150b23071203120b375b075a2b38073956387538653b25382532153a382635260529532753270325032b560b230))).map Grid.toRows)
private def box30493_10_gram27_run0 : Option (Grid 12) := box30493_10_gram27_run0Rows.map Grid.ofRows
private theorem box30493_10_gram27_run0_eq : (box30493_10_gram25_right.bind (run row30493Orientation.signs 32 0x81baa194a1b38173a982a3829832b860b1607120312092869185b375b175b075a2b38173b2639853a3829832b5608160865061502150b23071203120b375b075a2b38073956387538653b25382532153a382635260529532753270325032b560b230)) = box30493_10_gram27_run0 := by decide +kernel

private def box30493_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram27_run0.bind (run row30493Orientation.signs 17 0x81baa194a1b38173a982a3829832b860b1607120312092869185b375b175b075a2b3))).map Grid.toRows)
private def box30493_10_gram27_run32 : Option (Grid 12) := box30493_10_gram27_run32Rows.map Grid.ofRows
private theorem box30493_10_gram27_run32_eq : (box30493_10_gram27_run0.bind (run row30493Orientation.signs 17 0x81baa194a1b38173a982a3829832b860b1607120312092869185b375b175b075a2b3)) = box30493_10_gram27_run32 := by decide +kernel

private theorem box30493_10_gram27_run : box30493_10_gram25_right.bind (run row30493Orientation.signs 49 0x81baa194a1b38173a982a3829832b860b1607120312092869185b375b175b075a2b38173b2639853a3829832b5608160865061502150b23071203120b375b075a2b38073956387538653b25382532153a382635260529532753270325032b560b230) = box30493_10_gram27_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0x81baa194a1b38173a982a3829832b860b1607120312092869185b375b175b075a2b38173b2639853a3829832b5608160865061502150b23071203120b375b075a2b38073956387538653b25382532153a382635260529532753270325032b560b230 box30493_10_gram27_run0_eq (box30493_10_gram27_run32_eq)

def box30493_10_gram27 : Tree 12 := .close 49 0x81baa194a1b38173a982a3829832b860b1607120312092869185b375b175b075a2b38173b2639853a3829832b5608160865061502150b23071203120b375b075a2b38073956387538653b25382532153a382635260529532753270325032b560b230
private theorem box30493_10_gram27_checked : box30493_10_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram27_run (by decide +kernel)

def box30493_10_gram25 : Tree 12 := .split 36 0xa2b3a382b230b375b075a2b3a382b560b230b375b075a2b3b253b560b230a3b8b375b075a283b860b560a3b8b375b075b860b5608650b07580738753865382536352605275325032 2 3 (68454293461372) box30493_10_gram26 box30493_10_gram27
private theorem box30493_10_gram25_checked : box30493_10_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram25_run box30493_10_gram25_left_eq box30493_10_gram25_right_eq box30493_10_gram26_checked box30493_10_gram27_checked

private def box30493_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram24_right.bind (run row30493Orientation.signs 32 0xb375b075a2b3a382a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560a2b3a382a2b3a2837120a3b8b276b375b0759853b860b56076502150b0757683807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_10_gram28_run0 : Option (Grid 12) := box30493_10_gram28_run0Rows.map Grid.ofRows
private theorem box30493_10_gram28_run0_eq : (box30493_10_gram24_right.bind (run row30493Orientation.signs 32 0xb375b075a2b3a382a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560a2b3a382a2b3a2837120a3b8b276b375b0759853b860b56076502150b0757683807395638753865382536352605275325032)) = box30493_10_gram28_run0 := by decide +kernel

private def box30493_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram28_run0.bind (run row30493Orientation.signs 20 0xb375b075a2b3a382a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3))).map Grid.toRows)
private def box30493_10_gram28_run32 : Option (Grid 12) := box30493_10_gram28_run32Rows.map Grid.ofRows
private theorem box30493_10_gram28_run32_eq : (box30493_10_gram28_run0.bind (run row30493Orientation.signs 20 0xb375b075a2b3a382a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3)) = box30493_10_gram28_run32 := by decide +kernel

private theorem box30493_10_gram28_run : box30493_10_gram24_right.bind (run row30493Orientation.signs 52 0xb375b075a2b3a382a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560a2b3a382a2b3a2837120a3b8b276b375b0759853b860b56076502150b0757683807395638753865382536352605275325032) = box30493_10_gram28_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0xb375b075a2b3a382a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560a2b3a382a2b3a2837120a3b8b276b375b0759853b860b56076502150b0757683807395638753865382536352605275325032 box30493_10_gram28_run0_eq (box30493_10_gram28_run32_eq)

private def box30493_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram28_run32 0 0 2 3 (68454293461372) false).map Grid.toRows)
private def box30493_10_gram28_left : Option (Grid 12) := box30493_10_gram28_leftRows.map Grid.ofRows
private theorem box30493_10_gram28_left_eq : splitChild? row30493Orientation.signs box30493_10_gram28_run32 0 0 2 3 (68454293461372) false = box30493_10_gram28_left := by decide +kernel

private def box30493_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram28_run32 0 0 2 3 (68454293461372) true).map Grid.toRows)
private def box30493_10_gram28_right : Option (Grid 12) := box30493_10_gram28_rightRows.map Grid.ofRows
private theorem box30493_10_gram28_right_eq : splitChild? row30493Orientation.signs box30493_10_gram28_run32 0 0 2 3 (68454293461372) true = box30493_10_gram28_right := by decide +kernel

private def box30493_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram28_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_10_gram29_run0 : Option (Grid 12) := box30493_10_gram29_run0Rows.map Grid.ofRows
private theorem box30493_10_gram29_run0_eq : (box30493_10_gram28_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_10_gram29_run0 := by decide +kernel

private theorem box30493_10_gram29_run : box30493_10_gram28_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_10_gram29_run0 :=
  box30493_10_gram29_run0_eq

def box30493_10_gram29 : Tree 12 := .close 1 0x7032
private theorem box30493_10_gram29_checked : box30493_10_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram29_run (by decide +kernel)

private def box30493_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram28_right.bind (run row30493Orientation.signs 32 0x821081bab1a8a185a194a5b38173a982a3829832b860b560b16081606150712031209286b3759175b075a2b3978380739563b263a2638753865382532153a382635260529832753270325032b560))).map Grid.toRows)
private def box30493_10_gram30_run0 : Option (Grid 12) := box30493_10_gram30_run0Rows.map Grid.ofRows
private theorem box30493_10_gram30_run0_eq : (box30493_10_gram28_right.bind (run row30493Orientation.signs 32 0x821081bab1a8a185a194a5b38173a982a3829832b860b560b16081606150712031209286b3759175b075a2b3978380739563b263a2638753865382532153a382635260529832753270325032b560)) = box30493_10_gram30_run0 := by decide +kernel

private def box30493_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram30_run0.bind (run row30493Orientation.signs 7 0x821081bab1a8a185a194a5b38173))).map Grid.toRows)
private def box30493_10_gram30_run32 : Option (Grid 12) := box30493_10_gram30_run32Rows.map Grid.ofRows
private theorem box30493_10_gram30_run32_eq : (box30493_10_gram30_run0.bind (run row30493Orientation.signs 7 0x821081bab1a8a185a194a5b38173)) = box30493_10_gram30_run32 := by decide +kernel

private theorem box30493_10_gram30_run : box30493_10_gram28_right.bind (run row30493Orientation.signs 39 0x821081bab1a8a185a194a5b38173a982a3829832b860b560b16081606150712031209286b3759175b075a2b3978380739563b263a2638753865382532153a382635260529832753270325032b560) = box30493_10_gram30_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x821081bab1a8a185a194a5b38173a982a3829832b860b560b16081606150712031209286b3759175b075a2b3978380739563b263a2638753865382532153a382635260529832753270325032b560 box30493_10_gram30_run0_eq (box30493_10_gram30_run32_eq)

def box30493_10_gram30 : Tree 12 := .close 39 0x821081bab1a8a185a194a5b38173a982a3829832b860b560b16081606150712031209286b3759175b075a2b3978380739563b263a2638753865382532153a382635260529832753270325032b560
private theorem box30493_10_gram30_checked : box30493_10_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram30_run (by decide +kernel)

def box30493_10_gram28 : Tree 12 := .split 52 0xb375b075a2b3a382a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560b375b075a2b3a382b560a2b3a382a2b3a2837120a3b8b276b375b0759853b860b56076502150b0757683807395638753865382536352605275325032 2 3 (68454293461372) box30493_10_gram29 box30493_10_gram30
private theorem box30493_10_gram28_checked : box30493_10_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram28_run box30493_10_gram28_left_eq box30493_10_gram28_right_eq box30493_10_gram29_checked box30493_10_gram30_checked

def box30493_10_gram24 : Tree 12 := .split 5 0xb3607520b07570325032 3 5 (-110396012262934) box30493_10_gram25 box30493_10_gram28
private theorem box30493_10_gram24_checked : box30493_10_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram24_run box30493_10_gram24_left_eq box30493_10_gram24_right_eq box30493_10_gram25_checked box30493_10_gram28_checked

private def box30493_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram23_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_10_gram31_run0 : Option (Grid 12) := box30493_10_gram31_run0Rows.map Grid.ofRows
private theorem box30493_10_gram31_run0_eq : (box30493_10_gram23_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_10_gram31_run0 := by decide +kernel

private theorem box30493_10_gram31_run : box30493_10_gram23_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_10_gram31_run0 :=
  box30493_10_gram31_run0_eq

private def box30493_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram31_run0 0 0 3 5 (-110396012262934) false).map Grid.toRows)
private def box30493_10_gram31_left : Option (Grid 12) := box30493_10_gram31_leftRows.map Grid.ofRows
private theorem box30493_10_gram31_left_eq : splitChild? row30493Orientation.signs box30493_10_gram31_run0 0 0 3 5 (-110396012262934) false = box30493_10_gram31_left := by decide +kernel

private def box30493_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram31_run0 0 0 3 5 (-110396012262934) true).map Grid.toRows)
private def box30493_10_gram31_right : Option (Grid 12) := box30493_10_gram31_rightRows.map Grid.ofRows
private theorem box30493_10_gram31_right_eq : splitChild? row30493Orientation.signs box30493_10_gram31_run0 0 0 3 5 (-110396012262934) true = box30493_10_gram31_right := by decide +kernel

private def box30493_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram31_left.bind (run row30493Orientation.signs 11 0xb0755493753275627632765021536352605295325032))).map Grid.toRows)
private def box30493_10_gram32_run0 : Option (Grid 12) := box30493_10_gram32_run0Rows.map Grid.ofRows
private theorem box30493_10_gram32_run0_eq : (box30493_10_gram31_left.bind (run row30493Orientation.signs 11 0xb0755493753275627632765021536352605295325032)) = box30493_10_gram32_run0 := by decide +kernel

private theorem box30493_10_gram32_run : box30493_10_gram31_left.bind (run row30493Orientation.signs 11 0xb0755493753275627632765021536352605295325032) = box30493_10_gram32_run0 :=
  box30493_10_gram32_run0_eq

private def box30493_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram32_run0 0 0 2 3 (78242865594066) false).map Grid.toRows)
private def box30493_10_gram32_left : Option (Grid 12) := box30493_10_gram32_leftRows.map Grid.ofRows
private theorem box30493_10_gram32_left_eq : splitChild? row30493Orientation.signs box30493_10_gram32_run0 0 0 2 3 (78242865594066) false = box30493_10_gram32_left := by decide +kernel

private def box30493_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram32_run0 0 0 2 3 (78242865594066) true).map Grid.toRows)
private def box30493_10_gram32_right : Option (Grid 12) := box30493_10_gram32_rightRows.map Grid.ofRows
private theorem box30493_10_gram32_right_eq : splitChild? row30493Orientation.signs box30493_10_gram32_run0 0 0 2 3 (78242865594066) true = box30493_10_gram32_right := by decide +kernel

private def box30493_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram32_left.bind (run row30493Orientation.signs 32 0x861081ba81a6a6b0b8a0a680b860b160a160b0a8a086b075a061a6b0b560a0b8b075a041b860b560b075a1b3a0834031b560b160a3b8b375b175b07543924231b860b5608160615071209286b075807398638753865382534392635260527532703250324231b5603120))).map Grid.toRows)
private def box30493_10_gram33_run0 : Option (Grid 12) := box30493_10_gram33_run0Rows.map Grid.ofRows
private theorem box30493_10_gram33_run0_eq : (box30493_10_gram32_left.bind (run row30493Orientation.signs 32 0x861081ba81a6a6b0b8a0a680b860b160a160b0a8a086b075a061a6b0b560a0b8b075a041b860b560b075a1b3a0834031b560b160a3b8b375b175b07543924231b860b5608160615071209286b075807398638753865382534392635260527532703250324231b5603120)) = box30493_10_gram33_run0 := by decide +kernel

private def box30493_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram33_run0.bind (run row30493Orientation.signs 21 0x861081ba81a6a6b0b8a0a680b860b160a160b0a8a086b075a061a6b0b560a0b8b075a041b860b560b075))).map Grid.toRows)
private def box30493_10_gram33_run32 : Option (Grid 12) := box30493_10_gram33_run32Rows.map Grid.ofRows
private theorem box30493_10_gram33_run32_eq : (box30493_10_gram33_run0.bind (run row30493Orientation.signs 21 0x861081ba81a6a6b0b8a0a680b860b160a160b0a8a086b075a061a6b0b560a0b8b075a041b860b560b075)) = box30493_10_gram33_run32 := by decide +kernel

private theorem box30493_10_gram33_run : box30493_10_gram32_left.bind (run row30493Orientation.signs 53 0x861081ba81a6a6b0b8a0a680b860b160a160b0a8a086b075a061a6b0b560a0b8b075a041b860b560b075a1b3a0834031b560b160a3b8b375b175b07543924231b860b5608160615071209286b075807398638753865382534392635260527532703250324231b5603120) = box30493_10_gram33_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0x861081ba81a6a6b0b8a0a680b860b160a160b0a8a086b075a061a6b0b560a0b8b075a041b860b560b075a1b3a0834031b560b160a3b8b375b175b07543924231b860b5608160615071209286b075807398638753865382534392635260527532703250324231b5603120 box30493_10_gram33_run0_eq (box30493_10_gram33_run32_eq)

def box30493_10_gram33 : Tree 12 := .close 53 0x861081ba81a6a6b0b8a0a680b860b160a160b0a8a086b075a061a6b0b560a0b8b075a041b860b560b075a1b3a0834031b560b160a3b8b375b175b07543924231b860b5608160615071209286b075807398638753865382534392635260527532703250324231b5603120
private theorem box30493_10_gram33_checked : box30493_10_gram33.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram33_run (by decide +kernel)

private def box30493_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram32_right.bind (run row30493Orientation.signs 32 0x81a6a186a6b081bab0a8a184a041b16084ba81baa0b8a085b075a5b3a1b3a083b153b560b160b450a3b8b375b075547174314031b860b560816086507430712031204310b0758073875321534392605275327032503242314031b5603120))).map Grid.toRows)
private def box30493_10_gram34_run0 : Option (Grid 12) := box30493_10_gram34_run0Rows.map Grid.ofRows
private theorem box30493_10_gram34_run0_eq : (box30493_10_gram32_right.bind (run row30493Orientation.signs 32 0x81a6a186a6b081bab0a8a184a041b16084ba81baa0b8a085b075a5b3a1b3a083b153b560b160b450a3b8b375b075547174314031b860b560816086507430712031204310b0758073875321534392605275327032503242314031b5603120)) = box30493_10_gram34_run0 := by decide +kernel

private def box30493_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram34_run0.bind (run row30493Orientation.signs 15 0x81a6a186a6b081bab0a8a184a041b16084ba81baa0b8a085b075a5b3a1b3))).map Grid.toRows)
private def box30493_10_gram34_run32 : Option (Grid 12) := box30493_10_gram34_run32Rows.map Grid.ofRows
private theorem box30493_10_gram34_run32_eq : (box30493_10_gram34_run0.bind (run row30493Orientation.signs 15 0x81a6a186a6b081bab0a8a184a041b16084ba81baa0b8a085b075a5b3a1b3)) = box30493_10_gram34_run32 := by decide +kernel

private theorem box30493_10_gram34_run : box30493_10_gram32_right.bind (run row30493Orientation.signs 47 0x81a6a186a6b081bab0a8a184a041b16084ba81baa0b8a085b075a5b3a1b3a083b153b560b160b450a3b8b375b075547174314031b860b560816086507430712031204310b0758073875321534392605275327032503242314031b5603120) = box30493_10_gram34_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x81a6a186a6b081bab0a8a184a041b16084ba81baa0b8a085b075a5b3a1b3a083b153b560b160b450a3b8b375b075547174314031b860b560816086507430712031204310b0758073875321534392605275327032503242314031b5603120 box30493_10_gram34_run0_eq (box30493_10_gram34_run32_eq)

def box30493_10_gram34 : Tree 12 := .close 47 0x81a6a186a6b081bab0a8a184a041b16084ba81baa0b8a085b075a5b3a1b3a083b153b560b160b450a3b8b375b075547174314031b860b560816086507430712031204310b0758073875321534392605275327032503242314031b5603120
private theorem box30493_10_gram34_checked : box30493_10_gram34.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram34_run (by decide +kernel)

def box30493_10_gram32 : Tree 12 := .split 11 0xb0755493753275627632765021536352605295325032 2 3 (78242865594066) box30493_10_gram33 box30493_10_gram34
private theorem box30493_10_gram32_checked : box30493_10_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram32_run box30493_10_gram32_left_eq box30493_10_gram32_right_eq box30493_10_gram33_checked box30493_10_gram34_checked

private theorem box30493_10_gram35_run : box30493_10_gram31_right.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram31_right :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram31_right

private def box30493_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram31_right 0 0 2 3 (78242865594066) false).map Grid.toRows)
private def box30493_10_gram35_left : Option (Grid 12) := box30493_10_gram35_leftRows.map Grid.ofRows
private theorem box30493_10_gram35_left_eq : splitChild? row30493Orientation.signs box30493_10_gram31_right 0 0 2 3 (78242865594066) false = box30493_10_gram35_left := by decide +kernel

private def box30493_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram31_right 0 0 2 3 (78242865594066) true).map Grid.toRows)
private def box30493_10_gram35_right : Option (Grid 12) := box30493_10_gram35_rightRows.map Grid.ofRows
private theorem box30493_10_gram35_right_eq : splitChild? row30493Orientation.signs box30493_10_gram31_right 0 0 2 3 (78242865594066) true = box30493_10_gram35_right := by decide +kernel

private def box30493_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram35_left.bind (run row30493Orientation.signs 32 0x821081baa194a1b3b1a3a982a382a231a194a2b3a982a382a280a2b3b253a382a0414031b160b230a0b8b375b075a2b3a1b343924231b860b560b160b230a3b89185b375b175b075a283a0838173b860b56071203120a3b89286b375b0759853b860b560816061502150b07580739563875386538253635260529532753270325032))).map Grid.toRows)
private def box30493_10_gram36_run0 : Option (Grid 12) := box30493_10_gram36_run0Rows.map Grid.ofRows
private theorem box30493_10_gram36_run0_eq : (box30493_10_gram35_left.bind (run row30493Orientation.signs 32 0x821081baa194a1b3b1a3a982a382a231a194a2b3a982a382a280a2b3b253a382a0414031b160b230a0b8b375b075a2b3a1b343924231b860b560b160b230a3b89185b375b175b075a283a0838173b860b56071203120a3b89286b375b0759853b860b560816061502150b07580739563875386538253635260529532753270325032)) = box30493_10_gram36_run0 := by decide +kernel

private def box30493_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram36_run0.bind (run row30493Orientation.signs 32 0x821081baa194a1b3b1a3a982a382a231a194a2b3a982a382a280a2b3b253a382a0414031b160b230a0b8b375b075a2b3a1b343924231b860b560b160b230a3b89185))).map Grid.toRows)
private def box30493_10_gram36_run32 : Option (Grid 12) := box30493_10_gram36_run32Rows.map Grid.ofRows
private theorem box30493_10_gram36_run32_eq : (box30493_10_gram36_run0.bind (run row30493Orientation.signs 32 0x821081baa194a1b3b1a3a982a382a231a194a2b3a982a382a280a2b3b253a382a0414031b160b230a0b8b375b075a2b3a1b343924231b860b560b160b230a3b89185)) = box30493_10_gram36_run32 := by decide +kernel

private def box30493_10_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram36_run32.bind (run row30493Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30493_10_gram36_run64 : Option (Grid 12) := box30493_10_gram36_run64Rows.map Grid.ofRows
private theorem box30493_10_gram36_run64_eq : (box30493_10_gram36_run32.bind (run row30493Orientation.signs 1 0x8210)) = box30493_10_gram36_run64 := by decide +kernel

private theorem box30493_10_gram36_run : box30493_10_gram35_left.bind (run row30493Orientation.signs 65 0x821081baa194a1b3b1a3a982a382a231a194a2b3a982a382a280a2b3b253a382a0414031b160b230a0b8b375b075a2b3a1b343924231b860b560b160b230a3b89185b375b175b075a283a0838173b860b56071203120a3b89286b375b0759853b860b560816061502150b07580739563875386538253635260529532753270325032) = box30493_10_gram36_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0x821081baa194a1b3b1a3a982a382a231a194a2b3a982a382a280a2b3b253a382a0414031b160b230a0b8b375b075a2b3a1b343924231b860b560b160b230a3b89185b375b175b075a283a0838173b860b56071203120a3b89286b375b0759853b860b560816061502150b07580739563875386538253635260529532753270325032 box30493_10_gram36_run0_eq (run_from_eq row30493Orientation.signs 32 1 0x821081baa194a1b3b1a3a982a382a231a194a2b3a982a382a280a2b3b253a382a0414031b160b230a0b8b375b075a2b3a1b343924231b860b560b160b230a3b89185 box30493_10_gram36_run32_eq (box30493_10_gram36_run64_eq))

def box30493_10_gram36 : Tree 12 := .close 65 0x821081baa194a1b3b1a3a982a382a231a194a2b3a982a382a280a2b3b253a382a0414031b160b230a0b8b375b075a2b3a1b343924231b860b560b160b230a3b89185b375b175b075a283a0838173b860b56071203120a3b89286b375b0759853b860b560816061502150b07580739563875386538253635260529532753270325032
private theorem box30493_10_gram36_checked : box30493_10_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram36_run (by decide +kernel)

private def box30493_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram35_right.bind (run row30493Orientation.signs 32 0x81baa1b8b1a8b8a0b860b160b0a8a0414031a185b075a5b3b860b560a3b8b375b075817343924231b860b5608160615071203120b075807387538653215363526052753270325032))).map Grid.toRows)
private def box30493_10_gram37_run0 : Option (Grid 12) := box30493_10_gram37_run0Rows.map Grid.ofRows
private theorem box30493_10_gram37_run0_eq : (box30493_10_gram35_right.bind (run row30493Orientation.signs 32 0x81baa1b8b1a8b8a0b860b160b0a8a0414031a185b075a5b3b860b560a3b8b375b075817343924231b860b5608160615071203120b075807387538653215363526052753270325032)) = box30493_10_gram37_run0 := by decide +kernel

private def box30493_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram37_run0.bind (run row30493Orientation.signs 4 0x81baa1b8b1a8b8a0))).map Grid.toRows)
private def box30493_10_gram37_run32 : Option (Grid 12) := box30493_10_gram37_run32Rows.map Grid.ofRows
private theorem box30493_10_gram37_run32_eq : (box30493_10_gram37_run0.bind (run row30493Orientation.signs 4 0x81baa1b8b1a8b8a0)) = box30493_10_gram37_run32 := by decide +kernel

private theorem box30493_10_gram37_run : box30493_10_gram35_right.bind (run row30493Orientation.signs 36 0x81baa1b8b1a8b8a0b860b160b0a8a0414031a185b075a5b3b860b560a3b8b375b075817343924231b860b5608160615071203120b075807387538653215363526052753270325032) = box30493_10_gram37_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x81baa1b8b1a8b8a0b860b160b0a8a0414031a185b075a5b3b860b560a3b8b375b075817343924231b860b5608160615071203120b075807387538653215363526052753270325032 box30493_10_gram37_run0_eq (box30493_10_gram37_run32_eq)

def box30493_10_gram37 : Tree 12 := .close 36 0x81baa1b8b1a8b8a0b860b160b0a8a0414031a185b075a5b3b860b560a3b8b375b075817343924231b860b5608160615071203120b075807387538653215363526052753270325032
private theorem box30493_10_gram37_checked : box30493_10_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram37_run (by decide +kernel)

def box30493_10_gram35 : Tree 12 := .split 0 0x0 2 3 (78242865594066) box30493_10_gram36 box30493_10_gram37
private theorem box30493_10_gram35_checked : box30493_10_gram35.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram35_run box30493_10_gram35_left_eq box30493_10_gram35_right_eq box30493_10_gram36_checked box30493_10_gram37_checked

def box30493_10_gram31 : Tree 12 := .split 1 0x7032 3 5 (-110396012262934) box30493_10_gram32 box30493_10_gram35
private theorem box30493_10_gram31_checked : box30493_10_gram31.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram31_run box30493_10_gram31_left_eq box30493_10_gram31_right_eq box30493_10_gram32_checked box30493_10_gram35_checked

def box30493_10_gram23 : Tree 12 := .split 0 0x0 2 3 (73348579527719) box30493_10_gram24 box30493_10_gram31
private theorem box30493_10_gram23_checked : box30493_10_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram23_run box30493_10_gram23_left_eq box30493_10_gram23_right_eq box30493_10_gram24_checked box30493_10_gram31_checked

private theorem box30493_10_gram38_run : box30493_10_gram22_right.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram22_right :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram22_right

private def box30493_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram22_right 0 0 2 3 (73348579527719) false).map Grid.toRows)
private def box30493_10_gram38_left : Option (Grid 12) := box30493_10_gram38_leftRows.map Grid.ofRows
private theorem box30493_10_gram38_left_eq : splitChild? row30493Orientation.signs box30493_10_gram22_right 0 0 2 3 (73348579527719) false = box30493_10_gram38_left := by decide +kernel

private def box30493_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram22_right 0 0 2 3 (73348579527719) true).map Grid.toRows)
private def box30493_10_gram38_right : Option (Grid 12) := box30493_10_gram38_rightRows.map Grid.ofRows
private theorem box30493_10_gram38_right_eq : splitChild? row30493Orientation.signs box30493_10_gram22_right 0 0 2 3 (73348579527719) true = box30493_10_gram38_right := by decide +kernel

private def box30493_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram38_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_10_gram39_run0 : Option (Grid 12) := box30493_10_gram39_run0Rows.map Grid.ofRows
private theorem box30493_10_gram39_run0_eq : (box30493_10_gram38_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_10_gram39_run0 := by decide +kernel

private theorem box30493_10_gram39_run : box30493_10_gram38_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_10_gram39_run0 :=
  box30493_10_gram39_run0_eq

private def box30493_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram39_run0 0 0 3 5 (-98930639809776) false).map Grid.toRows)
private def box30493_10_gram39_left : Option (Grid 12) := box30493_10_gram39_leftRows.map Grid.ofRows
private theorem box30493_10_gram39_left_eq : splitChild? row30493Orientation.signs box30493_10_gram39_run0 0 0 3 5 (-98930639809776) false = box30493_10_gram39_left := by decide +kernel

private def box30493_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram39_run0 0 0 3 5 (-98930639809776) true).map Grid.toRows)
private def box30493_10_gram39_right : Option (Grid 12) := box30493_10_gram39_rightRows.map Grid.ofRows
private theorem box30493_10_gram39_right_eq : splitChild? row30493Orientation.signs box30493_10_gram39_run0 0 0 3 5 (-98930639809776) true = box30493_10_gram39_right := by decide +kernel

private def box30493_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram39_left.bind (run row30493Orientation.signs 29 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b2769853b86076502150b375b0757683807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_10_gram40_run0 : Option (Grid 12) := box30493_10_gram40_run0Rows.map Grid.ofRows
private theorem box30493_10_gram40_run0_eq : (box30493_10_gram39_left.bind (run row30493Orientation.signs 29 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b2769853b86076502150b375b0757683807395638753865382536352605275325032)) = box30493_10_gram40_run0 := by decide +kernel

private theorem box30493_10_gram40_run : box30493_10_gram39_left.bind (run row30493Orientation.signs 29 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b2769853b86076502150b375b0757683807395638753865382536352605275325032) = box30493_10_gram40_run0 :=
  box30493_10_gram40_run0_eq

private def box30493_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram40_run0 0 0 2 3 (68454293461372) false).map Grid.toRows)
private def box30493_10_gram40_left : Option (Grid 12) := box30493_10_gram40_leftRows.map Grid.ofRows
private theorem box30493_10_gram40_left_eq : splitChild? row30493Orientation.signs box30493_10_gram40_run0 0 0 2 3 (68454293461372) false = box30493_10_gram40_left := by decide +kernel

private def box30493_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram40_run0 0 0 2 3 (68454293461372) true).map Grid.toRows)
private def box30493_10_gram40_right : Option (Grid 12) := box30493_10_gram40_rightRows.map Grid.ofRows
private theorem box30493_10_gram40_right_eq : splitChild? row30493Orientation.signs box30493_10_gram40_run0 0 0 2 3 (68454293461372) true = box30493_10_gram40_right := by decide +kernel

private def box30493_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram40_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_10_gram41_run0 : Option (Grid 12) := box30493_10_gram41_run0Rows.map Grid.ofRows
private theorem box30493_10_gram41_run0_eq : (box30493_10_gram40_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_10_gram41_run0 := by decide +kernel

private theorem box30493_10_gram41_run : box30493_10_gram40_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_10_gram41_run0 :=
  box30493_10_gram41_run0_eq

def box30493_10_gram41 : Tree 12 := .close 1 0x7032
private theorem box30493_10_gram41_checked : box30493_10_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram41_run (by decide +kernel)

private def box30493_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram40_right.bind (run row30493Orientation.signs 31 0x31bab375b1753175a194a1b3a982a3829832b56071609286b175917561753175b075a2b3978376839563a263875386538253a38263526052983275325032))).map Grid.toRows)
private def box30493_10_gram42_run0 : Option (Grid 12) := box30493_10_gram42_run0Rows.map Grid.ofRows
private theorem box30493_10_gram42_run0_eq : (box30493_10_gram40_right.bind (run row30493Orientation.signs 31 0x31bab375b1753175a194a1b3a982a3829832b56071609286b175917561753175b075a2b3978376839563a263875386538253a38263526052983275325032)) = box30493_10_gram42_run0 := by decide +kernel

private theorem box30493_10_gram42_run : box30493_10_gram40_right.bind (run row30493Orientation.signs 31 0x31bab375b1753175a194a1b3a982a3829832b56071609286b175917561753175b075a2b3978376839563a263875386538253a38263526052983275325032) = box30493_10_gram42_run0 :=
  box30493_10_gram42_run0_eq

def box30493_10_gram42 : Tree 12 := .close 31 0x31bab375b1753175a194a1b3a982a3829832b56071609286b175917561753175b075a2b3978376839563a263875386538253a38263526052983275325032
private theorem box30493_10_gram42_checked : box30493_10_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram42_run (by decide +kernel)

def box30493_10_gram40 : Tree 12 := .split 29 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b2769853b86076502150b375b0757683807395638753865382536352605275325032 2 3 (68454293461372) box30493_10_gram41 box30493_10_gram42
private theorem box30493_10_gram40_checked : box30493_10_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram40_run box30493_10_gram40_left_eq box30493_10_gram40_right_eq box30493_10_gram41_checked box30493_10_gram42_checked

private def box30493_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram39_right.bind (run row30493Orientation.signs 32 0x81bab1a8a194a1b3b1a38173a982a382a23181603175a194a2b3a1b3a982a3827160b175917561753175a2b3a38271606175a2b3a2837120a3b89286b276b8539853b86076502150b375b07597837683807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_10_gram43_run0 : Option (Grid 12) := box30493_10_gram43_run0Rows.map Grid.ofRows
private theorem box30493_10_gram43_run0_eq : (box30493_10_gram39_right.bind (run row30493Orientation.signs 32 0x81bab1a8a194a1b3b1a38173a982a382a23181603175a194a2b3a1b3a982a3827160b175917561753175a2b3a38271606175a2b3a2837120a3b89286b276b8539853b86076502150b375b07597837683807395638753865382536352605275325032)) = box30493_10_gram43_run0 := by decide +kernel

private def box30493_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram43_run0.bind (run row30493Orientation.signs 17 0x81bab1a8a194a1b3b1a38173a982a382a23181603175a194a2b3a1b3a982a3827160))).map Grid.toRows)
private def box30493_10_gram43_run32 : Option (Grid 12) := box30493_10_gram43_run32Rows.map Grid.ofRows
private theorem box30493_10_gram43_run32_eq : (box30493_10_gram43_run0.bind (run row30493Orientation.signs 17 0x81bab1a8a194a1b3b1a38173a982a382a23181603175a194a2b3a1b3a982a3827160)) = box30493_10_gram43_run32 := by decide +kernel

private theorem box30493_10_gram43_run : box30493_10_gram39_right.bind (run row30493Orientation.signs 49 0x81bab1a8a194a1b3b1a38173a982a382a23181603175a194a2b3a1b3a982a3827160b175917561753175a2b3a38271606175a2b3a2837120a3b89286b276b8539853b86076502150b375b07597837683807395638753865382536352605275325032) = box30493_10_gram43_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0x81bab1a8a194a1b3b1a38173a982a382a23181603175a194a2b3a1b3a982a3827160b175917561753175a2b3a38271606175a2b3a2837120a3b89286b276b8539853b86076502150b375b07597837683807395638753865382536352605275325032 box30493_10_gram43_run0_eq (box30493_10_gram43_run32_eq)

def box30493_10_gram43 : Tree 12 := .close 49 0x81bab1a8a194a1b3b1a38173a982a382a23181603175a194a2b3a1b3a982a3827160b175917561753175a2b3a38271606175a2b3a2837120a3b89286b276b8539853b86076502150b375b07597837683807395638753865382536352605275325032
private theorem box30493_10_gram43_checked : box30493_10_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram43_run (by decide +kernel)

def box30493_10_gram39 : Tree 12 := .split 1 0x7032 3 5 (-98930639809776) box30493_10_gram40 box30493_10_gram43
private theorem box30493_10_gram39_checked : box30493_10_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram39_run box30493_10_gram39_left_eq box30493_10_gram39_right_eq box30493_10_gram40_checked box30493_10_gram43_checked

private def box30493_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram38_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_10_gram44_run0 : Option (Grid 12) := box30493_10_gram44_run0Rows.map Grid.ofRows
private theorem box30493_10_gram44_run0_eq : (box30493_10_gram38_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_10_gram44_run0 := by decide +kernel

private theorem box30493_10_gram44_run : box30493_10_gram38_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_10_gram44_run0 :=
  box30493_10_gram44_run0_eq

private def box30493_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram44_run0 0 0 3 5 (-98930639809776) false).map Grid.toRows)
private def box30493_10_gram44_left : Option (Grid 12) := box30493_10_gram44_leftRows.map Grid.ofRows
private theorem box30493_10_gram44_left_eq : splitChild? row30493Orientation.signs box30493_10_gram44_run0 0 0 3 5 (-98930639809776) false = box30493_10_gram44_left := by decide +kernel

private def box30493_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram44_run0 0 0 3 5 (-98930639809776) true).map Grid.toRows)
private def box30493_10_gram44_right : Option (Grid 12) := box30493_10_gram44_rightRows.map Grid.ofRows
private theorem box30493_10_gram44_right_eq : splitChild? row30493Orientation.signs box30493_10_gram44_run0 0 0 3 5 (-98930639809776) true = box30493_10_gram44_right := by decide +kernel

private def box30493_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram44_left.bind (run row30493Orientation.signs 6 0xb860b0758653635260525032))).map Grid.toRows)
private def box30493_10_gram45_run0 : Option (Grid 12) := box30493_10_gram45_run0Rows.map Grid.ofRows
private theorem box30493_10_gram45_run0_eq : (box30493_10_gram44_left.bind (run row30493Orientation.signs 6 0xb860b0758653635260525032)) = box30493_10_gram45_run0 := by decide +kernel

private theorem box30493_10_gram45_run : box30493_10_gram44_left.bind (run row30493Orientation.signs 6 0xb860b0758653635260525032) = box30493_10_gram45_run0 :=
  box30493_10_gram45_run0_eq

private def box30493_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram45_run0 0 0 2 3 (78242865594066) false).map Grid.toRows)
private def box30493_10_gram45_left : Option (Grid 12) := box30493_10_gram45_leftRows.map Grid.ofRows
private theorem box30493_10_gram45_left_eq : splitChild? row30493Orientation.signs box30493_10_gram45_run0 0 0 2 3 (78242865594066) false = box30493_10_gram45_left := by decide +kernel

private def box30493_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram45_run0 0 0 2 3 (78242865594066) true).map Grid.toRows)
private def box30493_10_gram45_right : Option (Grid 12) := box30493_10_gram45_rightRows.map Grid.ofRows
private theorem box30493_10_gram45_right_eq : splitChild? row30493Orientation.signs box30493_10_gram45_run0 0 0 2 3 (78242865594066) true = box30493_10_gram45_right := by decide +kernel

private def box30493_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram45_left.bind (run row30493Orientation.signs 32 0x81bab1a8a194a1b3a982a382b1759175a2b3817371203120a3b89286b276b3759783a2839853b860b56081602150a3b8b375b075768380739563875386538253635260529832753270325032))).map Grid.toRows)
private def box30493_10_gram46_run0 : Option (Grid 12) := box30493_10_gram46_run0Rows.map Grid.ofRows
private theorem box30493_10_gram46_run0_eq : (box30493_10_gram45_left.bind (run row30493Orientation.signs 32 0x81bab1a8a194a1b3a982a382b1759175a2b3817371203120a3b89286b276b3759783a2839853b860b56081602150a3b8b375b075768380739563875386538253635260529832753270325032)) = box30493_10_gram46_run0 := by decide +kernel

private def box30493_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram46_run0.bind (run row30493Orientation.signs 6 0x81bab1a8a194a1b3a982a382))).map Grid.toRows)
private def box30493_10_gram46_run32 : Option (Grid 12) := box30493_10_gram46_run32Rows.map Grid.ofRows
private theorem box30493_10_gram46_run32_eq : (box30493_10_gram46_run0.bind (run row30493Orientation.signs 6 0x81bab1a8a194a1b3a982a382)) = box30493_10_gram46_run32 := by decide +kernel

private theorem box30493_10_gram46_run : box30493_10_gram45_left.bind (run row30493Orientation.signs 38 0x81bab1a8a194a1b3a982a382b1759175a2b3817371203120a3b89286b276b3759783a2839853b860b56081602150a3b8b375b075768380739563875386538253635260529832753270325032) = box30493_10_gram46_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x81bab1a8a194a1b3a982a382b1759175a2b3817371203120a3b89286b276b3759783a2839853b860b56081602150a3b8b375b075768380739563875386538253635260529832753270325032 box30493_10_gram46_run0_eq (box30493_10_gram46_run32_eq)

def box30493_10_gram46 : Tree 12 := .close 38 0x81bab1a8a194a1b3a982a382b1759175a2b3817371203120a3b89286b276b3759783a2839853b860b56081602150a3b8b375b075768380739563875386538253635260529832753270325032
private theorem box30493_10_gram46_checked : box30493_10_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram46_run (by decide +kernel)

private def box30493_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram45_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3a982a280a3b8a0b8b375a2b3b253a041a2314031b280b860b5609175b075a1b3a0838173b560b16071203120a3b89286b375b175b0759853b860b5608160715061502150b075978380739563875386538253635260529832753270325032))).map Grid.toRows)
private def box30493_10_gram47_run0 : Option (Grid 12) := box30493_10_gram47_run0Rows.map Grid.ofRows
private theorem box30493_10_gram47_run0_eq : (box30493_10_gram45_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3a982a280a3b8a0b8b375a2b3b253a041a2314031b280b860b5609175b075a1b3a0838173b560b16071203120a3b89286b375b175b0759853b860b5608160715061502150b075978380739563875386538253635260529832753270325032)) = box30493_10_gram47_run0 := by decide +kernel

private def box30493_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram47_run0.bind (run row30493Orientation.signs 21 0x81bab1a8a185b175a194a5b3a982a280a3b8a0b8b375a2b3b253a041a2314031b280b860b5609175b075))).map Grid.toRows)
private def box30493_10_gram47_run32 : Option (Grid 12) := box30493_10_gram47_run32Rows.map Grid.ofRows
private theorem box30493_10_gram47_run32_eq : (box30493_10_gram47_run0.bind (run row30493Orientation.signs 21 0x81bab1a8a185b175a194a5b3a982a280a3b8a0b8b375a2b3b253a041a2314031b280b860b5609175b075)) = box30493_10_gram47_run32 := by decide +kernel

private theorem box30493_10_gram47_run : box30493_10_gram45_right.bind (run row30493Orientation.signs 53 0x81bab1a8a185b175a194a5b3a982a280a3b8a0b8b375a2b3b253a041a2314031b280b860b5609175b075a1b3a0838173b560b16071203120a3b89286b375b175b0759853b860b5608160715061502150b075978380739563875386538253635260529832753270325032) = box30493_10_gram47_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0x81bab1a8a185b175a194a5b3a982a280a3b8a0b8b375a2b3b253a041a2314031b280b860b5609175b075a1b3a0838173b560b16071203120a3b89286b375b175b0759853b860b5608160715061502150b075978380739563875386538253635260529832753270325032 box30493_10_gram47_run0_eq (box30493_10_gram47_run32_eq)

def box30493_10_gram47 : Tree 12 := .close 53 0x81bab1a8a185b175a194a5b3a982a280a3b8a0b8b375a2b3b253a041a2314031b280b860b5609175b075a1b3a0838173b560b16071203120a3b89286b375b175b0759853b860b5608160715061502150b075978380739563875386538253635260529832753270325032
private theorem box30493_10_gram47_checked : box30493_10_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram47_run (by decide +kernel)

def box30493_10_gram45 : Tree 12 := .split 6 0xb860b0758653635260525032 2 3 (78242865594066) box30493_10_gram46 box30493_10_gram47
private theorem box30493_10_gram45_checked : box30493_10_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram45_run box30493_10_gram45_left_eq box30493_10_gram45_right_eq box30493_10_gram46_checked box30493_10_gram47_checked

private def box30493_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram44_right.bind (run row30493Orientation.signs 2 0x95636352))).map Grid.toRows)
private def box30493_10_gram48_run0 : Option (Grid 12) := box30493_10_gram48_run0Rows.map Grid.ofRows
private theorem box30493_10_gram48_run0_eq : (box30493_10_gram44_right.bind (run row30493Orientation.signs 2 0x95636352)) = box30493_10_gram48_run0 := by decide +kernel

private theorem box30493_10_gram48_run : box30493_10_gram44_right.bind (run row30493Orientation.signs 2 0x95636352) = box30493_10_gram48_run0 :=
  box30493_10_gram48_run0_eq

private def box30493_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram48_run0 0 0 2 3 (78242865594066) false).map Grid.toRows)
private def box30493_10_gram48_left : Option (Grid 12) := box30493_10_gram48_leftRows.map Grid.ofRows
private theorem box30493_10_gram48_left_eq : splitChild? row30493Orientation.signs box30493_10_gram48_run0 0 0 2 3 (78242865594066) false = box30493_10_gram48_left := by decide +kernel

private def box30493_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram48_run0 0 0 2 3 (78242865594066) true).map Grid.toRows)
private def box30493_10_gram48_right : Option (Grid 12) := box30493_10_gram48_rightRows.map Grid.ofRows
private theorem box30493_10_gram48_right_eq : splitChild? row30493Orientation.signs box30493_10_gram48_run0 0 0 2 3 (78242865594066) true = box30493_10_gram48_right := by decide +kernel

private def box30493_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram48_left.bind (run row30493Orientation.signs 32 0x81baa194a1b3a982b1759175a2b3817371203120a3b89286b2769783a2839853b8602150a3b8b896b975b375b075768380739563985387538653825363526052753270325032))).map Grid.toRows)
private def box30493_10_gram49_run0 : Option (Grid 12) := box30493_10_gram49_run0Rows.map Grid.ofRows
private theorem box30493_10_gram49_run0_eq : (box30493_10_gram48_left.bind (run row30493Orientation.signs 32 0x81baa194a1b3a982b1759175a2b3817371203120a3b89286b2769783a2839853b8602150a3b8b896b975b375b075768380739563985387538653825363526052753270325032)) = box30493_10_gram49_run0 := by decide +kernel

private def box30493_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram49_run0.bind (run row30493Orientation.signs 3 0x81baa194a1b3))).map Grid.toRows)
private def box30493_10_gram49_run32 : Option (Grid 12) := box30493_10_gram49_run32Rows.map Grid.ofRows
private theorem box30493_10_gram49_run32_eq : (box30493_10_gram49_run0.bind (run row30493Orientation.signs 3 0x81baa194a1b3)) = box30493_10_gram49_run32 := by decide +kernel

private theorem box30493_10_gram49_run : box30493_10_gram48_left.bind (run row30493Orientation.signs 35 0x81baa194a1b3a982b1759175a2b3817371203120a3b89286b2769783a2839853b8602150a3b8b896b975b375b075768380739563985387538653825363526052753270325032) = box30493_10_gram49_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x81baa194a1b3a982b1759175a2b3817371203120a3b89286b2769783a2839853b8602150a3b8b896b975b375b075768380739563985387538653825363526052753270325032 box30493_10_gram49_run0_eq (box30493_10_gram49_run32_eq)

def box30493_10_gram49 : Tree 12 := .close 35 0x81baa194a1b3a982b1759175a2b3817371203120a3b89286b2769783a2839853b8602150a3b8b896b975b375b075768380739563985387538653825363526052753270325032
private theorem box30493_10_gram49_checked : box30493_10_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram49_run (by decide +kernel)

private def box30493_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram48_right.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431b1759175a2b3a2838173b263439171203120a3b892869185b375917597839853b860b560816021507120b0758073956387538653825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_10_gram50_run0 : Option (Grid 12) := box30493_10_gram50_run0Rows.map Grid.ofRows
private theorem box30493_10_gram50_run0_eq : (box30493_10_gram48_right.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431b1759175a2b3a2838173b263439171203120a3b892869185b375917597839853b860b560816021507120b0758073956387538653825321536352605298329532753270325032)) = box30493_10_gram50_run0 := by decide +kernel

private def box30493_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram50_run0.bind (run row30493Orientation.signs 9 0x81bab1a4a194a1b3a982b431b1759175a2b3))).map Grid.toRows)
private def box30493_10_gram50_run32 : Option (Grid 12) := box30493_10_gram50_run32Rows.map Grid.ofRows
private theorem box30493_10_gram50_run32_eq : (box30493_10_gram50_run0.bind (run row30493Orientation.signs 9 0x81bab1a4a194a1b3a982b431b1759175a2b3)) = box30493_10_gram50_run32 := by decide +kernel

private theorem box30493_10_gram50_run : box30493_10_gram48_right.bind (run row30493Orientation.signs 41 0x81bab1a4a194a1b3a982b431b1759175a2b3a2838173b263439171203120a3b892869185b375917597839853b860b560816021507120b0758073956387538653825321536352605298329532753270325032) = box30493_10_gram50_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x81bab1a4a194a1b3a982b431b1759175a2b3a2838173b263439171203120a3b892869185b375917597839853b860b560816021507120b0758073956387538653825321536352605298329532753270325032 box30493_10_gram50_run0_eq (box30493_10_gram50_run32_eq)

def box30493_10_gram50 : Tree 12 := .close 41 0x81bab1a4a194a1b3a982b431b1759175a2b3a2838173b263439171203120a3b892869185b375917597839853b860b560816021507120b0758073956387538653825321536352605298329532753270325032
private theorem box30493_10_gram50_checked : box30493_10_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram50_run (by decide +kernel)

def box30493_10_gram48 : Tree 12 := .split 2 0x95636352 2 3 (78242865594066) box30493_10_gram49 box30493_10_gram50
private theorem box30493_10_gram48_checked : box30493_10_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram48_run box30493_10_gram48_left_eq box30493_10_gram48_right_eq box30493_10_gram49_checked box30493_10_gram50_checked

def box30493_10_gram44 : Tree 12 := .split 1 0x7032 3 5 (-98930639809776) box30493_10_gram45 box30493_10_gram48
private theorem box30493_10_gram44_checked : box30493_10_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram44_run box30493_10_gram44_left_eq box30493_10_gram44_right_eq box30493_10_gram45_checked box30493_10_gram48_checked

def box30493_10_gram38 : Tree 12 := .split 0 0x0 2 3 (73348579527719) box30493_10_gram39 box30493_10_gram44
private theorem box30493_10_gram38_checked : box30493_10_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram38_run box30493_10_gram38_left_eq box30493_10_gram38_right_eq box30493_10_gram39_checked box30493_10_gram44_checked

def box30493_10_gram22 : Tree 12 := .split 2 0x87929832 3 5 (-104663326036355) box30493_10_gram23 box30493_10_gram38
theorem box30493_10_gram22_checked : box30493_10_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram22_run box30493_10_gram22_left_eq box30493_10_gram22_right_eq box30493_10_gram23_checked box30493_10_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
