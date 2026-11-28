module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

/-! # Gram checks for row 30493 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram19_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
private def box30493_9_gram20_run0 : Option (Grid 12) := box30493_9_gram20_run0Rows.map Grid.ofRows
private theorem box30493_9_gram20_run0_eq : (box30493_9_gram19_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_9_gram20_run0 := by decide +kernel

private theorem box30493_9_gram20_run : box30493_9_gram19_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_9_gram20_run0 :=
  box30493_9_gram20_run0_eq

private def box30493_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram20_run0 0 0 3 5 (-103889522325758) false).map Grid.toRows)
private def box30493_9_gram20_left : Option (Grid 12) := box30493_9_gram20_leftRows.map Grid.ofRows
private theorem box30493_9_gram20_left_eq : splitChild? row30493Orientation.signs box30493_9_gram20_run0 0 0 3 5 (-103889522325758) false = box30493_9_gram20_left := by decide +kernel

private def box30493_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram20_run0 0 0 3 5 (-103889522325758) true).map Grid.toRows)
private def box30493_9_gram20_right : Option (Grid 12) := box30493_9_gram20_rightRows.map Grid.ofRows
private theorem box30493_9_gram20_right_eq : splitChild? row30493Orientation.signs box30493_9_gram20_run0 0 0 3 5 (-103889522325758) true = box30493_9_gram20_right := by decide +kernel

private theorem box30493_9_gram21_run : box30493_9_gram20_left.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram20_left :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram20_left

private def box30493_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram20_left 0 0 2 3 (73047083066491) false).map Grid.toRows)
private def box30493_9_gram21_left : Option (Grid 12) := box30493_9_gram21_leftRows.map Grid.ofRows
private theorem box30493_9_gram21_left_eq : splitChild? row30493Orientation.signs box30493_9_gram20_left 0 0 2 3 (73047083066491) false = box30493_9_gram21_left := by decide +kernel

private def box30493_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram20_left 0 0 2 3 (73047083066491) true).map Grid.toRows)
private def box30493_9_gram21_right : Option (Grid 12) := box30493_9_gram21_rightRows.map Grid.ofRows
private theorem box30493_9_gram21_right_eq : splitChild? row30493Orientation.signs box30493_9_gram20_left 0 0 2 3 (73047083066491) true = box30493_9_gram21_right := by decide +kernel

private def box30493_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram21_left.bind (run row30493Orientation.signs 2 0x71207032))).map Grid.toRows)
private def box30493_9_gram22_run0 : Option (Grid 12) := box30493_9_gram22_run0Rows.map Grid.ofRows
private theorem box30493_9_gram22_run0_eq : (box30493_9_gram21_left.bind (run row30493Orientation.signs 2 0x71207032)) = box30493_9_gram22_run0 := by decide +kernel

private theorem box30493_9_gram22_run : box30493_9_gram21_left.bind (run row30493Orientation.signs 2 0x71207032) = box30493_9_gram22_run0 :=
  box30493_9_gram22_run0_eq

private def box30493_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram22_run0 0 0 3 5 (-109644673430318) false).map Grid.toRows)
private def box30493_9_gram22_left : Option (Grid 12) := box30493_9_gram22_leftRows.map Grid.ofRows
private theorem box30493_9_gram22_left_eq : splitChild? row30493Orientation.signs box30493_9_gram22_run0 0 0 3 5 (-109644673430318) false = box30493_9_gram22_left := by decide +kernel

private def box30493_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram22_run0 0 0 3 5 (-109644673430318) true).map Grid.toRows)
private def box30493_9_gram22_right : Option (Grid 12) := box30493_9_gram22_rightRows.map Grid.ofRows
private theorem box30493_9_gram22_right_eq : splitChild? row30493Orientation.signs box30493_9_gram22_run0 0 0 3 5 (-109644673430318) true = box30493_9_gram22_right := by decide +kernel

private def box30493_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram22_left.bind (run row30493Orientation.signs 32 0xb375b075a2b39853b253a3829532b560b2309286b375b075a2b39853a3829532a2b3a382b560b2309286b075a2b39853b253a3829532a2b3a3829286b375a2b39853b253b560b230b375b075a283b560a3b8b375b075b860b5608650b0758073956387538653825371536352605275325032))).map Grid.toRows)
private def box30493_9_gram23_run0 : Option (Grid 12) := box30493_9_gram23_run0Rows.map Grid.ofRows
private theorem box30493_9_gram23_run0_eq : (box30493_9_gram22_left.bind (run row30493Orientation.signs 32 0xb375b075a2b39853b253a3829532b560b2309286b375b075a2b39853a3829532a2b3a382b560b2309286b075a2b39853b253a3829532a2b3a3829286b375a2b39853b253b560b230b375b075a283b560a3b8b375b075b860b5608650b0758073956387538653825371536352605275325032)) = box30493_9_gram23_run0 := by decide +kernel

private def box30493_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram23_run0.bind (run row30493Orientation.signs 25 0xb375b075a2b39853b253a3829532b560b2309286b375b075a2b39853a3829532a2b3a382b560b2309286b075a2b39853b253))).map Grid.toRows)
private def box30493_9_gram23_run32 : Option (Grid 12) := box30493_9_gram23_run32Rows.map Grid.ofRows
private theorem box30493_9_gram23_run32_eq : (box30493_9_gram23_run0.bind (run row30493Orientation.signs 25 0xb375b075a2b39853b253a3829532b560b2309286b375b075a2b39853a3829532a2b3a382b560b2309286b075a2b39853b253)) = box30493_9_gram23_run32 := by decide +kernel

private theorem box30493_9_gram23_run : box30493_9_gram22_left.bind (run row30493Orientation.signs 57 0xb375b075a2b39853b253a3829532b560b2309286b375b075a2b39853a3829532a2b3a382b560b2309286b075a2b39853b253a3829532a2b3a3829286b375a2b39853b253b560b230b375b075a283b560a3b8b375b075b860b5608650b0758073956387538653825371536352605275325032) = box30493_9_gram23_run32 :=
  run_from_eq row30493Orientation.signs 32 25 0xb375b075a2b39853b253a3829532b560b2309286b375b075a2b39853a3829532a2b3a382b560b2309286b075a2b39853b253a3829532a2b3a3829286b375a2b39853b253b560b230b375b075a283b560a3b8b375b075b860b5608650b0758073956387538653825371536352605275325032 box30493_9_gram23_run0_eq (box30493_9_gram23_run32_eq)

private def box30493_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram23_run32 0 0 2 3 (68074115446033) false).map Grid.toRows)
private def box30493_9_gram23_left : Option (Grid 12) := box30493_9_gram23_leftRows.map Grid.ofRows
private theorem box30493_9_gram23_left_eq : splitChild? row30493Orientation.signs box30493_9_gram23_run32 0 0 2 3 (68074115446033) false = box30493_9_gram23_left := by decide +kernel

private def box30493_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram23_run32 0 0 2 3 (68074115446033) true).map Grid.toRows)
private def box30493_9_gram23_right : Option (Grid 12) := box30493_9_gram23_rightRows.map Grid.ofRows
private theorem box30493_9_gram23_right_eq : splitChild? row30493Orientation.signs box30493_9_gram23_run32 0 0 2 3 (68074115446033) true = box30493_9_gram23_right := by decide +kernel

private def box30493_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram23_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_9_gram24_run0 : Option (Grid 12) := box30493_9_gram24_run0Rows.map Grid.ofRows
private theorem box30493_9_gram24_run0_eq : (box30493_9_gram23_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_9_gram24_run0 := by decide +kernel

private theorem box30493_9_gram24_run : box30493_9_gram23_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_9_gram24_run0 :=
  box30493_9_gram24_run0_eq

def box30493_9_gram24 : Tree 12 := .close 1 0x7032
private theorem box30493_9_gram24_checked : box30493_9_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram24_run (by decide +kernel)

private def box30493_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram23_right.bind (run row30493Orientation.signs 32 0xa185a194a5b38173a982a3829832a581a231312081ba9286a185a194a5b3a2b3a982a3829832b860b560b1608160865061502150b2309286b3759175b075a2b380739563b263a263875386538253a3826352605297329532753270325032b560b230))).map Grid.toRows)
private def box30493_9_gram25_run0 : Option (Grid 12) := box30493_9_gram25_run0Rows.map Grid.ofRows
private theorem box30493_9_gram25_run0_eq : (box30493_9_gram23_right.bind (run row30493Orientation.signs 32 0xa185a194a5b38173a982a3829832a581a231312081ba9286a185a194a5b3a2b3a982a3829832b860b560b1608160865061502150b2309286b3759175b075a2b380739563b263a263875386538253a3826352605297329532753270325032b560b230)) = box30493_9_gram25_run0 := by decide +kernel

private def box30493_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram25_run0.bind (run row30493Orientation.signs 17 0xa185a194a5b38173a982a3829832a581a231312081ba9286a185a194a5b3a2b3a982))).map Grid.toRows)
private def box30493_9_gram25_run32 : Option (Grid 12) := box30493_9_gram25_run32Rows.map Grid.ofRows
private theorem box30493_9_gram25_run32_eq : (box30493_9_gram25_run0.bind (run row30493Orientation.signs 17 0xa185a194a5b38173a982a3829832a581a231312081ba9286a185a194a5b3a2b3a982)) = box30493_9_gram25_run32 := by decide +kernel

private theorem box30493_9_gram25_run : box30493_9_gram23_right.bind (run row30493Orientation.signs 49 0xa185a194a5b38173a982a3829832a581a231312081ba9286a185a194a5b3a2b3a982a3829832b860b560b1608160865061502150b2309286b3759175b075a2b380739563b263a263875386538253a3826352605297329532753270325032b560b230) = box30493_9_gram25_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0xa185a194a5b38173a982a3829832a581a231312081ba9286a185a194a5b3a2b3a982a3829832b860b560b1608160865061502150b2309286b3759175b075a2b380739563b263a263875386538253a3826352605297329532753270325032b560b230 box30493_9_gram25_run0_eq (box30493_9_gram25_run32_eq)

def box30493_9_gram25 : Tree 12 := .close 49 0xa185a194a5b38173a982a3829832a581a231312081ba9286a185a194a5b3a2b3a982a3829832b860b560b1608160865061502150b2309286b3759175b075a2b380739563b263a263875386538253a3826352605297329532753270325032b560b230
private theorem box30493_9_gram25_checked : box30493_9_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram25_run (by decide +kernel)

def box30493_9_gram23 : Tree 12 := .split 57 0xb375b075a2b39853b253a3829532b560b2309286b375b075a2b39853a3829532a2b3a382b560b2309286b075a2b39853b253a3829532a2b3a3829286b375a2b39853b253b560b230b375b075a283b560a3b8b375b075b860b5608650b0758073956387538653825371536352605275325032 2 3 (68074115446033) box30493_9_gram24 box30493_9_gram25
private theorem box30493_9_gram23_checked : box30493_9_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram23_run box30493_9_gram23_left_eq box30493_9_gram23_right_eq box30493_9_gram24_checked box30493_9_gram25_checked

private def box30493_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram22_right.bind (run row30493Orientation.signs 28 0xa2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b276b3759853b860b56076502150b0757683807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_9_gram26_run0 : Option (Grid 12) := box30493_9_gram26_run0Rows.map Grid.ofRows
private theorem box30493_9_gram26_run0_eq : (box30493_9_gram22_right.bind (run row30493Orientation.signs 28 0xa2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b276b3759853b860b56076502150b0757683807395638753865382536352605275325032)) = box30493_9_gram26_run0 := by decide +kernel

private theorem box30493_9_gram26_run : box30493_9_gram22_right.bind (run row30493Orientation.signs 28 0xa2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b276b3759853b860b56076502150b0757683807395638753865382536352605275325032) = box30493_9_gram26_run0 :=
  box30493_9_gram26_run0_eq

private def box30493_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram26_run0 0 0 2 3 (68074115446033) false).map Grid.toRows)
private def box30493_9_gram26_left : Option (Grid 12) := box30493_9_gram26_leftRows.map Grid.ofRows
private theorem box30493_9_gram26_left_eq : splitChild? row30493Orientation.signs box30493_9_gram26_run0 0 0 2 3 (68074115446033) false = box30493_9_gram26_left := by decide +kernel

private def box30493_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram26_run0 0 0 2 3 (68074115446033) true).map Grid.toRows)
private def box30493_9_gram26_right : Option (Grid 12) := box30493_9_gram26_rightRows.map Grid.ofRows
private theorem box30493_9_gram26_right_eq : splitChild? row30493Orientation.signs box30493_9_gram26_run0 0 0 2 3 (68074115446033) true = box30493_9_gram26_right := by decide +kernel

private def box30493_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram26_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_9_gram27_run0 : Option (Grid 12) := box30493_9_gram27_run0Rows.map Grid.ofRows
private theorem box30493_9_gram27_run0_eq : (box30493_9_gram26_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_9_gram27_run0 := by decide +kernel

private theorem box30493_9_gram27_run : box30493_9_gram26_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_9_gram27_run0 :=
  box30493_9_gram27_run0_eq

def box30493_9_gram27 : Tree 12 := .close 1 0x7032
private theorem box30493_9_gram27_checked : box30493_9_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram27_run (by decide +kernel)

private def box30493_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram26_right.bind (run row30493Orientation.signs 32 0x31ba3196b375617591a4a194a1b3a982a3829832b560b16031209286b375b1759175b075a2b397839563b263a2638753865382532153a38263526052983275325032))).map Grid.toRows)
private def box30493_9_gram28_run0 : Option (Grid 12) := box30493_9_gram28_run0Rows.map Grid.ofRows
private theorem box30493_9_gram28_run0_eq : (box30493_9_gram26_right.bind (run row30493Orientation.signs 32 0x31ba3196b375617591a4a194a1b3a982a3829832b560b16031209286b375b1759175b075a2b397839563b263a2638753865382532153a38263526052983275325032)) = box30493_9_gram28_run0 := by decide +kernel

private def box30493_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram28_run0.bind (run row30493Orientation.signs 1 0x31ba))).map Grid.toRows)
private def box30493_9_gram28_run32 : Option (Grid 12) := box30493_9_gram28_run32Rows.map Grid.ofRows
private theorem box30493_9_gram28_run32_eq : (box30493_9_gram28_run0.bind (run row30493Orientation.signs 1 0x31ba)) = box30493_9_gram28_run32 := by decide +kernel

private theorem box30493_9_gram28_run : box30493_9_gram26_right.bind (run row30493Orientation.signs 33 0x31ba3196b375617591a4a194a1b3a982a3829832b560b16031209286b375b1759175b075a2b397839563b263a2638753865382532153a38263526052983275325032) = box30493_9_gram28_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x31ba3196b375617591a4a194a1b3a982a3829832b560b16031209286b375b1759175b075a2b397839563b263a2638753865382532153a38263526052983275325032 box30493_9_gram28_run0_eq (box30493_9_gram28_run32_eq)

def box30493_9_gram28 : Tree 12 := .close 33 0x31ba3196b375617591a4a194a1b3a982a3829832b560b16031209286b375b1759175b075a2b397839563b263a2638753865382532153a38263526052983275325032
private theorem box30493_9_gram28_checked : box30493_9_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram28_run (by decide +kernel)

def box30493_9_gram26 : Tree 12 := .split 28 0xa2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b276b3759853b860b56076502150b0757683807395638753865382536352605275325032 2 3 (68074115446033) box30493_9_gram27 box30493_9_gram28
private theorem box30493_9_gram26_checked : box30493_9_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram26_run box30493_9_gram26_left_eq box30493_9_gram26_right_eq box30493_9_gram27_checked box30493_9_gram28_checked

def box30493_9_gram22 : Tree 12 := .split 2 0x71207032 3 5 (-109644673430318) box30493_9_gram23 box30493_9_gram26
private theorem box30493_9_gram22_checked : box30493_9_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram22_run box30493_9_gram22_left_eq box30493_9_gram22_right_eq box30493_9_gram23_checked box30493_9_gram26_checked

private def box30493_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram21_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_9_gram29_run0 : Option (Grid 12) := box30493_9_gram29_run0Rows.map Grid.ofRows
private theorem box30493_9_gram29_run0_eq : (box30493_9_gram21_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_9_gram29_run0 := by decide +kernel

private theorem box30493_9_gram29_run : box30493_9_gram21_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_9_gram29_run0 :=
  box30493_9_gram29_run0_eq

private def box30493_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram29_run0 0 0 3 5 (-109644673430318) false).map Grid.toRows)
private def box30493_9_gram29_left : Option (Grid 12) := box30493_9_gram29_leftRows.map Grid.ofRows
private theorem box30493_9_gram29_left_eq : splitChild? row30493Orientation.signs box30493_9_gram29_run0 0 0 3 5 (-109644673430318) false = box30493_9_gram29_left := by decide +kernel

private def box30493_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram29_run0 0 0 3 5 (-109644673430318) true).map Grid.toRows)
private def box30493_9_gram29_right : Option (Grid 12) := box30493_9_gram29_rightRows.map Grid.ofRows
private theorem box30493_9_gram29_right_eq : splitChild? row30493Orientation.signs box30493_9_gram29_run0 0 0 3 5 (-109644673430318) true = box30493_9_gram29_right := by decide +kernel

private def box30493_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram29_left.bind (run row30493Orientation.signs 13 0xb860b07580738753753275627632765086532153635260525032))).map Grid.toRows)
private def box30493_9_gram30_run0 : Option (Grid 12) := box30493_9_gram30_run0Rows.map Grid.ofRows
private theorem box30493_9_gram30_run0_eq : (box30493_9_gram29_left.bind (run row30493Orientation.signs 13 0xb860b07580738753753275627632765086532153635260525032)) = box30493_9_gram30_run0 := by decide +kernel

private theorem box30493_9_gram30_run : box30493_9_gram29_left.bind (run row30493Orientation.signs 13 0xb860b07580738753753275627632765086532153635260525032) = box30493_9_gram30_run0 :=
  box30493_9_gram30_run0_eq

private def box30493_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram30_run0 0 0 2 3 (78020050686949) false).map Grid.toRows)
private def box30493_9_gram30_left : Option (Grid 12) := box30493_9_gram30_leftRows.map Grid.ofRows
private theorem box30493_9_gram30_left_eq : splitChild? row30493Orientation.signs box30493_9_gram30_run0 0 0 2 3 (78020050686949) false = box30493_9_gram30_left := by decide +kernel

private def box30493_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram30_run0 0 0 2 3 (78020050686949) true).map Grid.toRows)
private def box30493_9_gram30_right : Option (Grid 12) := box30493_9_gram30_rightRows.map Grid.ofRows
private theorem box30493_9_gram30_right_eq : splitChild? row30493Orientation.signs box30493_9_gram30_run0 0 0 2 3 (78020050686949) true = box30493_9_gram30_right := by decide +kernel

private def box30493_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram30_left.bind (run row30493Orientation.signs 32 0x821081baa1b3b1a3a382b8a0b860b160a2b3a382a251a041a580b230a0b8b375b075a5b3a2b3a1b3a083b253a253a0414031b560b160a3b8b375b275b175b075a1b38173b860b560b1607120a3b8b375b0758753865382534392635260527532703250324231b5603120))).map Grid.toRows)
private def box30493_9_gram31_run0 : Option (Grid 12) := box30493_9_gram31_run0Rows.map Grid.ofRows
private theorem box30493_9_gram31_run0_eq : (box30493_9_gram30_left.bind (run row30493Orientation.signs 32 0x821081baa1b3b1a3a382b8a0b860b160a2b3a382a251a041a580b230a0b8b375b075a5b3a2b3a1b3a083b253a253a0414031b560b160a3b8b375b275b175b075a1b38173b860b560b1607120a3b8b375b0758753865382534392635260527532703250324231b5603120)) = box30493_9_gram31_run0 := by decide +kernel

private def box30493_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram31_run0.bind (run row30493Orientation.signs 21 0x821081baa1b3b1a3a382b8a0b860b160a2b3a382a251a041a580b230a0b8b375b075a5b3a2b3a1b3a083))).map Grid.toRows)
private def box30493_9_gram31_run32 : Option (Grid 12) := box30493_9_gram31_run32Rows.map Grid.ofRows
private theorem box30493_9_gram31_run32_eq : (box30493_9_gram31_run0.bind (run row30493Orientation.signs 21 0x821081baa1b3b1a3a382b8a0b860b160a2b3a382a251a041a580b230a0b8b375b075a5b3a2b3a1b3a083)) = box30493_9_gram31_run32 := by decide +kernel

private theorem box30493_9_gram31_run : box30493_9_gram30_left.bind (run row30493Orientation.signs 53 0x821081baa1b3b1a3a382b8a0b860b160a2b3a382a251a041a580b230a0b8b375b075a5b3a2b3a1b3a083b253a253a0414031b560b160a3b8b375b275b175b075a1b38173b860b560b1607120a3b8b375b0758753865382534392635260527532703250324231b5603120) = box30493_9_gram31_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0x821081baa1b3b1a3a382b8a0b860b160a2b3a382a251a041a580b230a0b8b375b075a5b3a2b3a1b3a083b253a253a0414031b560b160a3b8b375b275b175b075a1b38173b860b560b1607120a3b8b375b0758753865382534392635260527532703250324231b5603120 box30493_9_gram31_run0_eq (box30493_9_gram31_run32_eq)

def box30493_9_gram31 : Tree 12 := .close 53 0x821081baa1b3b1a3a382b8a0b860b160a2b3a382a251a041a580b230a0b8b375b075a5b3a2b3a1b3a083b253a253a0414031b560b160a3b8b375b275b175b075a1b38173b860b560b1607120a3b8b375b0758753865382534392635260527532703250324231b5603120
private theorem box30493_9_gram31_checked : box30493_9_gram31.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram31_run (by decide +kernel)

private def box30493_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram30_right.bind (run row30493Orientation.signs 32 0x81baa185a5b3a382a251b8a0a580b860b560b16081baa085b375b075a5b3a2b3a1b3a283a083b153a581a0414031b560b160b230a3b8b375b275b075a1b3817343924231b860b560b16071203120a3b8b375b0758753865382536153215363526052753270325032b5603120))).map Grid.toRows)
private def box30493_9_gram32_run0 : Option (Grid 12) := box30493_9_gram32_run0Rows.map Grid.ofRows
private theorem box30493_9_gram32_run0_eq : (box30493_9_gram30_right.bind (run row30493Orientation.signs 32 0x81baa185a5b3a382a251b8a0a580b860b560b16081baa085b375b075a5b3a2b3a1b3a283a083b153a581a0414031b560b160b230a3b8b375b275b075a1b3817343924231b860b560b16071203120a3b8b375b0758753865382536153215363526052753270325032b5603120)) = box30493_9_gram32_run0 := by decide +kernel

private def box30493_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram32_run0.bind (run row30493Orientation.signs 22 0x81baa185a5b3a382a251b8a0a580b860b560b16081baa085b375b075a5b3a2b3a1b3a283a083b153a581a041))).map Grid.toRows)
private def box30493_9_gram32_run32 : Option (Grid 12) := box30493_9_gram32_run32Rows.map Grid.ofRows
private theorem box30493_9_gram32_run32_eq : (box30493_9_gram32_run0.bind (run row30493Orientation.signs 22 0x81baa185a5b3a382a251b8a0a580b860b560b16081baa085b375b075a5b3a2b3a1b3a283a083b153a581a041)) = box30493_9_gram32_run32 := by decide +kernel

private theorem box30493_9_gram32_run : box30493_9_gram30_right.bind (run row30493Orientation.signs 54 0x81baa185a5b3a382a251b8a0a580b860b560b16081baa085b375b075a5b3a2b3a1b3a283a083b153a581a0414031b560b160b230a3b8b375b275b075a1b3817343924231b860b560b16071203120a3b8b375b0758753865382536153215363526052753270325032b5603120) = box30493_9_gram32_run32 :=
  run_from_eq row30493Orientation.signs 32 22 0x81baa185a5b3a382a251b8a0a580b860b560b16081baa085b375b075a5b3a2b3a1b3a283a083b153a581a0414031b560b160b230a3b8b375b275b075a1b3817343924231b860b560b16071203120a3b8b375b0758753865382536153215363526052753270325032b5603120 box30493_9_gram32_run0_eq (box30493_9_gram32_run32_eq)

def box30493_9_gram32 : Tree 12 := .close 54 0x81baa185a5b3a382a251b8a0a580b860b560b16081baa085b375b075a5b3a2b3a1b3a283a083b153a581a0414031b560b160b230a3b8b375b275b075a1b3817343924231b860b560b16071203120a3b8b375b0758753865382536153215363526052753270325032b5603120
private theorem box30493_9_gram32_checked : box30493_9_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram32_run (by decide +kernel)

def box30493_9_gram30 : Tree 12 := .split 13 0xb860b07580738753753275627632765086532153635260525032 2 3 (78020050686949) box30493_9_gram31 box30493_9_gram32
private theorem box30493_9_gram30_checked : box30493_9_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram30_run box30493_9_gram30_left_eq box30493_9_gram30_right_eq box30493_9_gram31_checked box30493_9_gram32_checked

private def box30493_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram29_right.bind (run row30493Orientation.signs 13 0xa3b8b860b160b375b075807387538653b1536352605275325032))).map Grid.toRows)
private def box30493_9_gram33_run0 : Option (Grid 12) := box30493_9_gram33_run0Rows.map Grid.ofRows
private theorem box30493_9_gram33_run0_eq : (box30493_9_gram29_right.bind (run row30493Orientation.signs 13 0xa3b8b860b160b375b075807387538653b1536352605275325032)) = box30493_9_gram33_run0 := by decide +kernel

private theorem box30493_9_gram33_run : box30493_9_gram29_right.bind (run row30493Orientation.signs 13 0xa3b8b860b160b375b075807387538653b1536352605275325032) = box30493_9_gram33_run0 :=
  box30493_9_gram33_run0_eq

private def box30493_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram33_run0 0 0 2 3 (78020050686949) false).map Grid.toRows)
private def box30493_9_gram33_left : Option (Grid 12) := box30493_9_gram33_leftRows.map Grid.ofRows
private theorem box30493_9_gram33_left_eq : splitChild? row30493Orientation.signs box30493_9_gram33_run0 0 0 2 3 (78020050686949) false = box30493_9_gram33_left := by decide +kernel

private def box30493_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram33_run0 0 0 2 3 (78020050686949) true).map Grid.toRows)
private def box30493_9_gram33_right : Option (Grid 12) := box30493_9_gram33_rightRows.map Grid.ofRows
private theorem box30493_9_gram33_right_eq : splitChild? row30493Orientation.signs box30493_9_gram33_run0 0 0 2 3 (78020050686949) true = box30493_9_gram33_right := by decide +kernel

private def box30493_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram33_left.bind (run row30493Orientation.signs 32 0x81baa185a194a5b3a982a382b1759175a2b38173b2539732b280b860b56071203120a3b89286b375b075a2839853b860b560816061502150b07580739563875386538253635260529532753270325032))).map Grid.toRows)
private def box30493_9_gram34_run0 : Option (Grid 12) := box30493_9_gram34_run0Rows.map Grid.ofRows
private theorem box30493_9_gram34_run0_eq : (box30493_9_gram33_left.bind (run row30493Orientation.signs 32 0x81baa185a194a5b3a982a382b1759175a2b38173b2539732b280b860b56071203120a3b89286b375b075a2839853b860b560816061502150b07580739563875386538253635260529532753270325032)) = box30493_9_gram34_run0 := by decide +kernel

private def box30493_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram34_run0.bind (run row30493Orientation.signs 8 0x81baa185a194a5b3a982a382b1759175))).map Grid.toRows)
private def box30493_9_gram34_run32 : Option (Grid 12) := box30493_9_gram34_run32Rows.map Grid.ofRows
private theorem box30493_9_gram34_run32_eq : (box30493_9_gram34_run0.bind (run row30493Orientation.signs 8 0x81baa185a194a5b3a982a382b1759175)) = box30493_9_gram34_run32 := by decide +kernel

private theorem box30493_9_gram34_run : box30493_9_gram33_left.bind (run row30493Orientation.signs 40 0x81baa185a194a5b3a982a382b1759175a2b38173b2539732b280b860b56071203120a3b89286b375b075a2839853b860b560816061502150b07580739563875386538253635260529532753270325032) = box30493_9_gram34_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x81baa185a194a5b3a982a382b1759175a2b38173b2539732b280b860b56071203120a3b89286b375b075a2839853b860b560816061502150b07580739563875386538253635260529532753270325032 box30493_9_gram34_run0_eq (box30493_9_gram34_run32_eq)

def box30493_9_gram34 : Tree 12 := .close 40 0x81baa185a194a5b3a982a382b1759175a2b38173b2539732b280b860b56071203120a3b89286b375b075a2839853b860b560816061502150b07580739563875386538253635260529532753270325032
private theorem box30493_9_gram34_checked : box30493_9_gram34.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram34_run (by decide +kernel)

private def box30493_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram33_right.bind (run row30493Orientation.signs 32 0x30a7a7b5a3b5a0b5a5b3a581a381a061a751a6b0a5803180b56081baa7b8a3b8a0b8a185b075a5b3a063a0414031a6b0b860b560b160a3b8b375b075a1b381734392a04142314031a680b860b560b1608160615071203120b375b075a1b3a0838073875386532153635260527532703250323120))).map Grid.toRows)
private def box30493_9_gram35_run0 : Option (Grid 12) := box30493_9_gram35_run0Rows.map Grid.ofRows
private theorem box30493_9_gram35_run0_eq : (box30493_9_gram33_right.bind (run row30493Orientation.signs 32 0x30a7a7b5a3b5a0b5a5b3a581a381a061a751a6b0a5803180b56081baa7b8a3b8a0b8a185b075a5b3a063a0414031a6b0b860b560b160a3b8b375b075a1b381734392a04142314031a680b860b560b1608160615071203120b375b075a1b3a0838073875386532153635260527532703250323120)) = box30493_9_gram35_run0 := by decide +kernel

private def box30493_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram35_run0.bind (run row30493Orientation.signs 26 0x30a7a7b5a3b5a0b5a5b3a581a381a061a751a6b0a5803180b56081baa7b8a3b8a0b8a185b075a5b3a063a0414031a6b0b860b560))).map Grid.toRows)
private def box30493_9_gram35_run32 : Option (Grid 12) := box30493_9_gram35_run32Rows.map Grid.ofRows
private theorem box30493_9_gram35_run32_eq : (box30493_9_gram35_run0.bind (run row30493Orientation.signs 26 0x30a7a7b5a3b5a0b5a5b3a581a381a061a751a6b0a5803180b56081baa7b8a3b8a0b8a185b075a5b3a063a0414031a6b0b860b560)) = box30493_9_gram35_run32 := by decide +kernel

private theorem box30493_9_gram35_run : box30493_9_gram33_right.bind (run row30493Orientation.signs 58 0x30a7a7b5a3b5a0b5a5b3a581a381a061a751a6b0a5803180b56081baa7b8a3b8a0b8a185b075a5b3a063a0414031a6b0b860b560b160a3b8b375b075a1b381734392a04142314031a680b860b560b1608160615071203120b375b075a1b3a0838073875386532153635260527532703250323120) = box30493_9_gram35_run32 :=
  run_from_eq row30493Orientation.signs 32 26 0x30a7a7b5a3b5a0b5a5b3a581a381a061a751a6b0a5803180b56081baa7b8a3b8a0b8a185b075a5b3a063a0414031a6b0b860b560b160a3b8b375b075a1b381734392a04142314031a680b860b560b1608160615071203120b375b075a1b3a0838073875386532153635260527532703250323120 box30493_9_gram35_run0_eq (box30493_9_gram35_run32_eq)

def box30493_9_gram35 : Tree 12 := .close 58 0x30a7a7b5a3b5a0b5a5b3a581a381a061a751a6b0a5803180b56081baa7b8a3b8a0b8a185b075a5b3a063a0414031a6b0b860b560b160a3b8b375b075a1b381734392a04142314031a680b860b560b1608160615071203120b375b075a1b3a0838073875386532153635260527532703250323120
private theorem box30493_9_gram35_checked : box30493_9_gram35.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram35_run (by decide +kernel)

def box30493_9_gram33 : Tree 12 := .split 13 0xa3b8b860b160b375b075807387538653b1536352605275325032 2 3 (78020050686949) box30493_9_gram34 box30493_9_gram35
private theorem box30493_9_gram33_checked : box30493_9_gram33.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram33_run box30493_9_gram33_left_eq box30493_9_gram33_right_eq box30493_9_gram34_checked box30493_9_gram35_checked

def box30493_9_gram29 : Tree 12 := .split 1 0x7032 3 5 (-109644673430318) box30493_9_gram30 box30493_9_gram33
private theorem box30493_9_gram29_checked : box30493_9_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram29_run box30493_9_gram29_left_eq box30493_9_gram29_right_eq box30493_9_gram30_checked box30493_9_gram33_checked

def box30493_9_gram21 : Tree 12 := .split 0 0x0 2 3 (73047083066491) box30493_9_gram22 box30493_9_gram29
private theorem box30493_9_gram21_checked : box30493_9_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram21_run box30493_9_gram21_left_eq box30493_9_gram21_right_eq box30493_9_gram22_checked box30493_9_gram29_checked

private theorem box30493_9_gram36_run : box30493_9_gram20_right.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram20_right :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram20_right

private def box30493_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram20_right 0 0 2 3 (73047083066491) false).map Grid.toRows)
private def box30493_9_gram36_left : Option (Grid 12) := box30493_9_gram36_leftRows.map Grid.ofRows
private theorem box30493_9_gram36_left_eq : splitChild? row30493Orientation.signs box30493_9_gram20_right 0 0 2 3 (73047083066491) false = box30493_9_gram36_left := by decide +kernel

private def box30493_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram20_right 0 0 2 3 (73047083066491) true).map Grid.toRows)
private def box30493_9_gram36_right : Option (Grid 12) := box30493_9_gram36_rightRows.map Grid.ofRows
private theorem box30493_9_gram36_right_eq : splitChild? row30493Orientation.signs box30493_9_gram20_right 0 0 2 3 (73047083066491) true = box30493_9_gram36_right := by decide +kernel

private def box30493_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram36_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_9_gram37_run0 : Option (Grid 12) := box30493_9_gram37_run0Rows.map Grid.ofRows
private theorem box30493_9_gram37_run0_eq : (box30493_9_gram36_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_9_gram37_run0 := by decide +kernel

private theorem box30493_9_gram37_run : box30493_9_gram36_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_9_gram37_run0 :=
  box30493_9_gram37_run0_eq

private def box30493_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram37_run0 0 0 3 5 (-98134371221198) false).map Grid.toRows)
private def box30493_9_gram37_left : Option (Grid 12) := box30493_9_gram37_leftRows.map Grid.ofRows
private theorem box30493_9_gram37_left_eq : splitChild? row30493Orientation.signs box30493_9_gram37_run0 0 0 3 5 (-98134371221198) false = box30493_9_gram37_left := by decide +kernel

private def box30493_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram37_run0 0 0 3 5 (-98134371221198) true).map Grid.toRows)
private def box30493_9_gram37_right : Option (Grid 12) := box30493_9_gram37_rightRows.map Grid.ofRows
private theorem box30493_9_gram37_right_eq : splitChild? row30493Orientation.signs box30493_9_gram37_run0 0 0 3 5 (-98134371221198) true = box30493_9_gram37_right := by decide +kernel

private def box30493_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram37_left.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a382a581a23181baa194a2b3a1b3b1a3a982a382a194a2b3a1b3a982a3823175a2b3a382b276b1759175a2b3a28376507120a3b89286b8539853b86081602150b276b375b07597837683807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_9_gram38_run0 : Option (Grid 12) := box30493_9_gram38_run0Rows.map Grid.ofRows
private theorem box30493_9_gram38_run0_eq : (box30493_9_gram37_left.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a382a581a23181baa194a2b3a1b3b1a3a982a382a194a2b3a1b3a982a3823175a2b3a382b276b1759175a2b3a28376507120a3b89286b8539853b86081602150b276b375b07597837683807395638753865382536352605275325032)) = box30493_9_gram38_run0 := by decide +kernel

private def box30493_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram38_run0.bind (run row30493Orientation.signs 18 0xa185a194a5b3a982a382a581a23181baa194a2b3a1b3b1a3a982a382a194a2b3a1b3a982))).map Grid.toRows)
private def box30493_9_gram38_run32 : Option (Grid 12) := box30493_9_gram38_run32Rows.map Grid.ofRows
private theorem box30493_9_gram38_run32_eq : (box30493_9_gram38_run0.bind (run row30493Orientation.signs 18 0xa185a194a5b3a982a382a581a23181baa194a2b3a1b3b1a3a982a382a194a2b3a1b3a982)) = box30493_9_gram38_run32 := by decide +kernel

private theorem box30493_9_gram38_run : box30493_9_gram37_left.bind (run row30493Orientation.signs 50 0xa185a194a5b3a982a382a581a23181baa194a2b3a1b3b1a3a982a382a194a2b3a1b3a982a3823175a2b3a382b276b1759175a2b3a28376507120a3b89286b8539853b86081602150b276b375b07597837683807395638753865382536352605275325032) = box30493_9_gram38_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0xa185a194a5b3a982a382a581a23181baa194a2b3a1b3b1a3a982a382a194a2b3a1b3a982a3823175a2b3a382b276b1759175a2b3a28376507120a3b89286b8539853b86081602150b276b375b07597837683807395638753865382536352605275325032 box30493_9_gram38_run0_eq (box30493_9_gram38_run32_eq)

def box30493_9_gram38 : Tree 12 := .close 50 0xa185a194a5b3a982a382a581a23181baa194a2b3a1b3b1a3a982a382a194a2b3a1b3a982a3823175a2b3a382b276b1759175a2b3a28376507120a3b89286b8539853b86081602150b276b375b07597837683807395638753865382536352605275325032
private theorem box30493_9_gram38_checked : box30493_9_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram38_run (by decide +kernel)

private def box30493_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram37_right.bind (run row30493Orientation.signs 32 0x3196617591a4a194a1b3b1a3a982a382a231b175a194a2b3a1b3a982a38291753175a2b3a2837120a3b89286b276b175b8539853b860716076502150b375b0757683807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_9_gram39_run0 : Option (Grid 12) := box30493_9_gram39_run0Rows.map Grid.ofRows
private theorem box30493_9_gram39_run0_eq : (box30493_9_gram37_right.bind (run row30493Orientation.signs 32 0x3196617591a4a194a1b3b1a3a982a382a231b175a194a2b3a1b3a982a38291753175a2b3a2837120a3b89286b276b175b8539853b860716076502150b375b0757683807395638753865382536352605275325032)) = box30493_9_gram39_run0 := by decide +kernel

private def box30493_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram39_run0.bind (run row30493Orientation.signs 10 0x3196617591a4a194a1b3b1a3a982a382a231b175))).map Grid.toRows)
private def box30493_9_gram39_run32 : Option (Grid 12) := box30493_9_gram39_run32Rows.map Grid.ofRows
private theorem box30493_9_gram39_run32_eq : (box30493_9_gram39_run0.bind (run row30493Orientation.signs 10 0x3196617591a4a194a1b3b1a3a982a382a231b175)) = box30493_9_gram39_run32 := by decide +kernel

private theorem box30493_9_gram39_run : box30493_9_gram37_right.bind (run row30493Orientation.signs 42 0x3196617591a4a194a1b3b1a3a982a382a231b175a194a2b3a1b3a982a38291753175a2b3a2837120a3b89286b276b175b8539853b860716076502150b375b0757683807395638753865382536352605275325032) = box30493_9_gram39_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0x3196617591a4a194a1b3b1a3a982a382a231b175a194a2b3a1b3a982a38291753175a2b3a2837120a3b89286b276b175b8539853b860716076502150b375b0757683807395638753865382536352605275325032 box30493_9_gram39_run0_eq (box30493_9_gram39_run32_eq)

def box30493_9_gram39 : Tree 12 := .close 42 0x3196617591a4a194a1b3b1a3a982a382a231b175a194a2b3a1b3a982a38291753175a2b3a2837120a3b89286b276b175b8539853b860716076502150b375b0757683807395638753865382536352605275325032
private theorem box30493_9_gram39_checked : box30493_9_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram39_run (by decide +kernel)

def box30493_9_gram37 : Tree 12 := .split 1 0x7032 3 5 (-98134371221198) box30493_9_gram38 box30493_9_gram39
private theorem box30493_9_gram37_checked : box30493_9_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram37_run box30493_9_gram37_left_eq box30493_9_gram37_right_eq box30493_9_gram38_checked box30493_9_gram39_checked

private def box30493_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram36_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_9_gram40_run0 : Option (Grid 12) := box30493_9_gram40_run0Rows.map Grid.ofRows
private theorem box30493_9_gram40_run0_eq : (box30493_9_gram36_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_9_gram40_run0 := by decide +kernel

private theorem box30493_9_gram40_run : box30493_9_gram36_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_9_gram40_run0 :=
  box30493_9_gram40_run0_eq

private def box30493_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram40_run0 0 0 3 5 (-98134371221198) false).map Grid.toRows)
private def box30493_9_gram40_left : Option (Grid 12) := box30493_9_gram40_leftRows.map Grid.ofRows
private theorem box30493_9_gram40_left_eq : splitChild? row30493Orientation.signs box30493_9_gram40_run0 0 0 3 5 (-98134371221198) false = box30493_9_gram40_left := by decide +kernel

private def box30493_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram40_run0 0 0 3 5 (-98134371221198) true).map Grid.toRows)
private def box30493_9_gram40_right : Option (Grid 12) := box30493_9_gram40_rightRows.map Grid.ofRows
private theorem box30493_9_gram40_right_eq : splitChild? row30493Orientation.signs box30493_9_gram40_run0 0 0 3 5 (-98134371221198) true = box30493_9_gram40_right := by decide +kernel

private def box30493_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram40_left.bind (run row30493Orientation.signs 13 0x92869853b860b075807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_9_gram41_run0 : Option (Grid 12) := box30493_9_gram41_run0Rows.map Grid.ofRows
private theorem box30493_9_gram41_run0_eq : (box30493_9_gram40_left.bind (run row30493Orientation.signs 13 0x92869853b860b075807395638753865382536352605275325032)) = box30493_9_gram41_run0 := by decide +kernel

private theorem box30493_9_gram41_run : box30493_9_gram40_left.bind (run row30493Orientation.signs 13 0x92869853b860b075807395638753865382536352605275325032) = box30493_9_gram41_run0 :=
  box30493_9_gram41_run0_eq

private def box30493_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram41_run0 0 0 2 3 (78020050686949) false).map Grid.toRows)
private def box30493_9_gram41_left : Option (Grid 12) := box30493_9_gram41_leftRows.map Grid.ofRows
private theorem box30493_9_gram41_left_eq : splitChild? row30493Orientation.signs box30493_9_gram41_run0 0 0 2 3 (78020050686949) false = box30493_9_gram41_left := by decide +kernel

private def box30493_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram41_run0 0 0 2 3 (78020050686949) true).map Grid.toRows)
private def box30493_9_gram41_right : Option (Grid 12) := box30493_9_gram41_rightRows.map Grid.ofRows
private theorem box30493_9_gram41_right_eq : splitChild? row30493Orientation.signs box30493_9_gram41_run0 0 0 2 3 (78020050686949) true = box30493_9_gram41_right := by decide +kernel

private def box30493_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram41_left.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194a1b3a982a382b431a231a3b8a185b375b1759175a194a5b3a2b38173a98297324391b860b560816071203120a3b89286b276b3759175b075a2b3a28398537632b860b5607650715021507120a3b8b896b975b375b075978380739563b263a26398538753865382536352605298329532753270325032))).map Grid.toRows)
private def box30493_9_gram42_run0 : Option (Grid 12) := box30493_9_gram42_run0Rows.map Grid.ofRows
private theorem box30493_9_gram42_run0_eq : (box30493_9_gram41_left.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194a1b3a982a382b431a231a3b8a185b375b1759175a194a5b3a2b38173a98297324391b860b560816071203120a3b89286b276b3759175b075a2b3a28398537632b860b5607650715021507120a3b8b896b975b375b075978380739563b263a26398538753865382536352605298329532753270325032)) = box30493_9_gram42_run0 := by decide +kernel

private def box30493_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram42_run0.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194a1b3a982a382b431a231a3b8a185b375b1759175a194a5b3a2b38173a98297324391b860b560816071203120a3b89286b276b3759175))).map Grid.toRows)
private def box30493_9_gram42_run32 : Option (Grid 12) := box30493_9_gram42_run32Rows.map Grid.ofRows
private theorem box30493_9_gram42_run32_eq : (box30493_9_gram42_run0.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194a1b3a982a382b431a231a3b8a185b375b1759175a194a5b3a2b38173a98297324391b860b560816071203120a3b89286b276b3759175)) = box30493_9_gram42_run32 := by decide +kernel

private theorem box30493_9_gram42_run : box30493_9_gram41_left.bind (run row30493Orientation.signs 64 0x71b57195b1a491a4a194a1b3a982a382b431a231a3b8a185b375b1759175a194a5b3a2b38173a98297324391b860b560816071203120a3b89286b276b3759175b075a2b3a28398537632b860b5607650715021507120a3b8b896b975b375b075978380739563b263a26398538753865382536352605298329532753270325032) = box30493_9_gram42_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0x71b57195b1a491a4a194a1b3a982a382b431a231a3b8a185b375b1759175a194a5b3a2b38173a98297324391b860b560816071203120a3b89286b276b3759175b075a2b3a28398537632b860b5607650715021507120a3b8b896b975b375b075978380739563b263a26398538753865382536352605298329532753270325032 box30493_9_gram42_run0_eq (box30493_9_gram42_run32_eq)

def box30493_9_gram42 : Tree 12 := .close 64 0x71b57195b1a491a4a194a1b3a982a382b431a231a3b8a185b375b1759175a194a5b3a2b38173a98297324391b860b560816071203120a3b89286b276b3759175b075a2b3a28398537632b860b5607650715021507120a3b8b896b975b375b075978380739563b263a26398538753865382536352605298329532753270325032
private theorem box30493_9_gram42_checked : box30493_9_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram42_run (by decide +kernel)

private def box30493_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram41_right.bind (run row30493Orientation.signs 32 0x31baa3b8b375b175a194a982a231b860b560a3b8a185b3759175b075a5b3a2b3b560b23071203120a3b89286b375b0759783a2839853b860b56081602150a3b8b375b07580739563b263875386538253635260529832753270325032))).map Grid.toRows)
private def box30493_9_gram43_run0 : Option (Grid 12) := box30493_9_gram43_run0Rows.map Grid.ofRows
private theorem box30493_9_gram43_run0_eq : (box30493_9_gram41_right.bind (run row30493Orientation.signs 32 0x31baa3b8b375b175a194a982a231b860b560a3b8a185b3759175b075a5b3a2b3b560b23071203120a3b89286b375b0759783a2839853b860b56081602150a3b8b375b07580739563b263875386538253635260529832753270325032)) = box30493_9_gram43_run0 := by decide +kernel

private def box30493_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram43_run0.bind (run row30493Orientation.signs 14 0x31baa3b8b375b175a194a982a231b860b560a3b8a185b3759175b075))).map Grid.toRows)
private def box30493_9_gram43_run32 : Option (Grid 12) := box30493_9_gram43_run32Rows.map Grid.ofRows
private theorem box30493_9_gram43_run32_eq : (box30493_9_gram43_run0.bind (run row30493Orientation.signs 14 0x31baa3b8b375b175a194a982a231b860b560a3b8a185b3759175b075)) = box30493_9_gram43_run32 := by decide +kernel

private theorem box30493_9_gram43_run : box30493_9_gram41_right.bind (run row30493Orientation.signs 46 0x31baa3b8b375b175a194a982a231b860b560a3b8a185b3759175b075a5b3a2b3b560b23071203120a3b89286b375b0759783a2839853b860b56081602150a3b8b375b07580739563b263875386538253635260529832753270325032) = box30493_9_gram43_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x31baa3b8b375b175a194a982a231b860b560a3b8a185b3759175b075a5b3a2b3b560b23071203120a3b89286b375b0759783a2839853b860b56081602150a3b8b375b07580739563b263875386538253635260529832753270325032 box30493_9_gram43_run0_eq (box30493_9_gram43_run32_eq)

def box30493_9_gram43 : Tree 12 := .close 46 0x31baa3b8b375b175a194a982a231b860b560a3b8a185b3759175b075a5b3a2b3b560b23071203120a3b89286b375b0759783a2839853b860b56081602150a3b8b375b07580739563b263875386538253635260529832753270325032
private theorem box30493_9_gram43_checked : box30493_9_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram43_run (by decide +kernel)

def box30493_9_gram41 : Tree 12 := .split 13 0x92869853b860b075807395638753865382536352605275325032 2 3 (78020050686949) box30493_9_gram42 box30493_9_gram43
private theorem box30493_9_gram41_checked : box30493_9_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram41_run box30493_9_gram41_left_eq box30493_9_gram41_right_eq box30493_9_gram42_checked box30493_9_gram43_checked

private def box30493_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram40_right.bind (run row30493Orientation.signs 12 0xa3b8b853b860b375b0758073875386536352605275325032))).map Grid.toRows)
private def box30493_9_gram44_run0 : Option (Grid 12) := box30493_9_gram44_run0Rows.map Grid.ofRows
private theorem box30493_9_gram44_run0_eq : (box30493_9_gram40_right.bind (run row30493Orientation.signs 12 0xa3b8b853b860b375b0758073875386536352605275325032)) = box30493_9_gram44_run0 := by decide +kernel

private theorem box30493_9_gram44_run : box30493_9_gram40_right.bind (run row30493Orientation.signs 12 0xa3b8b853b860b375b0758073875386536352605275325032) = box30493_9_gram44_run0 :=
  box30493_9_gram44_run0_eq

private def box30493_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram44_run0 0 0 2 3 (78020050686949) false).map Grid.toRows)
private def box30493_9_gram44_left : Option (Grid 12) := box30493_9_gram44_leftRows.map Grid.ofRows
private theorem box30493_9_gram44_left_eq : splitChild? row30493Orientation.signs box30493_9_gram44_run0 0 0 2 3 (78020050686949) false = box30493_9_gram44_left := by decide +kernel

private def box30493_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram44_run0 0 0 2 3 (78020050686949) true).map Grid.toRows)
private def box30493_9_gram44_right : Option (Grid 12) := box30493_9_gram44_rightRows.map Grid.ofRows
private theorem box30493_9_gram44_right_eq : splitChild? row30493Orientation.signs box30493_9_gram44_run0 0 0 2 3 (78020050686949) true = box30493_9_gram44_right := by decide +kernel

private def box30493_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram44_left.bind (run row30493Orientation.signs 32 0x31bab175a194a1b3a982a382712031209286b1759175a2b398539753a3829832715021507120b276b375a2b37683a283956386537653b253825363529532753270325032))).map Grid.toRows)
private def box30493_9_gram45_run0 : Option (Grid 12) := box30493_9_gram45_run0Rows.map Grid.ofRows
private theorem box30493_9_gram45_run0_eq : (box30493_9_gram44_left.bind (run row30493Orientation.signs 32 0x31bab175a194a1b3a982a382712031209286b1759175a2b398539753a3829832715021507120b276b375a2b37683a283956386537653b253825363529532753270325032)) = box30493_9_gram45_run0 := by decide +kernel

private def box30493_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram45_run0.bind (run row30493Orientation.signs 2 0x31bab175))).map Grid.toRows)
private def box30493_9_gram45_run32 : Option (Grid 12) := box30493_9_gram45_run32Rows.map Grid.ofRows
private theorem box30493_9_gram45_run32_eq : (box30493_9_gram45_run0.bind (run row30493Orientation.signs 2 0x31bab175)) = box30493_9_gram45_run32 := by decide +kernel

private theorem box30493_9_gram45_run : box30493_9_gram44_left.bind (run row30493Orientation.signs 34 0x31bab175a194a1b3a982a382712031209286b1759175a2b398539753a3829832715021507120b276b375a2b37683a283956386537653b253825363529532753270325032) = box30493_9_gram45_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x31bab175a194a1b3a982a382712031209286b1759175a2b398539753a3829832715021507120b276b375a2b37683a283956386537653b253825363529532753270325032 box30493_9_gram45_run0_eq (box30493_9_gram45_run32_eq)

def box30493_9_gram45 : Tree 12 := .close 34 0x31bab175a194a1b3a982a382712031209286b1759175a2b398539753a3829832715021507120b276b375a2b37683a283956386537653b253825363529532753270325032
private theorem box30493_9_gram45_checked : box30493_9_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram45_run (by decide +kernel)

private def box30493_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram44_right.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982b431a231a280a3b8a0b8a185b375b1759175b075a5b3a083817343924391b860b560712031204210a3b89286b3759175b0759783985342314031b86021507120312080739563a2638753865382532153635260529832753270325032))).map Grid.toRows)
private def box30493_9_gram46_run0 : Option (Grid 12) := box30493_9_gram46_run0Rows.map Grid.ofRows
private theorem box30493_9_gram46_run0_eq : (box30493_9_gram44_right.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982b431a231a280a3b8a0b8a185b375b1759175b075a5b3a083817343924391b860b560712031204210a3b89286b3759175b0759783985342314031b86021507120312080739563a2638753865382532153635260529832753270325032)) = box30493_9_gram46_run0 := by decide +kernel

private def box30493_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram46_run0.bind (run row30493Orientation.signs 18 0xb1a4a194a1b3a982b431a231a280a3b8a0b8a185b375b1759175b075a5b3a08381734392))).map Grid.toRows)
private def box30493_9_gram46_run32 : Option (Grid 12) := box30493_9_gram46_run32Rows.map Grid.ofRows
private theorem box30493_9_gram46_run32_eq : (box30493_9_gram46_run0.bind (run row30493Orientation.signs 18 0xb1a4a194a1b3a982b431a231a280a3b8a0b8a185b375b1759175b075a5b3a08381734392)) = box30493_9_gram46_run32 := by decide +kernel

private theorem box30493_9_gram46_run : box30493_9_gram44_right.bind (run row30493Orientation.signs 50 0xb1a4a194a1b3a982b431a231a280a3b8a0b8a185b375b1759175b075a5b3a083817343924391b860b560712031204210a3b89286b3759175b0759783985342314031b86021507120312080739563a2638753865382532153635260529832753270325032) = box30493_9_gram46_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0xb1a4a194a1b3a982b431a231a280a3b8a0b8a185b375b1759175b075a5b3a083817343924391b860b560712031204210a3b89286b3759175b0759783985342314031b86021507120312080739563a2638753865382532153635260529832753270325032 box30493_9_gram46_run0_eq (box30493_9_gram46_run32_eq)

def box30493_9_gram46 : Tree 12 := .close 50 0xb1a4a194a1b3a982b431a231a280a3b8a0b8a185b375b1759175b075a5b3a083817343924391b860b560712031204210a3b89286b3759175b0759783985342314031b86021507120312080739563a2638753865382532153635260529832753270325032
private theorem box30493_9_gram46_checked : box30493_9_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram46_run (by decide +kernel)

def box30493_9_gram44 : Tree 12 := .split 12 0xa3b8b853b860b375b0758073875386536352605275325032 2 3 (78020050686949) box30493_9_gram45 box30493_9_gram46
private theorem box30493_9_gram44_checked : box30493_9_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram44_run box30493_9_gram44_left_eq box30493_9_gram44_right_eq box30493_9_gram45_checked box30493_9_gram46_checked

def box30493_9_gram40 : Tree 12 := .split 1 0x7032 3 5 (-98134371221198) box30493_9_gram41 box30493_9_gram44
private theorem box30493_9_gram40_checked : box30493_9_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram40_run box30493_9_gram40_left_eq box30493_9_gram40_right_eq box30493_9_gram41_checked box30493_9_gram44_checked

def box30493_9_gram36 : Tree 12 := .split 0 0x0 2 3 (73047083066491) box30493_9_gram37 box30493_9_gram40
private theorem box30493_9_gram36_checked : box30493_9_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram36_run box30493_9_gram36_left_eq box30493_9_gram36_right_eq box30493_9_gram37_checked box30493_9_gram40_checked

def box30493_9_gram20 : Tree 12 := .split 2 0x87929832 3 5 (-103889522325758) box30493_9_gram21 box30493_9_gram36
theorem box30493_9_gram20_checked : box30493_9_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram20_run box30493_9_gram20_left_eq box30493_9_gram20_right_eq box30493_9_gram21_checked box30493_9_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
