module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.Bounds

/-! # Gram checks for row 30493 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram31_left.bind (run row30493Orientation.signs 1 0x9532))).map Grid.toRows)
private def box30493_7_gram32_run0 : Option (Grid 12) := box30493_7_gram32_run0Rows.map Grid.ofRows
private theorem box30493_7_gram32_run0_eq : (box30493_7_gram31_left.bind (run row30493Orientation.signs 1 0x9532)) = box30493_7_gram32_run0 := by decide +kernel

private theorem box30493_7_gram32_run : box30493_7_gram31_left.bind (run row30493Orientation.signs 1 0x9532) = box30493_7_gram32_run0 :=
  box30493_7_gram32_run0_eq

private def box30493_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram32_run0 0 0 2 3 (79145591760653) false).map Grid.toRows)
private def box30493_7_gram32_left : Option (Grid 12) := box30493_7_gram32_leftRows.map Grid.ofRows
private theorem box30493_7_gram32_left_eq : splitChild? row30493Orientation.signs box30493_7_gram32_run0 0 0 2 3 (79145591760653) false = box30493_7_gram32_left := by decide +kernel

private def box30493_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram32_run0 0 0 2 3 (79145591760653) true).map Grid.toRows)
private def box30493_7_gram32_right : Option (Grid 12) := box30493_7_gram32_rightRows.map Grid.ofRows
private theorem box30493_7_gram32_right_eq : splitChild? row30493Orientation.signs box30493_7_gram32_run0 0 0 2 3 (79145591760653) true = box30493_7_gram32_right := by decide +kernel

private def box30493_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram32_left.bind (run row30493Orientation.signs 3 0x879298327032))).map Grid.toRows)
private def box30493_7_gram33_run0 : Option (Grid 12) := box30493_7_gram33_run0Rows.map Grid.ofRows
private theorem box30493_7_gram33_run0_eq : (box30493_7_gram32_left.bind (run row30493Orientation.signs 3 0x879298327032)) = box30493_7_gram33_run0 := by decide +kernel

private theorem box30493_7_gram33_run : box30493_7_gram32_left.bind (run row30493Orientation.signs 3 0x879298327032) = box30493_7_gram33_run0 :=
  box30493_7_gram33_run0_eq

private def box30493_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram33_run0 0 0 3 5 (-102345187875804) false).map Grid.toRows)
private def box30493_7_gram33_left : Option (Grid 12) := box30493_7_gram33_leftRows.map Grid.ofRows
private theorem box30493_7_gram33_left_eq : splitChild? row30493Orientation.signs box30493_7_gram33_run0 0 0 3 5 (-102345187875804) false = box30493_7_gram33_left := by decide +kernel

private def box30493_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram33_run0 0 0 3 5 (-102345187875804) true).map Grid.toRows)
private def box30493_7_gram33_right : Option (Grid 12) := box30493_7_gram33_rightRows.map Grid.ofRows
private theorem box30493_7_gram33_right_eq : splitChild? row30493Orientation.signs box30493_7_gram33_run0 0 0 3 5 (-102345187875804) true = box30493_7_gram33_right := by decide +kernel

private theorem box30493_7_gram34_run : box30493_7_gram33_left.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram33_left :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram33_left

private def box30493_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram33_left 0 0 2 3 (73345692731866) false).map Grid.toRows)
private def box30493_7_gram34_left : Option (Grid 12) := box30493_7_gram34_leftRows.map Grid.ofRows
private theorem box30493_7_gram34_left_eq : splitChild? row30493Orientation.signs box30493_7_gram33_left 0 0 2 3 (73345692731866) false = box30493_7_gram34_left := by decide +kernel

private def box30493_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram33_left 0 0 2 3 (73345692731866) true).map Grid.toRows)
private def box30493_7_gram34_right : Option (Grid 12) := box30493_7_gram34_rightRows.map Grid.ofRows
private theorem box30493_7_gram34_right_eq : splitChild? row30493Orientation.signs box30493_7_gram33_left 0 0 2 3 (73345692731866) true = box30493_7_gram34_right := by decide +kernel

private def box30493_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram34_left.bind (run row30493Orientation.signs 19 0x9286b075b5607120b0759853b5602150b0758073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_7_gram35_run0 : Option (Grid 12) := box30493_7_gram35_run0Rows.map Grid.ofRows
private theorem box30493_7_gram35_run0_eq : (box30493_7_gram34_left.bind (run row30493Orientation.signs 19 0x9286b075b5607120b0759853b5602150b0758073956387538653825363526052753270325032)) = box30493_7_gram35_run0 := by decide +kernel

private theorem box30493_7_gram35_run : box30493_7_gram34_left.bind (run row30493Orientation.signs 19 0x9286b075b5607120b0759853b5602150b0758073956387538653825363526052753270325032) = box30493_7_gram35_run0 :=
  box30493_7_gram35_run0_eq

private def box30493_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram35_run0 0 0 3 5 (-108145086904591) false).map Grid.toRows)
private def box30493_7_gram35_left : Option (Grid 12) := box30493_7_gram35_leftRows.map Grid.ofRows
private theorem box30493_7_gram35_left_eq : splitChild? row30493Orientation.signs box30493_7_gram35_run0 0 0 3 5 (-108145086904591) false = box30493_7_gram35_left := by decide +kernel

private def box30493_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram35_run0 0 0 3 5 (-108145086904591) true).map Grid.toRows)
private def box30493_7_gram35_right : Option (Grid 12) := box30493_7_gram35_rightRows.map Grid.ofRows
private theorem box30493_7_gram35_right_eq : splitChild? row30493Orientation.signs box30493_7_gram35_run0 0 0 3 5 (-108145086904591) true = box30493_7_gram35_right := by decide +kernel

private def box30493_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram35_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a3829832a231b160a3b89286a1859185a5b3a2b3b253a25398329532b860b5608160b2303120a3b89286b375b075b860b56061502150807398538753865382536352605275325032))).map Grid.toRows)
private def box30493_7_gram36_run0 : Option (Grid 12) := box30493_7_gram36_run0Rows.map Grid.ofRows
private theorem box30493_7_gram36_run0_eq : (box30493_7_gram35_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a3829832a231b160a3b89286a1859185a5b3a2b3b253a25398329532b860b5608160b2303120a3b89286b375b075b860b56061502150807398538753865382536352605275325032)) = box30493_7_gram36_run0 := by decide +kernel

private def box30493_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram36_run0.bind (run row30493Orientation.signs 8 0xa194a1b3b1a3a982a3829832a231b160))).map Grid.toRows)
private def box30493_7_gram36_run32 : Option (Grid 12) := box30493_7_gram36_run32Rows.map Grid.ofRows
private theorem box30493_7_gram36_run32_eq : (box30493_7_gram36_run0.bind (run row30493Orientation.signs 8 0xa194a1b3b1a3a982a3829832a231b160)) = box30493_7_gram36_run32 := by decide +kernel

private theorem box30493_7_gram36_run : box30493_7_gram35_left.bind (run row30493Orientation.signs 40 0xa194a1b3b1a3a982a3829832a231b160a3b89286a1859185a5b3a2b3b253a25398329532b860b5608160b2303120a3b89286b375b075b860b56061502150807398538753865382536352605275325032) = box30493_7_gram36_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0xa194a1b3b1a3a982a3829832a231b160a3b89286a1859185a5b3a2b3b253a25398329532b860b5608160b2303120a3b89286b375b075b860b56061502150807398538753865382536352605275325032 box30493_7_gram36_run0_eq (box30493_7_gram36_run32_eq)

def box30493_7_gram36 : Tree 12 := .close 40 0xa194a1b3b1a3a982a3829832a231b160a3b89286a1859185a5b3a2b3b253a25398329532b860b5608160b2303120a3b89286b375b075b860b56061502150807398538753865382536352605275325032
private theorem box30493_7_gram36_checked : box30493_7_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram36_run (by decide +kernel)

private def box30493_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram35_right.bind (run row30493Orientation.signs 32 0x719591a4a194a1b3a982a3829732b160712031209286b375b075b194a2b3a283b263b9539853b5602150a3b8b896b975b3759175b07597839563985387538653825363526052953275325032b860b560))).map Grid.toRows)
private def box30493_7_gram37_run0 : Option (Grid 12) := box30493_7_gram37_run0Rows.map Grid.ofRows
private theorem box30493_7_gram37_run0_eq : (box30493_7_gram35_right.bind (run row30493Orientation.signs 32 0x719591a4a194a1b3a982a3829732b160712031209286b375b075b194a2b3a283b263b9539853b5602150a3b8b896b975b3759175b07597839563985387538653825363526052953275325032b860b560)) = box30493_7_gram37_run0 := by decide +kernel

private def box30493_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram37_run0.bind (run row30493Orientation.signs 8 0x719591a4a194a1b3a982a3829732b160))).map Grid.toRows)
private def box30493_7_gram37_run32 : Option (Grid 12) := box30493_7_gram37_run32Rows.map Grid.ofRows
private theorem box30493_7_gram37_run32_eq : (box30493_7_gram37_run0.bind (run row30493Orientation.signs 8 0x719591a4a194a1b3a982a3829732b160)) = box30493_7_gram37_run32 := by decide +kernel

private theorem box30493_7_gram37_run : box30493_7_gram35_right.bind (run row30493Orientation.signs 40 0x719591a4a194a1b3a982a3829732b160712031209286b375b075b194a2b3a283b263b9539853b5602150a3b8b896b975b3759175b07597839563985387538653825363526052953275325032b860b560) = box30493_7_gram37_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x719591a4a194a1b3a982a3829732b160712031209286b375b075b194a2b3a283b263b9539853b5602150a3b8b896b975b3759175b07597839563985387538653825363526052953275325032b860b560 box30493_7_gram37_run0_eq (box30493_7_gram37_run32_eq)

def box30493_7_gram37 : Tree 12 := .close 40 0x719591a4a194a1b3a982a3829732b160712031209286b375b075b194a2b3a283b263b9539853b5602150a3b8b896b975b3759175b07597839563985387538653825363526052953275325032b860b560
private theorem box30493_7_gram37_checked : box30493_7_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram37_run (by decide +kernel)

def box30493_7_gram35 : Tree 12 := .split 19 0x9286b075b5607120b0759853b5602150b0758073956387538653825363526052753270325032 3 5 (-108145086904591) box30493_7_gram36 box30493_7_gram37
private theorem box30493_7_gram35_checked : box30493_7_gram35.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram35_run box30493_7_gram35_left_eq box30493_7_gram35_right_eq box30493_7_gram36_checked box30493_7_gram37_checked

private def box30493_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram34_right.bind (run row30493Orientation.signs 16 0xa3b8b860b375b075b560b075b560b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_7_gram38_run0 : Option (Grid 12) := box30493_7_gram38_run0Rows.map Grid.ofRows
private theorem box30493_7_gram38_run0_eq : (box30493_7_gram34_right.bind (run row30493Orientation.signs 16 0xa3b8b860b375b075b560b075b560b07580738753865363526052753270325032)) = box30493_7_gram38_run0 := by decide +kernel

private theorem box30493_7_gram38_run : box30493_7_gram34_right.bind (run row30493Orientation.signs 16 0xa3b8b860b375b075b560b075b560b07580738753865363526052753270325032) = box30493_7_gram38_run0 :=
  box30493_7_gram38_run0_eq

private def box30493_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram38_run0 0 0 3 5 (-108145086904591) false).map Grid.toRows)
private def box30493_7_gram38_left : Option (Grid 12) := box30493_7_gram38_leftRows.map Grid.ofRows
private theorem box30493_7_gram38_left_eq : splitChild? row30493Orientation.signs box30493_7_gram38_run0 0 0 3 5 (-108145086904591) false = box30493_7_gram38_left := by decide +kernel

private def box30493_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram38_run0 0 0 3 5 (-108145086904591) true).map Grid.toRows)
private def box30493_7_gram38_right : Option (Grid 12) := box30493_7_gram38_rightRows.map Grid.ofRows
private theorem box30493_7_gram38_right_eq : splitChild? row30493Orientation.signs box30493_7_gram38_run0 0 0 3 5 (-108145086904591) true = box30493_7_gram38_right := by decide +kernel

private def box30493_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram38_left.bind (run row30493Orientation.signs 32 0x821081baa185a5b3b860b560b16081baa3b8a185b375b175b075a5b38173b860b560b1608160615071203120a3b8b375b07580738753865321536352605275325032b560))).map Grid.toRows)
private def box30493_7_gram39_run0 : Option (Grid 12) := box30493_7_gram39_run0Rows.map Grid.ofRows
private theorem box30493_7_gram39_run0_eq : (box30493_7_gram38_left.bind (run row30493Orientation.signs 32 0x821081baa185a5b3b860b560b16081baa3b8a185b375b175b075a5b38173b860b560b1608160615071203120a3b8b375b07580738753865321536352605275325032b560)) = box30493_7_gram39_run0 := by decide +kernel

private def box30493_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram39_run0.bind (run row30493Orientation.signs 2 0x821081ba))).map Grid.toRows)
private def box30493_7_gram39_run32 : Option (Grid 12) := box30493_7_gram39_run32Rows.map Grid.ofRows
private theorem box30493_7_gram39_run32_eq : (box30493_7_gram39_run0.bind (run row30493Orientation.signs 2 0x821081ba)) = box30493_7_gram39_run32 := by decide +kernel

private theorem box30493_7_gram39_run : box30493_7_gram38_left.bind (run row30493Orientation.signs 34 0x821081baa185a5b3b860b560b16081baa3b8a185b375b175b075a5b38173b860b560b1608160615071203120a3b8b375b07580738753865321536352605275325032b560) = box30493_7_gram39_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x821081baa185a5b3b860b560b16081baa3b8a185b375b175b075a5b38173b860b560b1608160615071203120a3b8b375b07580738753865321536352605275325032b560 box30493_7_gram39_run0_eq (box30493_7_gram39_run32_eq)

def box30493_7_gram39 : Tree 12 := .close 34 0x821081baa185a5b3b860b560b16081baa3b8a185b375b175b075a5b38173b860b560b1608160615071203120a3b8b375b07580738753865321536352605275325032b560
private theorem box30493_7_gram39_checked : box30493_7_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram39_run (by decide +kernel)

private def box30493_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram38_right.bind (run row30493Orientation.signs 32 0x81baa185b175a194a5b38173a9829832b56071203120a3b89286b3759175b075a2b39853b253a25398329732b280b860b560816071502150a3b89286b375b075a5b3807398639563b8538753865382536352605275325032b560))).map Grid.toRows)
private def box30493_7_gram40_run0 : Option (Grid 12) := box30493_7_gram40_run0Rows.map Grid.ofRows
private theorem box30493_7_gram40_run0_eq : (box30493_7_gram38_right.bind (run row30493Orientation.signs 32 0x81baa185b175a194a5b38173a9829832b56071203120a3b89286b3759175b075a2b39853b253a25398329732b280b860b560816071502150a3b89286b375b075a5b3807398639563b8538753865382536352605275325032b560)) = box30493_7_gram40_run0 := by decide +kernel

private def box30493_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram40_run0.bind (run row30493Orientation.signs 13 0x81baa185b175a194a5b38173a9829832b56071203120a3b89286))).map Grid.toRows)
private def box30493_7_gram40_run32 : Option (Grid 12) := box30493_7_gram40_run32Rows.map Grid.ofRows
private theorem box30493_7_gram40_run32_eq : (box30493_7_gram40_run0.bind (run row30493Orientation.signs 13 0x81baa185b175a194a5b38173a9829832b56071203120a3b89286)) = box30493_7_gram40_run32 := by decide +kernel

private theorem box30493_7_gram40_run : box30493_7_gram38_right.bind (run row30493Orientation.signs 45 0x81baa185b175a194a5b38173a9829832b56071203120a3b89286b3759175b075a2b39853b253a25398329732b280b860b560816071502150a3b89286b375b075a5b3807398639563b8538753865382536352605275325032b560) = box30493_7_gram40_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0x81baa185b175a194a5b38173a9829832b56071203120a3b89286b3759175b075a2b39853b253a25398329732b280b860b560816071502150a3b89286b375b075a5b3807398639563b8538753865382536352605275325032b560 box30493_7_gram40_run0_eq (box30493_7_gram40_run32_eq)

def box30493_7_gram40 : Tree 12 := .close 45 0x81baa185b175a194a5b38173a9829832b56071203120a3b89286b3759175b075a2b39853b253a25398329732b280b860b560816071502150a3b89286b375b075a5b3807398639563b8538753865382536352605275325032b560
private theorem box30493_7_gram40_checked : box30493_7_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram40_run (by decide +kernel)

def box30493_7_gram38 : Tree 12 := .split 16 0xa3b8b860b375b075b560b075b560b07580738753865363526052753270325032 3 5 (-108145086904591) box30493_7_gram39 box30493_7_gram40
private theorem box30493_7_gram38_checked : box30493_7_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram38_run box30493_7_gram38_left_eq box30493_7_gram38_right_eq box30493_7_gram39_checked box30493_7_gram40_checked

def box30493_7_gram34 : Tree 12 := .split 0 0x0 2 3 (73345692731866) box30493_7_gram35 box30493_7_gram38
private theorem box30493_7_gram34_checked : box30493_7_gram34.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram34_run box30493_7_gram34_left_eq box30493_7_gram34_right_eq box30493_7_gram35_checked box30493_7_gram38_checked

private theorem box30493_7_gram41_run : box30493_7_gram33_right.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram33_right :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram33_right

private def box30493_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram33_right 0 0 3 5 (-96545288847017) false).map Grid.toRows)
private def box30493_7_gram41_left : Option (Grid 12) := box30493_7_gram41_leftRows.map Grid.ofRows
private theorem box30493_7_gram41_left_eq : splitChild? row30493Orientation.signs box30493_7_gram33_right 0 0 3 5 (-96545288847017) false = box30493_7_gram41_left := by decide +kernel

private def box30493_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram33_right 0 0 3 5 (-96545288847017) true).map Grid.toRows)
private def box30493_7_gram41_right : Option (Grid 12) := box30493_7_gram41_rightRows.map Grid.ofRows
private theorem box30493_7_gram41_right_eq : splitChild? row30493Orientation.signs box30493_7_gram33_right 0 0 3 5 (-96545288847017) true = box30493_7_gram41_right := by decide +kernel

private def box30493_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram41_left.bind (run row30493Orientation.signs 16 0x7120a3b8b8539853b8602150b375b07580739563875386536352605275325032))).map Grid.toRows)
private def box30493_7_gram42_run0 : Option (Grid 12) := box30493_7_gram42_run0Rows.map Grid.ofRows
private theorem box30493_7_gram42_run0_eq : (box30493_7_gram41_left.bind (run row30493Orientation.signs 16 0x7120a3b8b8539853b8602150b375b07580739563875386536352605275325032)) = box30493_7_gram42_run0 := by decide +kernel

private theorem box30493_7_gram42_run : box30493_7_gram41_left.bind (run row30493Orientation.signs 16 0x7120a3b8b8539853b8602150b375b07580739563875386536352605275325032) = box30493_7_gram42_run0 :=
  box30493_7_gram42_run0_eq

private def box30493_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram42_run0 0 0 2 3 (73345692731866) false).map Grid.toRows)
private def box30493_7_gram42_left : Option (Grid 12) := box30493_7_gram42_leftRows.map Grid.ofRows
private theorem box30493_7_gram42_left_eq : splitChild? row30493Orientation.signs box30493_7_gram42_run0 0 0 2 3 (73345692731866) false = box30493_7_gram42_left := by decide +kernel

private def box30493_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram42_run0 0 0 2 3 (73345692731866) true).map Grid.toRows)
private def box30493_7_gram42_right : Option (Grid 12) := box30493_7_gram42_rightRows.map Grid.ofRows
private theorem box30493_7_gram42_right_eq : splitChild? row30493Orientation.signs box30493_7_gram42_run0 0 0 2 3 (73345692731866) true = box30493_7_gram42_right := by decide +kernel

private def box30493_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram42_left.bind (run row30493Orientation.signs 22 0x81bab1a8a185b175a194a5b3a982a3829832b86081609286b3759175a2b3a2839563b2638653825363527532))).map Grid.toRows)
private def box30493_7_gram43_run0 : Option (Grid 12) := box30493_7_gram43_run0Rows.map Grid.ofRows
private theorem box30493_7_gram43_run0_eq : (box30493_7_gram42_left.bind (run row30493Orientation.signs 22 0x81bab1a8a185b175a194a5b3a982a3829832b86081609286b3759175a2b3a2839563b2638653825363527532)) = box30493_7_gram43_run0 := by decide +kernel

private theorem box30493_7_gram43_run : box30493_7_gram42_left.bind (run row30493Orientation.signs 22 0x81bab1a8a185b175a194a5b3a982a3829832b86081609286b3759175a2b3a2839563b2638653825363527532) = box30493_7_gram43_run0 :=
  box30493_7_gram43_run0_eq

def box30493_7_gram43 : Tree 12 := .close 22 0x81bab1a8a185b175a194a5b3a982a3829832b86081609286b3759175a2b3a2839563b2638653825363527532
private theorem box30493_7_gram43_checked : box30493_7_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram43_run (by decide +kernel)

private def box30493_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram42_right.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a231b1603120a3b89286a1859175b075a194a5b3a2b39853a982a38298329732b860b5608160715021509286b3759175b075a2b39783a28380739563b263875386538253635260529832753270325032))).map Grid.toRows)
private def box30493_7_gram44_run0 : Option (Grid 12) := box30493_7_gram44_run0Rows.map Grid.ofRows
private theorem box30493_7_gram44_run0_eq : (box30493_7_gram42_right.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a231b1603120a3b89286a1859175b075a194a5b3a2b39853a982a38298329732b860b5608160715021509286b3759175b075a2b39783a28380739563b263875386538253635260529832753270325032)) = box30493_7_gram44_run0 := by decide +kernel

private def box30493_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram44_run0.bind (run row30493Orientation.signs 12 0xa194a1b3b1a3a982a231b1603120a3b89286a1859175b075))).map Grid.toRows)
private def box30493_7_gram44_run32 : Option (Grid 12) := box30493_7_gram44_run32Rows.map Grid.ofRows
private theorem box30493_7_gram44_run32_eq : (box30493_7_gram44_run0.bind (run row30493Orientation.signs 12 0xa194a1b3b1a3a982a231b1603120a3b89286a1859175b075)) = box30493_7_gram44_run32 := by decide +kernel

private theorem box30493_7_gram44_run : box30493_7_gram42_right.bind (run row30493Orientation.signs 44 0xa194a1b3b1a3a982a231b1603120a3b89286a1859175b075a194a5b3a2b39853a982a38298329732b860b5608160715021509286b3759175b075a2b39783a28380739563b263875386538253635260529832753270325032) = box30493_7_gram44_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0xa194a1b3b1a3a982a231b1603120a3b89286a1859175b075a194a5b3a2b39853a982a38298329732b860b5608160715021509286b3759175b075a2b39783a28380739563b263875386538253635260529832753270325032 box30493_7_gram44_run0_eq (box30493_7_gram44_run32_eq)

def box30493_7_gram44 : Tree 12 := .close 44 0xa194a1b3b1a3a982a231b1603120a3b89286a1859175b075a194a5b3a2b39853a982a38298329732b860b5608160715021509286b3759175b075a2b39783a28380739563b263875386538253635260529832753270325032
private theorem box30493_7_gram44_checked : box30493_7_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram44_run (by decide +kernel)

def box30493_7_gram42 : Tree 12 := .split 16 0x7120a3b8b8539853b8602150b375b07580739563875386536352605275325032 2 3 (73345692731866) box30493_7_gram43 box30493_7_gram44
private theorem box30493_7_gram42_checked : box30493_7_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram42_run box30493_7_gram42_left_eq box30493_7_gram42_right_eq box30493_7_gram43_checked box30493_7_gram44_checked

private def box30493_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram41_right.bind (run row30493Orientation.signs 32 0x821081baa194a1b3b1a3a982a382a185a194a5b3a2b3a982a382b194a2b3a3828160b17591756175a2b3a283817371203120a3b89286b953b85398539753b253b8602150b375b0757683807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_7_gram45_run0 : Option (Grid 12) := box30493_7_gram45_run0Rows.map Grid.ofRows
private theorem box30493_7_gram45_run0_eq : (box30493_7_gram41_right.bind (run row30493Orientation.signs 32 0x821081baa194a1b3b1a3a982a382a185a194a5b3a2b3a982a382b194a2b3a3828160b17591756175a2b3a283817371203120a3b89286b953b85398539753b253b8602150b375b0757683807395638753865382536352605275325032)) = box30493_7_gram45_run0 := by decide +kernel

private def box30493_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram45_run0.bind (run row30493Orientation.signs 14 0x821081baa194a1b3b1a3a982a382a185a194a5b3a2b3a982a382b194))).map Grid.toRows)
private def box30493_7_gram45_run32 : Option (Grid 12) := box30493_7_gram45_run32Rows.map Grid.ofRows
private theorem box30493_7_gram45_run32_eq : (box30493_7_gram45_run0.bind (run row30493Orientation.signs 14 0x821081baa194a1b3b1a3a982a382a185a194a5b3a2b3a982a382b194)) = box30493_7_gram45_run32 := by decide +kernel

private theorem box30493_7_gram45_run : box30493_7_gram41_right.bind (run row30493Orientation.signs 46 0x821081baa194a1b3b1a3a982a382a185a194a5b3a2b3a982a382b194a2b3a3828160b17591756175a2b3a283817371203120a3b89286b953b85398539753b253b8602150b375b0757683807395638753865382536352605275325032) = box30493_7_gram45_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x821081baa194a1b3b1a3a982a382a185a194a5b3a2b3a982a382b194a2b3a3828160b17591756175a2b3a283817371203120a3b89286b953b85398539753b253b8602150b375b0757683807395638753865382536352605275325032 box30493_7_gram45_run0_eq (box30493_7_gram45_run32_eq)

def box30493_7_gram45 : Tree 12 := .close 46 0x821081baa194a1b3b1a3a982a382a185a194a5b3a2b3a982a382b194a2b3a3828160b17591756175a2b3a283817371203120a3b89286b953b85398539753b253b8602150b375b0757683807395638753865382536352605275325032
private theorem box30493_7_gram45_checked : box30493_7_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram45_run (by decide +kernel)

def box30493_7_gram41 : Tree 12 := .split 0 0x0 3 5 (-96545288847017) box30493_7_gram42 box30493_7_gram45
private theorem box30493_7_gram41_checked : box30493_7_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram41_run box30493_7_gram41_left_eq box30493_7_gram41_right_eq box30493_7_gram42_checked box30493_7_gram45_checked

def box30493_7_gram33 : Tree 12 := .split 3 0x879298327032 3 5 (-102345187875804) box30493_7_gram34 box30493_7_gram41
private theorem box30493_7_gram33_checked : box30493_7_gram33.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram33_run box30493_7_gram33_left_eq box30493_7_gram33_right_eq box30493_7_gram34_checked box30493_7_gram41_checked

private def box30493_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram32_right.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
private def box30493_7_gram46_run0 : Option (Grid 12) := box30493_7_gram46_run0Rows.map Grid.ofRows
private theorem box30493_7_gram46_run0_eq : (box30493_7_gram32_right.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_7_gram46_run0 := by decide +kernel

private theorem box30493_7_gram46_run : box30493_7_gram32_right.bind (run row30493Orientation.signs 2 0x87207032) = box30493_7_gram46_run0 :=
  box30493_7_gram46_run0_eq

private def box30493_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram46_run0 0 0 3 5 (-102345187875804) false).map Grid.toRows)
private def box30493_7_gram46_left : Option (Grid 12) := box30493_7_gram46_leftRows.map Grid.ofRows
private theorem box30493_7_gram46_left_eq : splitChild? row30493Orientation.signs box30493_7_gram46_run0 0 0 3 5 (-102345187875804) false = box30493_7_gram46_left := by decide +kernel

private def box30493_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram46_run0 0 0 3 5 (-102345187875804) true).map Grid.toRows)
private def box30493_7_gram46_right : Option (Grid 12) := box30493_7_gram46_rightRows.map Grid.ofRows
private theorem box30493_7_gram46_right_eq : splitChild? row30493Orientation.signs box30493_7_gram46_run0 0 0 3 5 (-102345187875804) true = box30493_7_gram46_right := by decide +kernel

private def box30493_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram46_left.bind (run row30493Orientation.signs 4 0x7650715321535032))).map Grid.toRows)
private def box30493_7_gram47_run0 : Option (Grid 12) := box30493_7_gram47_run0Rows.map Grid.ofRows
private theorem box30493_7_gram47_run0_eq : (box30493_7_gram46_left.bind (run row30493Orientation.signs 4 0x7650715321535032)) = box30493_7_gram47_run0 := by decide +kernel

private theorem box30493_7_gram47_run : box30493_7_gram46_left.bind (run row30493Orientation.signs 4 0x7650715321535032) = box30493_7_gram47_run0 :=
  box30493_7_gram47_run0_eq

private def box30493_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram47_run0 0 0 2 3 (84945490789440) false).map Grid.toRows)
private def box30493_7_gram47_left : Option (Grid 12) := box30493_7_gram47_leftRows.map Grid.ofRows
private theorem box30493_7_gram47_left_eq : splitChild? row30493Orientation.signs box30493_7_gram47_run0 0 0 2 3 (84945490789440) false = box30493_7_gram47_left := by decide +kernel

private def box30493_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram47_run0 0 0 2 3 (84945490789440) true).map Grid.toRows)
private def box30493_7_gram47_right : Option (Grid 12) := box30493_7_gram47_rightRows.map Grid.ofRows
private theorem box30493_7_gram47_right_eq : splitChild? row30493Orientation.signs box30493_7_gram47_run0 0 0 2 3 (84945490789440) true = box30493_7_gram47_right := by decide +kernel

private def box30493_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram47_left.bind (run row30493Orientation.signs 32 0xb8a0b860865080bab0a8a061a6b0a0b8b0a8a063a061a6b0a3b8a061a6b0b8a0a061a6b0a061a041a6b0a680a1b3a083a041b160a3b8b375b075a1b3b860b560b160a3b8b375b075b860b560b075b5608650b175b075807387537532b5607120b07575626352605276327032503240313120))).map Grid.toRows)
private def box30493_7_gram48_run0 : Option (Grid 12) := box30493_7_gram48_run0Rows.map Grid.ofRows
private theorem box30493_7_gram48_run0_eq : (box30493_7_gram47_left.bind (run row30493Orientation.signs 32 0xb8a0b860865080bab0a8a061a6b0a0b8b0a8a063a061a6b0a3b8a061a6b0b8a0a061a6b0a061a041a6b0a680a1b3a083a041b160a3b8b375b075a1b3b860b560b160a3b8b375b075b860b560b075b5608650b175b075807387537532b5607120b07575626352605276327032503240313120)) = box30493_7_gram48_run0 := by decide +kernel

private def box30493_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram48_run0.bind (run row30493Orientation.signs 25 0xb8a0b860865080bab0a8a061a6b0a0b8b0a8a063a061a6b0a3b8a061a6b0b8a0a061a6b0a061a041a6b0a680a1b3a083a041))).map Grid.toRows)
private def box30493_7_gram48_run32 : Option (Grid 12) := box30493_7_gram48_run32Rows.map Grid.ofRows
private theorem box30493_7_gram48_run32_eq : (box30493_7_gram48_run0.bind (run row30493Orientation.signs 25 0xb8a0b860865080bab0a8a061a6b0a0b8b0a8a063a061a6b0a3b8a061a6b0b8a0a061a6b0a061a041a6b0a680a1b3a083a041)) = box30493_7_gram48_run32 := by decide +kernel

private theorem box30493_7_gram48_run : box30493_7_gram47_left.bind (run row30493Orientation.signs 57 0xb8a0b860865080bab0a8a061a6b0a0b8b0a8a063a061a6b0a3b8a061a6b0b8a0a061a6b0a061a041a6b0a680a1b3a083a041b160a3b8b375b075a1b3b860b560b160a3b8b375b075b860b560b075b5608650b175b075807387537532b5607120b07575626352605276327032503240313120) = box30493_7_gram48_run32 :=
  run_from_eq row30493Orientation.signs 32 25 0xb8a0b860865080bab0a8a061a6b0a0b8b0a8a063a061a6b0a3b8a061a6b0b8a0a061a6b0a061a041a6b0a680a1b3a083a041b160a3b8b375b075a1b3b860b560b160a3b8b375b075b860b560b075b5608650b175b075807387537532b5607120b07575626352605276327032503240313120 box30493_7_gram48_run0_eq (box30493_7_gram48_run32_eq)

def box30493_7_gram48 : Tree 12 := .close 57 0xb8a0b860865080bab0a8a061a6b0a0b8b0a8a063a061a6b0a3b8a061a6b0b8a0a061a6b0a061a041a6b0a680a1b3a083a041b160a3b8b375b075a1b3b860b560b160a3b8b375b075b860b560b075b5608650b175b075807387537532b5607120b07575626352605276327032503240313120
private theorem box30493_7_gram48_checked : box30493_7_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram48_run (by decide +kernel)

private def box30493_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram47_right.bind (run row30493Orientation.signs 32 0xa3b8b0a8a086b375b0758265a061a6b086b0b8a0b860b560b061a0414085b1a4a1845480b41084ba4085b075b1a4a1845481b560b41084ba4085b1a4a1845481b48084bab480b86084bab160b450b07554814031b860b56084bab075b860b56081608650b450b075439254715061743142314031b56074304310b075549381738073875343926072756261527632423140317120312021534392635295327032503242313120))).map Grid.toRows)
private def box30493_7_gram49_run0 : Option (Grid 12) := box30493_7_gram49_run0Rows.map Grid.ofRows
private theorem box30493_7_gram49_run0_eq : (box30493_7_gram47_right.bind (run row30493Orientation.signs 32 0xa3b8b0a8a086b375b0758265a061a6b086b0b8a0b860b560b061a0414085b1a4a1845480b41084ba4085b075b1a4a1845481b560b41084ba4085b1a4a1845481b48084bab480b86084bab160b450b07554814031b860b56084bab075b860b56081608650b450b075439254715061743142314031b56074304310b075549381738073875343926072756261527632423140317120312021534392635295327032503242313120)) = box30493_7_gram49_run0 := by decide +kernel

private def box30493_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram49_run0.bind (run row30493Orientation.signs 32 0xa3b8b0a8a086b375b0758265a061a6b086b0b8a0b860b560b061a0414085b1a4a1845480b41084ba4085b075b1a4a1845481b560b41084ba4085b1a4a1845481b48084bab480b86084bab160b450b07554814031b860b56084bab075b860b56081608650b450))).map Grid.toRows)
private def box30493_7_gram49_run32 : Option (Grid 12) := box30493_7_gram49_run32Rows.map Grid.ofRows
private theorem box30493_7_gram49_run32_eq : (box30493_7_gram49_run0.bind (run row30493Orientation.signs 32 0xa3b8b0a8a086b375b0758265a061a6b086b0b8a0b860b560b061a0414085b1a4a1845480b41084ba4085b075b1a4a1845481b560b41084ba4085b1a4a1845481b48084bab480b86084bab160b450b07554814031b860b56084bab075b860b56081608650b450)) = box30493_7_gram49_run32 := by decide +kernel

private def box30493_7_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram49_run32.bind (run row30493Orientation.signs 19 0xa3b8b0a8a086b375b0758265a061a6b086b0b8a0b860b560b061a0414085b1a4a1845480b410))).map Grid.toRows)
private def box30493_7_gram49_run64 : Option (Grid 12) := box30493_7_gram49_run64Rows.map Grid.ofRows
private theorem box30493_7_gram49_run64_eq : (box30493_7_gram49_run32.bind (run row30493Orientation.signs 19 0xa3b8b0a8a086b375b0758265a061a6b086b0b8a0b860b560b061a0414085b1a4a1845480b410)) = box30493_7_gram49_run64 := by decide +kernel

private theorem box30493_7_gram49_run : box30493_7_gram47_right.bind (run row30493Orientation.signs 83 0xa3b8b0a8a086b375b0758265a061a6b086b0b8a0b860b560b061a0414085b1a4a1845480b41084ba4085b075b1a4a1845481b560b41084ba4085b1a4a1845481b48084bab480b86084bab160b450b07554814031b860b56084bab075b860b56081608650b450b075439254715061743142314031b56074304310b075549381738073875343926072756261527632423140317120312021534392635295327032503242313120) = box30493_7_gram49_run64 :=
  run_from_eq row30493Orientation.signs 32 51 0xa3b8b0a8a086b375b0758265a061a6b086b0b8a0b860b560b061a0414085b1a4a1845480b41084ba4085b075b1a4a1845481b560b41084ba4085b1a4a1845481b48084bab480b86084bab160b450b07554814031b860b56084bab075b860b56081608650b450b075439254715061743142314031b56074304310b075549381738073875343926072756261527632423140317120312021534392635295327032503242313120 box30493_7_gram49_run0_eq (run_from_eq row30493Orientation.signs 32 19 0xa3b8b0a8a086b375b0758265a061a6b086b0b8a0b860b560b061a0414085b1a4a1845480b41084ba4085b075b1a4a1845481b560b41084ba4085b1a4a1845481b48084bab480b86084bab160b450b07554814031b860b56084bab075b860b56081608650b450 box30493_7_gram49_run32_eq (box30493_7_gram49_run64_eq))

private def box30493_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram49_run64 0 0 3 5 (-108145086904591) false).map Grid.toRows)
private def box30493_7_gram49_left : Option (Grid 12) := box30493_7_gram49_leftRows.map Grid.ofRows
private theorem box30493_7_gram49_left_eq : splitChild? row30493Orientation.signs box30493_7_gram49_run64 0 0 3 5 (-108145086904591) false = box30493_7_gram49_left := by decide +kernel

private def box30493_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram49_run64 0 0 3 5 (-108145086904591) true).map Grid.toRows)
private def box30493_7_gram49_right : Option (Grid 12) := box30493_7_gram49_rightRows.map Grid.ofRows
private theorem box30493_7_gram49_right_eq : splitChild? row30493Orientation.signs box30493_7_gram49_run64 0 0 3 5 (-108145086904591) true = box30493_7_gram49_right := by decide +kernel

private def box30493_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram49_left.bind (run row30493Orientation.signs 5 0x86536382635286b0b8a0))).map Grid.toRows)
private def box30493_7_gram50_run0 : Option (Grid 12) := box30493_7_gram50_run0Rows.map Grid.ofRows
private theorem box30493_7_gram50_run0_eq : (box30493_7_gram49_left.bind (run row30493Orientation.signs 5 0x86536382635286b0b8a0)) = box30493_7_gram50_run0 := by decide +kernel

private theorem box30493_7_gram50_run : box30493_7_gram49_left.bind (run row30493Orientation.signs 5 0x86536382635286b0b8a0) = box30493_7_gram50_run0 :=
  box30493_7_gram50_run0_eq

def box30493_7_gram50 : Tree 12 := .close 5 0x86536382635286b0b8a0
private theorem box30493_7_gram50_checked : box30493_7_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram50_run (by decide +kernel)

private def box30493_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram49_right.bind (run row30493Orientation.signs 5 0xa065a5835032a361a6b0))).map Grid.toRows)
private def box30493_7_gram51_run0 : Option (Grid 12) := box30493_7_gram51_run0Rows.map Grid.ofRows
private theorem box30493_7_gram51_run0_eq : (box30493_7_gram49_right.bind (run row30493Orientation.signs 5 0xa065a5835032a361a6b0)) = box30493_7_gram51_run0 := by decide +kernel

private theorem box30493_7_gram51_run : box30493_7_gram49_right.bind (run row30493Orientation.signs 5 0xa065a5835032a361a6b0) = box30493_7_gram51_run0 :=
  box30493_7_gram51_run0_eq

def box30493_7_gram51 : Tree 12 := .close 5 0xa065a5835032a361a6b0
private theorem box30493_7_gram51_checked : box30493_7_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram51_run (by decide +kernel)

def box30493_7_gram49 : Tree 12 := .split 83 0xa3b8b0a8a086b375b0758265a061a6b086b0b8a0b860b560b061a0414085b1a4a1845480b41084ba4085b075b1a4a1845481b560b41084ba4085b1a4a1845481b48084bab480b86084bab160b450b07554814031b860b56084bab075b860b56081608650b450b075439254715061743142314031b56074304310b075549381738073875343926072756261527632423140317120312021534392635295327032503242313120 3 5 (-108145086904591) box30493_7_gram50 box30493_7_gram51
private theorem box30493_7_gram49_checked : box30493_7_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram49_run box30493_7_gram49_left_eq box30493_7_gram49_right_eq box30493_7_gram50_checked box30493_7_gram51_checked

def box30493_7_gram47 : Tree 12 := .split 4 0x7650715321535032 2 3 (84945490789440) box30493_7_gram48 box30493_7_gram49
private theorem box30493_7_gram47_checked : box30493_7_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram47_run box30493_7_gram47_left_eq box30493_7_gram47_right_eq box30493_7_gram48_checked box30493_7_gram49_checked

private theorem box30493_7_gram52_run : box30493_7_gram46_right.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram46_right :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram46_right

private def box30493_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram46_right 0 0 2 3 (84945490789440) false).map Grid.toRows)
private def box30493_7_gram52_left : Option (Grid 12) := box30493_7_gram52_leftRows.map Grid.ofRows
private theorem box30493_7_gram52_left_eq : splitChild? row30493Orientation.signs box30493_7_gram46_right 0 0 2 3 (84945490789440) false = box30493_7_gram52_left := by decide +kernel

private def box30493_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram46_right 0 0 2 3 (84945490789440) true).map Grid.toRows)
private def box30493_7_gram52_right : Option (Grid 12) := box30493_7_gram52_rightRows.map Grid.ofRows
private theorem box30493_7_gram52_right_eq : splitChild? row30493Orientation.signs box30493_7_gram46_right 0 0 2 3 (84945490789440) true = box30493_7_gram52_right := by decide +kernel

private def box30493_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram52_left.bind (run row30493Orientation.signs 16 0xa283a3b8b860b560b375b0758073875386536352605298329532753270325032))).map Grid.toRows)
private def box30493_7_gram53_run0 : Option (Grid 12) := box30493_7_gram53_run0Rows.map Grid.ofRows
private theorem box30493_7_gram53_run0_eq : (box30493_7_gram52_left.bind (run row30493Orientation.signs 16 0xa283a3b8b860b560b375b0758073875386536352605298329532753270325032)) = box30493_7_gram53_run0 := by decide +kernel

private theorem box30493_7_gram53_run : box30493_7_gram52_left.bind (run row30493Orientation.signs 16 0xa283a3b8b860b560b375b0758073875386536352605298329532753270325032) = box30493_7_gram53_run0 :=
  box30493_7_gram53_run0_eq

private def box30493_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram53_run0 0 0 3 5 (-96545288847017) false).map Grid.toRows)
private def box30493_7_gram53_left : Option (Grid 12) := box30493_7_gram53_leftRows.map Grid.ofRows
private theorem box30493_7_gram53_left_eq : splitChild? row30493Orientation.signs box30493_7_gram53_run0 0 0 3 5 (-96545288847017) false = box30493_7_gram53_left := by decide +kernel

private def box30493_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram53_run0 0 0 3 5 (-96545288847017) true).map Grid.toRows)
private def box30493_7_gram53_right : Option (Grid 12) := box30493_7_gram53_rightRows.map Grid.ofRows
private theorem box30493_7_gram53_right_eq : splitChild? row30493Orientation.signs box30493_7_gram53_run0 0 0 3 5 (-96545288847017) true = box30493_7_gram53_right := by decide +kernel

private def box30493_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram53_left.bind (run row30493Orientation.signs 24 0x81bab1a8a185b175a5b38173b860b56071203120a3b8b375b075b860b560816021508073875386536352605275325032))).map Grid.toRows)
private def box30493_7_gram54_run0 : Option (Grid 12) := box30493_7_gram54_run0Rows.map Grid.ofRows
private theorem box30493_7_gram54_run0_eq : (box30493_7_gram53_left.bind (run row30493Orientation.signs 24 0x81bab1a8a185b175a5b38173b860b56071203120a3b8b375b075b860b560816021508073875386536352605275325032)) = box30493_7_gram54_run0 := by decide +kernel

private theorem box30493_7_gram54_run : box30493_7_gram53_left.bind (run row30493Orientation.signs 24 0x81bab1a8a185b175a5b38173b860b56071203120a3b8b375b075b860b560816021508073875386536352605275325032) = box30493_7_gram54_run0 :=
  box30493_7_gram54_run0_eq

def box30493_7_gram54 : Tree 12 := .close 24 0x81bab1a8a185b175a5b38173b860b56071203120a3b8b375b075b860b560816021508073875386536352605275325032
private theorem box30493_7_gram54_checked : box30493_7_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram54_run (by decide +kernel)

private def box30493_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram53_right.bind (run row30493Orientation.signs 32 0x31baa3b8b375b175a194a1b3a982b860b5607120312092869175b075a2b39853b253b560b16021507120a3b8b896b975b375b075978380739863956387538653825321536352605275325032))).map Grid.toRows)
private def box30493_7_gram55_run0 : Option (Grid 12) := box30493_7_gram55_run0Rows.map Grid.ofRows
private theorem box30493_7_gram55_run0_eq : (box30493_7_gram53_right.bind (run row30493Orientation.signs 32 0x31baa3b8b375b175a194a1b3a982b860b5607120312092869175b075a2b39853b253b560b16021507120a3b8b896b975b375b075978380739863956387538653825321536352605275325032)) = box30493_7_gram55_run0 := by decide +kernel

private def box30493_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram55_run0.bind (run row30493Orientation.signs 6 0x31baa3b8b375b175a194a1b3))).map Grid.toRows)
private def box30493_7_gram55_run32 : Option (Grid 12) := box30493_7_gram55_run32Rows.map Grid.ofRows
private theorem box30493_7_gram55_run32_eq : (box30493_7_gram55_run0.bind (run row30493Orientation.signs 6 0x31baa3b8b375b175a194a1b3)) = box30493_7_gram55_run32 := by decide +kernel

private theorem box30493_7_gram55_run : box30493_7_gram53_right.bind (run row30493Orientation.signs 38 0x31baa3b8b375b175a194a1b3a982b860b5607120312092869175b075a2b39853b253b560b16021507120a3b8b896b975b375b075978380739863956387538653825321536352605275325032) = box30493_7_gram55_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x31baa3b8b375b175a194a1b3a982b860b5607120312092869175b075a2b39853b253b560b16021507120a3b8b896b975b375b075978380739863956387538653825321536352605275325032 box30493_7_gram55_run0_eq (box30493_7_gram55_run32_eq)

def box30493_7_gram55 : Tree 12 := .close 38 0x31baa3b8b375b175a194a1b3a982b860b5607120312092869175b075a2b39853b253b560b16021507120a3b8b896b975b375b075978380739863956387538653825321536352605275325032
private theorem box30493_7_gram55_checked : box30493_7_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram55_run (by decide +kernel)

def box30493_7_gram53 : Tree 12 := .split 16 0xa283a3b8b860b560b375b0758073875386536352605298329532753270325032 3 5 (-96545288847017) box30493_7_gram54 box30493_7_gram55
private theorem box30493_7_gram53_checked : box30493_7_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram53_run box30493_7_gram53_left_eq box30493_7_gram53_right_eq box30493_7_gram54_checked box30493_7_gram55_checked

private def box30493_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram52_right.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560a0b8b0a8a086a061a6b086b0b8a0a680a063a061a6b0a3b8a063a061a6b0b8a0a680a083a041a3b8b075a1b34031b860b560b1603120a3b8b375b175b075b860b56021507120b075807387538653215363526052753270325032))).map Grid.toRows)
private def box30493_7_gram56_run0 : Option (Grid 12) := box30493_7_gram56_run0Rows.map Grid.ofRows
private theorem box30493_7_gram56_run0_eq : (box30493_7_gram52_right.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560a0b8b0a8a086a061a6b086b0b8a0a680a063a061a6b0a3b8a063a061a6b0b8a0a680a083a041a3b8b075a1b34031b860b560b1603120a3b8b375b175b075b860b56021507120b075807387538653215363526052753270325032)) = box30493_7_gram56_run0 := by decide +kernel

private def box30493_7_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram56_run0.bind (run row30493Orientation.signs 19 0x80bab075a061a6b0b860b560a0b8b0a8a086a061a6b086b0b8a0a680a063a061a6b0a3b8a063))).map Grid.toRows)
private def box30493_7_gram56_run32 : Option (Grid 12) := box30493_7_gram56_run32Rows.map Grid.ofRows
private theorem box30493_7_gram56_run32_eq : (box30493_7_gram56_run0.bind (run row30493Orientation.signs 19 0x80bab075a061a6b0b860b560a0b8b0a8a086a061a6b086b0b8a0a680a063a061a6b0a3b8a063)) = box30493_7_gram56_run32 := by decide +kernel

private theorem box30493_7_gram56_run : box30493_7_gram52_right.bind (run row30493Orientation.signs 51 0x80bab075a061a6b0b860b560a0b8b0a8a086a061a6b086b0b8a0a680a063a061a6b0a3b8a063a061a6b0b8a0a680a083a041a3b8b075a1b34031b860b560b1603120a3b8b375b175b075b860b56021507120b075807387538653215363526052753270325032) = box30493_7_gram56_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0x80bab075a061a6b0b860b560a0b8b0a8a086a061a6b086b0b8a0a680a063a061a6b0a3b8a063a061a6b0b8a0a680a083a041a3b8b075a1b34031b860b560b1603120a3b8b375b175b075b860b56021507120b075807387538653215363526052753270325032 box30493_7_gram56_run0_eq (box30493_7_gram56_run32_eq)

def box30493_7_gram56 : Tree 12 := .close 51 0x80bab075a061a6b0b860b560a0b8b0a8a086a061a6b086b0b8a0a680a063a061a6b0a3b8a063a061a6b0b8a0a680a083a041a3b8b075a1b34031b860b560b1603120a3b8b375b175b075b860b56021507120b075807387538653215363526052753270325032
private theorem box30493_7_gram56_checked : box30493_7_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram56_run (by decide +kernel)

def box30493_7_gram52 : Tree 12 := .split 0 0x0 2 3 (84945490789440) box30493_7_gram53 box30493_7_gram56
private theorem box30493_7_gram52_checked : box30493_7_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram52_run box30493_7_gram52_left_eq box30493_7_gram52_right_eq box30493_7_gram53_checked box30493_7_gram56_checked

def box30493_7_gram46 : Tree 12 := .split 2 0x87207032 3 5 (-102345187875804) box30493_7_gram47 box30493_7_gram52
private theorem box30493_7_gram46_checked : box30493_7_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram46_run box30493_7_gram46_left_eq box30493_7_gram46_right_eq box30493_7_gram47_checked box30493_7_gram52_checked

def box30493_7_gram32 : Tree 12 := .split 1 0x9532 2 3 (79145591760653) box30493_7_gram33 box30493_7_gram46
theorem box30493_7_gram32_checked : box30493_7_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram32_run box30493_7_gram32_left_eq box30493_7_gram32_right_eq box30493_7_gram33_checked box30493_7_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
