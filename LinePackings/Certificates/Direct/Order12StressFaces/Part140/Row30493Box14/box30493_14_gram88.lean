module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.Bounds

/-! # Gram checks for row 30493 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram84_right.bind (run row30493Orientation.signs 1 0x9532))).map Grid.toRows)
private def box30493_14_gram88_run0 : Option (Grid 12) := box30493_14_gram88_run0Rows.map Grid.ofRows
private theorem box30493_14_gram88_run0_eq : (box30493_14_gram84_right.bind (run row30493Orientation.signs 1 0x9532)) = box30493_14_gram88_run0 := by decide +kernel

private theorem box30493_14_gram88_run : box30493_14_gram84_right.bind (run row30493Orientation.signs 1 0x9532) = box30493_14_gram88_run0 :=
  box30493_14_gram88_run0_eq

private def box30493_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram88_run0 0 0 3 5 (-90842788956266) false).map Grid.toRows)
private def box30493_14_gram88_left : Option (Grid 12) := box30493_14_gram88_leftRows.map Grid.ofRows
private theorem box30493_14_gram88_left_eq : splitChild? row30493Orientation.signs box30493_14_gram88_run0 0 0 3 5 (-90842788956266) false = box30493_14_gram88_left := by decide +kernel

private def box30493_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram88_run0 0 0 3 5 (-90842788956266) true).map Grid.toRows)
private def box30493_14_gram88_right : Option (Grid 12) := box30493_14_gram88_rightRows.map Grid.ofRows
private theorem box30493_14_gram88_right_eq : splitChild? row30493Orientation.signs box30493_14_gram88_run0 0 0 3 5 (-90842788956266) true = box30493_14_gram88_right := by decide +kernel

private theorem box30493_14_gram89_run : box30493_14_gram88_left.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram88_left :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram88_left

private def box30493_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram88_left 0 0 2 3 (79119122786178) false).map Grid.toRows)
private def box30493_14_gram89_left : Option (Grid 12) := box30493_14_gram89_leftRows.map Grid.ofRows
private theorem box30493_14_gram89_left_eq : splitChild? row30493Orientation.signs box30493_14_gram88_left 0 0 2 3 (79119122786178) false = box30493_14_gram89_left := by decide +kernel

private def box30493_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram88_left 0 0 2 3 (79119122786178) true).map Grid.toRows)
private def box30493_14_gram89_right : Option (Grid 12) := box30493_14_gram89_rightRows.map Grid.ofRows
private theorem box30493_14_gram89_right_eq : splitChild? row30493Orientation.signs box30493_14_gram88_left 0 0 2 3 (79119122786178) true = box30493_14_gram89_right := by decide +kernel

private def box30493_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram89_left.bind (run row30493Orientation.signs 32 0x84bab1a4a1b34392b4314231439242314392423143924231439242314392423143924231439242314391b175917571203120a3b89286985398324251b8602150b375b07597838073986395639853875386538253635260529532753270325032))).map Grid.toRows)
private def box30493_14_gram90_run0 : Option (Grid 12) := box30493_14_gram90_run0Rows.map Grid.ofRows
private theorem box30493_14_gram90_run0_eq : (box30493_14_gram89_left.bind (run row30493Orientation.signs 32 0x84bab1a4a1b34392b4314231439242314392423143924231439242314392423143924231439242314391b175917571203120a3b89286985398324251b8602150b375b07597838073986395639853875386538253635260529532753270325032)) = box30493_14_gram90_run0 := by decide +kernel

private def box30493_14_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram90_run0.bind (run row30493Orientation.signs 16 0x84bab1a4a1b34392b43142314392423143924231439242314392423143924231))).map Grid.toRows)
private def box30493_14_gram90_run32 : Option (Grid 12) := box30493_14_gram90_run32Rows.map Grid.ofRows
private theorem box30493_14_gram90_run32_eq : (box30493_14_gram90_run0.bind (run row30493Orientation.signs 16 0x84bab1a4a1b34392b43142314392423143924231439242314392423143924231)) = box30493_14_gram90_run32 := by decide +kernel

private theorem box30493_14_gram90_run : box30493_14_gram89_left.bind (run row30493Orientation.signs 48 0x84bab1a4a1b34392b4314231439242314392423143924231439242314392423143924231439242314391b175917571203120a3b89286985398324251b8602150b375b07597838073986395639853875386538253635260529532753270325032) = box30493_14_gram90_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0x84bab1a4a1b34392b4314231439242314392423143924231439242314392423143924231439242314391b175917571203120a3b89286985398324251b8602150b375b07597838073986395639853875386538253635260529532753270325032 box30493_14_gram90_run0_eq (box30493_14_gram90_run32_eq)

private def box30493_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram90_run32 0 0 3 5 (-93663899260700) false).map Grid.toRows)
private def box30493_14_gram90_left : Option (Grid 12) := box30493_14_gram90_leftRows.map Grid.ofRows
private theorem box30493_14_gram90_left_eq : splitChild? row30493Orientation.signs box30493_14_gram90_run32 0 0 3 5 (-93663899260700) false = box30493_14_gram90_left := by decide +kernel

private def box30493_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram90_run32 0 0 3 5 (-93663899260700) true).map Grid.toRows)
private def box30493_14_gram90_right : Option (Grid 12) := box30493_14_gram90_rightRows.map Grid.ofRows
private theorem box30493_14_gram90_right_eq : splitChild? row30493Orientation.signs box30493_14_gram90_run32 0 0 3 5 (-93663899260700) true = box30493_14_gram90_right := by decide +kernel

private def box30493_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram90_left.bind (run row30493Orientation.signs 32 0x918491749783849298427431423181607120312084ba43ba74b8a3b8b4a89286917561758173985397537453849243924231b860215084ba928680739563985387538653765382536352605275325032b431))).map Grid.toRows)
private def box30493_14_gram91_run0 : Option (Grid 12) := box30493_14_gram91_run0Rows.map Grid.ofRows
private theorem box30493_14_gram91_run0_eq : (box30493_14_gram90_left.bind (run row30493Orientation.signs 32 0x918491749783849298427431423181607120312084ba43ba74b8a3b8b4a89286917561758173985397537453849243924231b860215084ba928680739563985387538653765382536352605275325032b431)) = box30493_14_gram91_run0 := by decide +kernel

private def box30493_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram91_run0.bind (run row30493Orientation.signs 9 0x918491749783849298427431423181607120))).map Grid.toRows)
private def box30493_14_gram91_run32 : Option (Grid 12) := box30493_14_gram91_run32Rows.map Grid.ofRows
private theorem box30493_14_gram91_run32_eq : (box30493_14_gram91_run0.bind (run row30493Orientation.signs 9 0x918491749783849298427431423181607120)) = box30493_14_gram91_run32 := by decide +kernel

private theorem box30493_14_gram91_run : box30493_14_gram90_left.bind (run row30493Orientation.signs 41 0x918491749783849298427431423181607120312084ba43ba74b8a3b8b4a89286917561758173985397537453849243924231b860215084ba928680739563985387538653765382536352605275325032b431) = box30493_14_gram91_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x918491749783849298427431423181607120312084ba43ba74b8a3b8b4a89286917561758173985397537453849243924231b860215084ba928680739563985387538653765382536352605275325032b431 box30493_14_gram91_run0_eq (box30493_14_gram91_run32_eq)

def box30493_14_gram91 : Tree 12 := .close 41 0x918491749783849298427431423181607120312084ba43ba74b8a3b8b4a89286917561758173985397537453849243924231b860215084ba928680739563985387538653765382536352605275325032b431
private theorem box30493_14_gram91_checked : box30493_14_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram91_run (by decide +kernel)

private def box30493_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram90_right.bind (run row30493Orientation.signs 32 0x91849174978374838173849243929842423171203120421084ba74b840b8b4a874a89286b0759853849243929832b4314231b860b560b1603160215084ba9286b37591756175b075b1a476838073956398538753865376538253439243826352605275325032b4314231))).map Grid.toRows)
private def box30493_14_gram92_run0 : Option (Grid 12) := box30493_14_gram92_run0Rows.map Grid.ofRows
private theorem box30493_14_gram92_run0_eq : (box30493_14_gram90_right.bind (run row30493Orientation.signs 32 0x91849174978374838173849243929842423171203120421084ba74b840b8b4a874a89286b0759853849243929832b4314231b860b560b1603160215084ba9286b37591756175b075b1a476838073956398538753865376538253439243826352605275325032b4314231)) = box30493_14_gram92_run0 := by decide +kernel

private def box30493_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram92_run0.bind (run row30493Orientation.signs 21 0x91849174978374838173849243929842423171203120421084ba74b840b8b4a874a89286b07598538492))).map Grid.toRows)
private def box30493_14_gram92_run32 : Option (Grid 12) := box30493_14_gram92_run32Rows.map Grid.ofRows
private theorem box30493_14_gram92_run32_eq : (box30493_14_gram92_run0.bind (run row30493Orientation.signs 21 0x91849174978374838173849243929842423171203120421084ba74b840b8b4a874a89286b07598538492)) = box30493_14_gram92_run32 := by decide +kernel

private theorem box30493_14_gram92_run : box30493_14_gram90_right.bind (run row30493Orientation.signs 53 0x91849174978374838173849243929842423171203120421084ba74b840b8b4a874a89286b0759853849243929832b4314231b860b560b1603160215084ba9286b37591756175b075b1a476838073956398538753865376538253439243826352605275325032b4314231) = box30493_14_gram92_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0x91849174978374838173849243929842423171203120421084ba74b840b8b4a874a89286b0759853849243929832b4314231b860b560b1603160215084ba9286b37591756175b075b1a476838073956398538753865376538253439243826352605275325032b4314231 box30493_14_gram92_run0_eq (box30493_14_gram92_run32_eq)

def box30493_14_gram92 : Tree 12 := .close 53 0x91849174978374838173849243929842423171203120421084ba74b840b8b4a874a89286b0759853849243929832b4314231b860b560b1603160215084ba9286b37591756175b075b1a476838073956398538753865376538253439243826352605275325032b4314231
private theorem box30493_14_gram92_checked : box30493_14_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram92_run (by decide +kernel)

def box30493_14_gram90 : Tree 12 := .split 48 0x84bab1a4a1b34392b4314231439242314392423143924231439242314392423143924231439242314391b175917571203120a3b89286985398324251b8602150b375b07597838073986395639853875386538253635260529532753270325032 3 5 (-93663899260700) box30493_14_gram91 box30493_14_gram92
private theorem box30493_14_gram90_checked : box30493_14_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram90_run box30493_14_gram90_left_eq box30493_14_gram90_right_eq box30493_14_gram91_checked box30493_14_gram92_checked

private def box30493_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram89_right.bind (run row30493Orientation.signs 16 0xa0837120a3b8b375b8602150b075807387538653635260529832753270325032))).map Grid.toRows)
private def box30493_14_gram93_run0 : Option (Grid 12) := box30493_14_gram93_run0Rows.map Grid.ofRows
private theorem box30493_14_gram93_run0_eq : (box30493_14_gram89_right.bind (run row30493Orientation.signs 16 0xa0837120a3b8b375b8602150b075807387538653635260529832753270325032)) = box30493_14_gram93_run0 := by decide +kernel

private theorem box30493_14_gram93_run : box30493_14_gram89_right.bind (run row30493Orientation.signs 16 0xa0837120a3b8b375b8602150b075807387538653635260529832753270325032) = box30493_14_gram93_run0 :=
  box30493_14_gram93_run0_eq

private def box30493_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram93_run0 0 0 3 5 (-93663899260700) false).map Grid.toRows)
private def box30493_14_gram93_left : Option (Grid 12) := box30493_14_gram93_leftRows.map Grid.ofRows
private theorem box30493_14_gram93_left_eq : splitChild? row30493Orientation.signs box30493_14_gram93_run0 0 0 3 5 (-93663899260700) false = box30493_14_gram93_left := by decide +kernel

private def box30493_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram93_run0 0 0 3 5 (-93663899260700) true).map Grid.toRows)
private def box30493_14_gram93_right : Option (Grid 12) := box30493_14_gram93_rightRows.map Grid.ofRows
private theorem box30493_14_gram93_right_eq : splitChild? row30493Orientation.signs box30493_14_gram93_run0 0 0 3 5 (-93663899260700) true = box30493_14_gram93_right := by decide +kernel

private def box30493_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram93_left.bind (run row30493Orientation.signs 32 0x821081bab175a194a1b3a982a231a280b860b560a3b8a0b8b3759175b075a194a1b3a982a231a280b860b56071203120a3b8a1b8a0b89286b375b1759175b075a2b3a1b381739853b860b560215071203120b175b075978380739563b26387538653825321536352605275325032b560))).map Grid.toRows)
private def box30493_14_gram94_run0 : Option (Grid 12) := box30493_14_gram94_run0Rows.map Grid.ofRows
private theorem box30493_14_gram94_run0_eq : (box30493_14_gram93_left.bind (run row30493Orientation.signs 32 0x821081bab175a194a1b3a982a231a280b860b560a3b8a0b8b3759175b075a194a1b3a982a231a280b860b56071203120a3b8a1b8a0b89286b375b1759175b075a2b3a1b381739853b860b560215071203120b175b075978380739563b26387538653825321536352605275325032b560)) = box30493_14_gram94_run0 := by decide +kernel

private def box30493_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram94_run0.bind (run row30493Orientation.signs 24 0x821081bab175a194a1b3a982a231a280b860b560a3b8a0b8b3759175b075a194a1b3a982a231a280b860b56071203120))).map Grid.toRows)
private def box30493_14_gram94_run32 : Option (Grid 12) := box30493_14_gram94_run32Rows.map Grid.ofRows
private theorem box30493_14_gram94_run32_eq : (box30493_14_gram94_run0.bind (run row30493Orientation.signs 24 0x821081bab175a194a1b3a982a231a280b860b560a3b8a0b8b3759175b075a194a1b3a982a231a280b860b56071203120)) = box30493_14_gram94_run32 := by decide +kernel

private theorem box30493_14_gram94_run : box30493_14_gram93_left.bind (run row30493Orientation.signs 56 0x821081bab175a194a1b3a982a231a280b860b560a3b8a0b8b3759175b075a194a1b3a982a231a280b860b56071203120a3b8a1b8a0b89286b375b1759175b075a2b3a1b381739853b860b560215071203120b175b075978380739563b26387538653825321536352605275325032b560) = box30493_14_gram94_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0x821081bab175a194a1b3a982a231a280b860b560a3b8a0b8b3759175b075a194a1b3a982a231a280b860b56071203120a3b8a1b8a0b89286b375b1759175b075a2b3a1b381739853b860b560215071203120b175b075978380739563b26387538653825321536352605275325032b560 box30493_14_gram94_run0_eq (box30493_14_gram94_run32_eq)

def box30493_14_gram94 : Tree 12 := .close 56 0x821081bab175a194a1b3a982a231a280b860b560a3b8a0b8b3759175b075a194a1b3a982a231a280b860b56071203120a3b8a1b8a0b89286b375b1759175b075a2b3a1b381739853b860b560215071203120b175b075978380739563b26387538653825321536352605275325032b560
private theorem box30493_14_gram94_checked : box30493_14_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram93_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram94_run (by decide +kernel)

private def box30493_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram93_right.bind (run row30493Orientation.signs 32 0x81baa194a1b3a982a231a280a3b8a0b8b1759175b075a194a982a231a280b860b560816071203120a3b8a0b89286b375b075a1b381739853b860b56021503120b17591756175b0759783768380739563a2638753865382536352605275325032))).map Grid.toRows)
private def box30493_14_gram95_run0 : Option (Grid 12) := box30493_14_gram95_run0Rows.map Grid.ofRows
private theorem box30493_14_gram95_run0_eq : (box30493_14_gram93_right.bind (run row30493Orientation.signs 32 0x81baa194a1b3a982a231a280a3b8a0b8b1759175b075a194a982a231a280b860b560816071203120a3b8a0b89286b375b075a1b381739853b860b56021503120b17591756175b0759783768380739563a2638753865382536352605275325032)) = box30493_14_gram95_run0 := by decide +kernel

private def box30493_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram95_run0.bind (run row30493Orientation.signs 16 0x81baa194a1b3a982a231a280a3b8a0b8b1759175b075a194a982a231a280b860))).map Grid.toRows)
private def box30493_14_gram95_run32 : Option (Grid 12) := box30493_14_gram95_run32Rows.map Grid.ofRows
private theorem box30493_14_gram95_run32_eq : (box30493_14_gram95_run0.bind (run row30493Orientation.signs 16 0x81baa194a1b3a982a231a280a3b8a0b8b1759175b075a194a982a231a280b860)) = box30493_14_gram95_run32 := by decide +kernel

private theorem box30493_14_gram95_run : box30493_14_gram93_right.bind (run row30493Orientation.signs 48 0x81baa194a1b3a982a231a280a3b8a0b8b1759175b075a194a982a231a280b860b560816071203120a3b8a0b89286b375b075a1b381739853b860b56021503120b17591756175b0759783768380739563a2638753865382536352605275325032) = box30493_14_gram95_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0x81baa194a1b3a982a231a280a3b8a0b8b1759175b075a194a982a231a280b860b560816071203120a3b8a0b89286b375b075a1b381739853b860b56021503120b17591756175b0759783768380739563a2638753865382536352605275325032 box30493_14_gram95_run0_eq (box30493_14_gram95_run32_eq)

def box30493_14_gram95 : Tree 12 := .close 48 0x81baa194a1b3a982a231a280a3b8a0b8b1759175b075a194a982a231a280b860b560816071203120a3b8a0b89286b375b075a1b381739853b860b56021503120b17591756175b0759783768380739563a2638753865382536352605275325032
private theorem box30493_14_gram95_checked : box30493_14_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram95_run (by decide +kernel)

def box30493_14_gram93 : Tree 12 := .split 16 0xa0837120a3b8b375b8602150b075807387538653635260529832753270325032 3 5 (-93663899260700) box30493_14_gram94 box30493_14_gram95
private theorem box30493_14_gram93_checked : box30493_14_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram89_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram93_run box30493_14_gram93_left_eq box30493_14_gram93_right_eq box30493_14_gram94_checked box30493_14_gram95_checked

def box30493_14_gram89 : Tree 12 := .split 0 0x0 2 3 (79119122786178) box30493_14_gram90 box30493_14_gram93
private theorem box30493_14_gram89_checked : box30493_14_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram89_run box30493_14_gram89_left_eq box30493_14_gram89_right_eq box30493_14_gram90_checked box30493_14_gram93_checked

private def box30493_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram88_right.bind (run row30493Orientation.signs 15 0x548142108173849240317120312021509853875374538253425375325032))).map Grid.toRows)
private def box30493_14_gram96_run0 : Option (Grid 12) := box30493_14_gram96_run0Rows.map Grid.ofRows
private theorem box30493_14_gram96_run0_eq : (box30493_14_gram88_right.bind (run row30493Orientation.signs 15 0x548142108173849240317120312021509853875374538253425375325032)) = box30493_14_gram96_run0 := by decide +kernel

private theorem box30493_14_gram96_run : box30493_14_gram88_right.bind (run row30493Orientation.signs 15 0x548142108173849240317120312021509853875374538253425375325032) = box30493_14_gram96_run0 :=
  box30493_14_gram96_run0_eq

private def box30493_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram96_run0 0 0 2 3 (79119122786178) false).map Grid.toRows)
private def box30493_14_gram96_left : Option (Grid 12) := box30493_14_gram96_leftRows.map Grid.ofRows
private theorem box30493_14_gram96_left_eq : splitChild? row30493Orientation.signs box30493_14_gram96_run0 0 0 2 3 (79119122786178) false = box30493_14_gram96_left := by decide +kernel

private def box30493_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram96_run0 0 0 2 3 (79119122786178) true).map Grid.toRows)
private def box30493_14_gram96_right : Option (Grid 12) := box30493_14_gram96_rightRows.map Grid.ofRows
private theorem box30493_14_gram96_right_eq : splitChild? row30493Orientation.signs box30493_14_gram96_run0 0 0 2 3 (79119122786178) true = box30493_14_gram96_right := by decide +kernel

private def box30493_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram96_left.bind (run row30493Orientation.signs 32 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184bab4a874b5b8a4b1a4a184a1b3849243924382b4315431423184bab4a8b1a4a184849243924382b431423184bab4a8b1a4a184a1b384924392a3824382b431423184bab1a4a2b34392a3824382b431423184bab1a4a2b3a1b34392a382b4314231b1a4a2b3a1b34392b431423143924231b1759175a283817343925471423171203120a3b89286b8539853439274829832439142814231b860816021509286b276b3759175b0759783768380739863956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_14_gram97_run0 : Option (Grid 12) := box30493_14_gram97_run0Rows.map Grid.ofRows
private theorem box30493_14_gram97_run0_eq : (box30493_14_gram96_left.bind (run row30493Orientation.signs 32 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184bab4a874b5b8a4b1a4a184a1b3849243924382b4315431423184bab4a8b1a4a184849243924382b431423184bab4a8b1a4a184a1b384924392a3824382b431423184bab1a4a2b34392a3824382b431423184bab1a4a2b3a1b34392a382b4314231b1a4a2b3a1b34392b431423143924231b1759175a283817343925471423171203120a3b89286b8539853439274829832439142814231b860816021509286b276b3759175b0759783768380739863956387538653825363526052753270325032)) = box30493_14_gram97_run0 := by decide +kernel

private def box30493_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram97_run0.bind (run row30493Orientation.signs 32 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184bab4a874b5b8a4b1a4a184a1b3849243924382b4315431423184bab4a8b1a4a184849243924382b431423184bab4a8b1a4a184a1b384924392a3824382b431423184bab1a4a2b34392a3824382b431423184bab1a4a2b3a1b34392a382b4314231b1a4a2b3a1b34392b431423143924231b1759175a28381734392547142317120))).map Grid.toRows)
private def box30493_14_gram97_run32 : Option (Grid 12) := box30493_14_gram97_run32Rows.map Grid.ofRows
private theorem box30493_14_gram97_run32_eq : (box30493_14_gram97_run0.bind (run row30493Orientation.signs 32 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184bab4a874b5b8a4b1a4a184a1b3849243924382b4315431423184bab4a8b1a4a184849243924382b431423184bab4a8b1a4a184a1b384924392a3824382b431423184bab1a4a2b34392a3824382b431423184bab1a4a2b3a1b34392a382b4314231b1a4a2b3a1b34392b431423143924231b1759175a28381734392547142317120)) = box30493_14_gram97_run32 := by decide +kernel

private def box30493_14_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram97_run32.bind (run row30493Orientation.signs 32 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184bab4a874b5b8a4b1a4a184a1b3849243924382b4315431423184bab4a8b1a4a184849243924382b431423184bab4a8b1a4a184a1b384924392a3824382b4314231))).map Grid.toRows)
private def box30493_14_gram97_run64 : Option (Grid 12) := box30493_14_gram97_run64Rows.map Grid.ofRows
private theorem box30493_14_gram97_run64_eq : (box30493_14_gram97_run32.bind (run row30493Orientation.signs 32 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184bab4a874b5b8a4b1a4a184a1b3849243924382b4315431423184bab4a8b1a4a184849243924382b431423184bab4a8b1a4a184a1b384924392a3824382b4314231)) = box30493_14_gram97_run64 := by decide +kernel

private def box30493_14_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram97_run64.bind (run row30493Orientation.signs 21 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184ba))).map Grid.toRows)
private def box30493_14_gram97_run96 : Option (Grid 12) := box30493_14_gram97_run96Rows.map Grid.ofRows
private theorem box30493_14_gram97_run96_eq : (box30493_14_gram97_run64.bind (run row30493Orientation.signs 21 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184ba)) = box30493_14_gram97_run96 := by decide +kernel

private theorem box30493_14_gram97_run : box30493_14_gram96_left.bind (run row30493Orientation.signs 117 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184bab4a874b5b8a4b1a4a184a1b3849243924382b4315431423184bab4a8b1a4a184849243924382b431423184bab4a8b1a4a184a1b384924392a3824382b431423184bab1a4a2b34392a3824382b431423184bab1a4a2b3a1b34392a382b4314231b1a4a2b3a1b34392b431423143924231b1759175a283817343925471423171203120a3b89286b8539853439274829832439142814231b860816021509286b276b3759175b0759783768380739863956387538653825363526052753270325032) = box30493_14_gram97_run96 :=
  run_from_eq row30493Orientation.signs 32 85 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184bab4a874b5b8a4b1a4a184a1b3849243924382b4315431423184bab4a8b1a4a184849243924382b431423184bab4a8b1a4a184a1b384924392a3824382b431423184bab1a4a2b34392a3824382b431423184bab1a4a2b3a1b34392a382b4314231b1a4a2b3a1b34392b431423143924231b1759175a283817343925471423171203120a3b89286b8539853439274829832439142814231b860816021509286b276b3759175b0759783768380739863956387538653825363526052753270325032 box30493_14_gram97_run0_eq (run_from_eq row30493Orientation.signs 32 53 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184bab4a874b5b8a4b1a4a184a1b3849243924382b4315431423184bab4a8b1a4a184849243924382b431423184bab4a8b1a4a184a1b384924392a3824382b431423184bab1a4a2b34392a3824382b431423184bab1a4a2b3a1b34392a382b4314231b1a4a2b3a1b34392b431423143924231b1759175a28381734392547142317120 box30493_14_gram97_run32_eq (run_from_eq row30493Orientation.signs 32 21 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184bab4a874b5b8a4b1a4a184a1b3849243924382b4315431423184bab4a8b1a4a184849243924382b431423184bab4a8b1a4a184a1b384924392a3824382b4314231 box30493_14_gram97_run64_eq (box30493_14_gram97_run96_eq)))

private def box30493_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram97_run96 0 0 3 5 (-88021678651832) false).map Grid.toRows)
private def box30493_14_gram97_left : Option (Grid 12) := box30493_14_gram97_leftRows.map Grid.ofRows
private theorem box30493_14_gram97_left_eq : splitChild? row30493Orientation.signs box30493_14_gram97_run96 0 0 3 5 (-88021678651832) false = box30493_14_gram97_left := by decide +kernel

private def box30493_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram97_run96 0 0 3 5 (-88021678651832) true).map Grid.toRows)
private def box30493_14_gram97_right : Option (Grid 12) := box30493_14_gram97_rightRows.map Grid.ofRows
private theorem box30493_14_gram97_right_eq : splitChild? row30493Orientation.signs box30493_14_gram97_run96 0 0 3 5 (-88021678651832) true = box30493_14_gram97_right := by decide +kernel

private def box30493_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram97_left.bind (run row30493Orientation.signs 3 0x529692849853))).map Grid.toRows)
private def box30493_14_gram98_run0 : Option (Grid 12) := box30493_14_gram98_run0Rows.map Grid.ofRows
private theorem box30493_14_gram98_run0_eq : (box30493_14_gram97_left.bind (run row30493Orientation.signs 3 0x529692849853)) = box30493_14_gram98_run0 := by decide +kernel

private theorem box30493_14_gram98_run : box30493_14_gram97_left.bind (run row30493Orientation.signs 3 0x529692849853) = box30493_14_gram98_run0 :=
  box30493_14_gram98_run0_eq

def box30493_14_gram98 : Tree 12 := .close 3 0x529692849853
private theorem box30493_14_gram98_checked : box30493_14_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram97_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram98_run (by decide +kernel)

private def box30493_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram97_right.bind (run row30493Orientation.signs 20 0x92414231215042984297928674b5917591b497839563b95398538753865382536352753250325471))).map Grid.toRows)
private def box30493_14_gram99_run0 : Option (Grid 12) := box30493_14_gram99_run0Rows.map Grid.ofRows
private theorem box30493_14_gram99_run0_eq : (box30493_14_gram97_right.bind (run row30493Orientation.signs 20 0x92414231215042984297928674b5917591b497839563b95398538753865382536352753250325471)) = box30493_14_gram99_run0 := by decide +kernel

private theorem box30493_14_gram99_run : box30493_14_gram97_right.bind (run row30493Orientation.signs 20 0x92414231215042984297928674b5917591b497839563b95398538753865382536352753250325471) = box30493_14_gram99_run0 :=
  box30493_14_gram99_run0_eq

def box30493_14_gram99 : Tree 12 := .close 20 0x92414231215042984297928674b5917591b497839563b95398538753865382536352753250325471
private theorem box30493_14_gram99_checked : box30493_14_gram99.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram99_run (by decide +kernel)

def box30493_14_gram97 : Tree 12 := .split 117 0x84bab4a874b5b8a484925471b431423184bab4a874b5b8a4b1a4a1848492439243825471b431423184bab4a874b5b8a4b1a4a184a1b3849243924382b4315431423184bab4a8b1a4a184849243924382b431423184bab4a8b1a4a184a1b384924392a3824382b431423184bab1a4a2b34392a3824382b431423184bab1a4a2b3a1b34392a382b4314231b1a4a2b3a1b34392b431423143924231b1759175a283817343925471423171203120a3b89286b8539853439274829832439142814231b860816021509286b276b3759175b0759783768380739863956387538653825363526052753270325032 3 5 (-88021678651832) box30493_14_gram98 box30493_14_gram99
private theorem box30493_14_gram97_checked : box30493_14_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram96_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram97_run box30493_14_gram97_left_eq box30493_14_gram97_right_eq box30493_14_gram98_checked box30493_14_gram99_checked

private def box30493_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram96_right.bind (run row30493Orientation.signs 32 0x84bab1a44392b4314231b1a4a1b34392423143924231439242314392b43142314392423143924231439242314391b175917571203120a3b892869853b8602150b375b075978380739563865382536352605298329532753270325032))).map Grid.toRows)
private def box30493_14_gram100_run0 : Option (Grid 12) := box30493_14_gram100_run0Rows.map Grid.ofRows
private theorem box30493_14_gram100_run0_eq : (box30493_14_gram96_right.bind (run row30493Orientation.signs 32 0x84bab1a44392b4314231b1a4a1b34392423143924231439242314392b43142314392423143924231439242314391b175917571203120a3b892869853b8602150b375b075978380739563865382536352605298329532753270325032)) = box30493_14_gram100_run0 := by decide +kernel

private def box30493_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram100_run0.bind (run row30493Orientation.signs 14 0x84bab1a44392b4314231b1a4a1b34392423143924231439242314392))).map Grid.toRows)
private def box30493_14_gram100_run32 : Option (Grid 12) := box30493_14_gram100_run32Rows.map Grid.ofRows
private theorem box30493_14_gram100_run32_eq : (box30493_14_gram100_run0.bind (run row30493Orientation.signs 14 0x84bab1a44392b4314231b1a4a1b34392423143924231439242314392)) = box30493_14_gram100_run32 := by decide +kernel

private theorem box30493_14_gram100_run : box30493_14_gram96_right.bind (run row30493Orientation.signs 46 0x84bab1a44392b4314231b1a4a1b34392423143924231439242314392b43142314392423143924231439242314391b175917571203120a3b892869853b8602150b375b075978380739563865382536352605298329532753270325032) = box30493_14_gram100_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x84bab1a44392b4314231b1a4a1b34392423143924231439242314392b43142314392423143924231439242314391b175917571203120a3b892869853b8602150b375b075978380739563865382536352605298329532753270325032 box30493_14_gram100_run0_eq (box30493_14_gram100_run32_eq)

private def box30493_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram100_run32 0 0 3 5 (-88021678651832) false).map Grid.toRows)
private def box30493_14_gram100_left : Option (Grid 12) := box30493_14_gram100_leftRows.map Grid.ofRows
private theorem box30493_14_gram100_left_eq : splitChild? row30493Orientation.signs box30493_14_gram100_run32 0 0 3 5 (-88021678651832) false = box30493_14_gram100_left := by decide +kernel

private def box30493_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram100_run32 0 0 3 5 (-88021678651832) true).map Grid.toRows)
private def box30493_14_gram100_right : Option (Grid 12) := box30493_14_gram100_rightRows.map Grid.ofRows
private theorem box30493_14_gram100_right_eq : splitChild? row30493Orientation.signs box30493_14_gram100_run32 0 0 3 5 (-88021678651832) true = box30493_14_gram100_right := by decide +kernel

private def box30493_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram100_left.bind (run row30493Orientation.signs 27 0x82944231312084bab4a89286985384924392b4314231b860215031209286b375b175b075956398538653825321536352605275325032))).map Grid.toRows)
private def box30493_14_gram101_run0 : Option (Grid 12) := box30493_14_gram101_run0Rows.map Grid.ofRows
private theorem box30493_14_gram101_run0_eq : (box30493_14_gram100_left.bind (run row30493Orientation.signs 27 0x82944231312084bab4a89286985384924392b4314231b860215031209286b375b175b075956398538653825321536352605275325032)) = box30493_14_gram101_run0 := by decide +kernel

private theorem box30493_14_gram101_run : box30493_14_gram100_left.bind (run row30493Orientation.signs 27 0x82944231312084bab4a89286985384924392b4314231b860215031209286b375b175b075956398538653825321536352605275325032) = box30493_14_gram101_run0 :=
  box30493_14_gram101_run0_eq

def box30493_14_gram101 : Tree 12 := .close 27 0x82944231312084bab4a89286985384924392b4314231b860215031209286b375b175b075956398538653825321536352605275325032
private theorem box30493_14_gram101_checked : box30493_14_gram101.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram100_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram101_run (by decide +kernel)

private def box30493_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram100_right.bind (run row30493Orientation.signs 32 0x52969284849298424231312084ba43baa3b8b4a89286985384924392b4314231b8602150312084ba9286b375b175b075b1a48073956398538753865382532153439243826352605275325032b4314231))).map Grid.toRows)
private def box30493_14_gram102_run0 : Option (Grid 12) := box30493_14_gram102_run0Rows.map Grid.ofRows
private theorem box30493_14_gram102_run0_eq : (box30493_14_gram100_right.bind (run row30493Orientation.signs 32 0x52969284849298424231312084ba43baa3b8b4a89286985384924392b4314231b8602150312084ba9286b375b175b075b1a48073956398538753865382532153439243826352605275325032b4314231)) = box30493_14_gram102_run0 := by decide +kernel

private def box30493_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram102_run0.bind (run row30493Orientation.signs 8 0x52969284849298424231312084ba43ba))).map Grid.toRows)
private def box30493_14_gram102_run32 : Option (Grid 12) := box30493_14_gram102_run32Rows.map Grid.ofRows
private theorem box30493_14_gram102_run32_eq : (box30493_14_gram102_run0.bind (run row30493Orientation.signs 8 0x52969284849298424231312084ba43ba)) = box30493_14_gram102_run32 := by decide +kernel

private theorem box30493_14_gram102_run : box30493_14_gram100_right.bind (run row30493Orientation.signs 40 0x52969284849298424231312084ba43baa3b8b4a89286985384924392b4314231b8602150312084ba9286b375b175b075b1a48073956398538753865382532153439243826352605275325032b4314231) = box30493_14_gram102_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x52969284849298424231312084ba43baa3b8b4a89286985384924392b4314231b8602150312084ba9286b375b175b075b1a48073956398538753865382532153439243826352605275325032b4314231 box30493_14_gram102_run0_eq (box30493_14_gram102_run32_eq)

def box30493_14_gram102 : Tree 12 := .close 40 0x52969284849298424231312084ba43baa3b8b4a89286985384924392b4314231b8602150312084ba9286b375b175b075b1a48073956398538753865382532153439243826352605275325032b4314231
private theorem box30493_14_gram102_checked : box30493_14_gram102.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram100_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram102_run (by decide +kernel)

def box30493_14_gram100 : Tree 12 := .split 46 0x84bab1a44392b4314231b1a4a1b34392423143924231439242314392b43142314392423143924231439242314391b175917571203120a3b892869853b8602150b375b075978380739563865382536352605298329532753270325032 3 5 (-88021678651832) box30493_14_gram101 box30493_14_gram102
private theorem box30493_14_gram100_checked : box30493_14_gram100.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram96_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram100_run box30493_14_gram100_left_eq box30493_14_gram100_right_eq box30493_14_gram101_checked box30493_14_gram102_checked

def box30493_14_gram96 : Tree 12 := .split 15 0x548142108173849240317120312021509853875374538253425375325032 2 3 (79119122786178) box30493_14_gram97 box30493_14_gram100
private theorem box30493_14_gram96_checked : box30493_14_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram88_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram96_run box30493_14_gram96_left_eq box30493_14_gram96_right_eq box30493_14_gram97_checked box30493_14_gram100_checked

def box30493_14_gram88 : Tree 12 := .split 1 0x9532 3 5 (-90842788956266) box30493_14_gram89 box30493_14_gram96
theorem box30493_14_gram88_checked : box30493_14_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram84_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram88_run box30493_14_gram88_left_eq box30493_14_gram88_right_eq box30493_14_gram89_checked box30493_14_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
