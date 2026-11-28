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
private theorem box30493_14_gram37_run : box30493_14_gram36_left.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram36_left :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram36_left

private def box30493_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram36_left 0 0 2 3 (79119122786178) false).map Grid.toRows)
private def box30493_14_gram37_left : Option (Grid 12) := box30493_14_gram37_leftRows.map Grid.ofRows
private theorem box30493_14_gram37_left_eq : splitChild? row30493Orientation.signs box30493_14_gram36_left 0 0 2 3 (79119122786178) false = box30493_14_gram37_left := by decide +kernel

private def box30493_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram36_left 0 0 2 3 (79119122786178) true).map Grid.toRows)
private def box30493_14_gram37_right : Option (Grid 12) := box30493_14_gram37_rightRows.map Grid.ofRows
private theorem box30493_14_gram37_right_eq : splitChild? row30493Orientation.signs box30493_14_gram36_left 0 0 2 3 (79119122786178) true = box30493_14_gram37_right := by decide +kernel

private def box30493_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram37_left.bind (run row30493Orientation.signs 27 0xa3b8b375b07543924231b860b560b075a283b5603120a3b8b375b0759832b860b5602150b07592638653825363526052753270325032))).map Grid.toRows)
private def box30493_14_gram38_run0 : Option (Grid 12) := box30493_14_gram38_run0Rows.map Grid.ofRows
private theorem box30493_14_gram38_run0_eq : (box30493_14_gram37_left.bind (run row30493Orientation.signs 27 0xa3b8b375b07543924231b860b560b075a283b5603120a3b8b375b0759832b860b5602150b07592638653825363526052753270325032)) = box30493_14_gram38_run0 := by decide +kernel

private theorem box30493_14_gram38_run : box30493_14_gram37_left.bind (run row30493Orientation.signs 27 0xa3b8b375b07543924231b860b560b075a283b5603120a3b8b375b0759832b860b5602150b07592638653825363526052753270325032) = box30493_14_gram38_run0 :=
  box30493_14_gram38_run0_eq

private def box30493_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram38_run0 0 0 3 5 (-104948340478437) false).map Grid.toRows)
private def box30493_14_gram38_left : Option (Grid 12) := box30493_14_gram38_leftRows.map Grid.ofRows
private theorem box30493_14_gram38_left_eq : splitChild? row30493Orientation.signs box30493_14_gram38_run0 0 0 3 5 (-104948340478437) false = box30493_14_gram38_left := by decide +kernel

private def box30493_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram38_run0 0 0 3 5 (-104948340478437) true).map Grid.toRows)
private def box30493_14_gram38_right : Option (Grid 12) := box30493_14_gram38_rightRows.map Grid.ofRows
private theorem box30493_14_gram38_right_eq : splitChild? row30493Orientation.signs box30493_14_gram38_run0 0 0 3 5 (-104948340478437) true = box30493_14_gram38_right := by decide +kernel

private def box30493_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram38_left.bind (run row30493Orientation.signs 32 0x6051618081baa194a1b3a982a382a280b860b160a0b8b075a2b3a382a0414031b560b2309185b375b075a2b3a1b3817343924231b560b160b23071203120a3b89286b276b375b175b075985343924231b860b5608160765061502150712031209286b075768380739563875386538253215363526052953275325032b560))).map Grid.toRows)
private def box30493_14_gram39_run0 : Option (Grid 12) := box30493_14_gram39_run0Rows.map Grid.ofRows
private theorem box30493_14_gram39_run0_eq : (box30493_14_gram38_left.bind (run row30493Orientation.signs 32 0x6051618081baa194a1b3a982a382a280b860b160a0b8b075a2b3a382a0414031b560b2309185b375b075a2b3a1b3817343924231b560b160b23071203120a3b89286b276b375b175b075985343924231b860b5608160765061502150712031209286b075768380739563875386538253215363526052953275325032b560)) = box30493_14_gram39_run0 := by decide +kernel

private def box30493_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram39_run0.bind (run row30493Orientation.signs 31 0x6051618081baa194a1b3a982a382a280b860b160a0b8b075a2b3a382a0414031b560b2309185b375b075a2b3a1b3817343924231b560b160b23071203120))).map Grid.toRows)
private def box30493_14_gram39_run32 : Option (Grid 12) := box30493_14_gram39_run32Rows.map Grid.ofRows
private theorem box30493_14_gram39_run32_eq : (box30493_14_gram39_run0.bind (run row30493Orientation.signs 31 0x6051618081baa194a1b3a982a382a280b860b160a0b8b075a2b3a382a0414031b560b2309185b375b075a2b3a1b3817343924231b560b160b23071203120)) = box30493_14_gram39_run32 := by decide +kernel

private theorem box30493_14_gram39_run : box30493_14_gram38_left.bind (run row30493Orientation.signs 63 0x6051618081baa194a1b3a982a382a280b860b160a0b8b075a2b3a382a0414031b560b2309185b375b075a2b3a1b3817343924231b560b160b23071203120a3b89286b276b375b175b075985343924231b860b5608160765061502150712031209286b075768380739563875386538253215363526052953275325032b560) = box30493_14_gram39_run32 :=
  run_from_eq row30493Orientation.signs 32 31 0x6051618081baa194a1b3a982a382a280b860b160a0b8b075a2b3a382a0414031b560b2309185b375b075a2b3a1b3817343924231b560b160b23071203120a3b89286b276b375b175b075985343924231b860b5608160765061502150712031209286b075768380739563875386538253215363526052953275325032b560 box30493_14_gram39_run0_eq (box30493_14_gram39_run32_eq)

def box30493_14_gram39 : Tree 12 := .close 63 0x6051618081baa194a1b3a982a382a280b860b160a0b8b075a2b3a382a0414031b560b2309185b375b075a2b3a1b3817343924231b560b160b23071203120a3b89286b276b375b175b075985343924231b860b5608160765061502150712031209286b075768380739563875386538253215363526052953275325032b560
private theorem box30493_14_gram39_checked : box30493_14_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram39_run (by decide +kernel)

private def box30493_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram38_right.bind (run row30493Orientation.signs 32 0x81bab175a194a1b3a982a280b860b560a0b8a2b3a041403171203120a3b89286b2769185b375b075a1b3817398534392a3824231b860b560b1608160716076507150615021509286b375b075a2b3768380739563b26387538653825363526052953275325032b230))).map Grid.toRows)
private def box30493_14_gram40_run0 : Option (Grid 12) := box30493_14_gram40_run0Rows.map Grid.ofRows
private theorem box30493_14_gram40_run0_eq : (box30493_14_gram38_right.bind (run row30493Orientation.signs 32 0x81bab175a194a1b3a982a280b860b560a0b8a2b3a041403171203120a3b89286b2769185b375b075a1b3817398534392a3824231b860b560b1608160716076507150615021509286b375b075a2b3768380739563b26387538653825363526052953275325032b230)) = box30493_14_gram40_run0 := by decide +kernel

private def box30493_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram40_run0.bind (run row30493Orientation.signs 20 0x81bab175a194a1b3a982a280b860b560a0b8a2b3a041403171203120a3b89286b2769185b375b075))).map Grid.toRows)
private def box30493_14_gram40_run32 : Option (Grid 12) := box30493_14_gram40_run32Rows.map Grid.ofRows
private theorem box30493_14_gram40_run32_eq : (box30493_14_gram40_run0.bind (run row30493Orientation.signs 20 0x81bab175a194a1b3a982a280b860b560a0b8a2b3a041403171203120a3b89286b2769185b375b075)) = box30493_14_gram40_run32 := by decide +kernel

private theorem box30493_14_gram40_run : box30493_14_gram38_right.bind (run row30493Orientation.signs 52 0x81bab175a194a1b3a982a280b860b560a0b8a2b3a041403171203120a3b89286b2769185b375b075a1b3817398534392a3824231b860b560b1608160716076507150615021509286b375b075a2b3768380739563b26387538653825363526052953275325032b230) = box30493_14_gram40_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0x81bab175a194a1b3a982a280b860b560a0b8a2b3a041403171203120a3b89286b2769185b375b075a1b3817398534392a3824231b860b560b1608160716076507150615021509286b375b075a2b3768380739563b26387538653825363526052953275325032b230 box30493_14_gram40_run0_eq (box30493_14_gram40_run32_eq)

def box30493_14_gram40 : Tree 12 := .close 52 0x81bab175a194a1b3a982a280b860b560a0b8a2b3a041403171203120a3b89286b2769185b375b075a1b3817398534392a3824231b860b560b1608160716076507150615021509286b375b075a2b3768380739563b26387538653825363526052953275325032b230
private theorem box30493_14_gram40_checked : box30493_14_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram40_run (by decide +kernel)

def box30493_14_gram38 : Tree 12 := .split 27 0xa3b8b375b07543924231b860b560b075a283b5603120a3b8b375b0759832b860b5602150b07592638653825363526052753270325032 3 5 (-104948340478437) box30493_14_gram39 box30493_14_gram40
private theorem box30493_14_gram38_checked : box30493_14_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram38_run box30493_14_gram38_left_eq box30493_14_gram38_right_eq box30493_14_gram39_checked box30493_14_gram40_checked

private def box30493_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram37_right.bind (run row30493Orientation.signs 32 0x84ba5481b860b560b45084bab0755481b560b45084bab0755481b860b560b45084bab075b860b560b450403154977498b07581739853849243924231b5608160615071203120b075978380739563926387538653825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_14_gram41_run0 : Option (Grid 12) := box30493_14_gram41_run0Rows.map Grid.ofRows
private theorem box30493_14_gram41_run0_eq : (box30493_14_gram37_right.bind (run row30493Orientation.signs 32 0x84ba5481b860b560b45084bab0755481b560b45084bab0755481b860b560b45084bab075b860b560b450403154977498b07581739853849243924231b5608160615071203120b075978380739563926387538653825321536352605298329532753270325032)) = box30493_14_gram41_run0 := by decide +kernel

private def box30493_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram41_run0.bind (run row30493Orientation.signs 19 0x84ba5481b860b560b45084bab0755481b560b45084bab0755481b860b560b45084bab075b860))).map Grid.toRows)
private def box30493_14_gram41_run32 : Option (Grid 12) := box30493_14_gram41_run32Rows.map Grid.ofRows
private theorem box30493_14_gram41_run32_eq : (box30493_14_gram41_run0.bind (run row30493Orientation.signs 19 0x84ba5481b860b560b45084bab0755481b560b45084bab0755481b860b560b45084bab075b860)) = box30493_14_gram41_run32 := by decide +kernel

private theorem box30493_14_gram41_run : box30493_14_gram37_right.bind (run row30493Orientation.signs 51 0x84ba5481b860b560b45084bab0755481b560b45084bab0755481b860b560b45084bab075b860b560b450403154977498b07581739853849243924231b5608160615071203120b075978380739563926387538653825321536352605298329532753270325032) = box30493_14_gram41_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0x84ba5481b860b560b45084bab0755481b560b45084bab0755481b860b560b45084bab075b860b560b450403154977498b07581739853849243924231b5608160615071203120b075978380739563926387538653825321536352605298329532753270325032 box30493_14_gram41_run0_eq (box30493_14_gram41_run32_eq)

private def box30493_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram41_run32 0 0 3 5 (-104948340478437) false).map Grid.toRows)
private def box30493_14_gram41_left : Option (Grid 12) := box30493_14_gram41_leftRows.map Grid.ofRows
private theorem box30493_14_gram41_left_eq : splitChild? row30493Orientation.signs box30493_14_gram41_run32 0 0 3 5 (-104948340478437) false = box30493_14_gram41_left := by decide +kernel

private def box30493_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram41_run32 0 0 3 5 (-104948340478437) true).map Grid.toRows)
private def box30493_14_gram41_right : Option (Grid 12) := box30493_14_gram41_rightRows.map Grid.ofRows
private theorem box30493_14_gram41_right_eq : splitChild? row30493Orientation.signs box30493_14_gram41_run32 0 0 3 5 (-104948340478437) true = box30493_14_gram41_right := by decide +kernel

private def box30493_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram41_left.bind (run row30493Orientation.signs 32 0xa086a1b3b1a3a382a041a6b0a286a086a1b3b1a3a382a6b0b560b160a286a086a041a6b0a280a286a086b375b075a1b3a6b0b560a0414085b375b075a1b3b560b16084baa3b8b375b175b075b860b5608160b4506150312081738073875386538253715321536352605275325032))).map Grid.toRows)
private def box30493_14_gram42_run0 : Option (Grid 12) := box30493_14_gram42_run0Rows.map Grid.ofRows
private theorem box30493_14_gram42_run0_eq : (box30493_14_gram41_left.bind (run row30493Orientation.signs 32 0xa086a1b3b1a3a382a041a6b0a286a086a1b3b1a3a382a6b0b560b160a286a086a041a6b0a280a286a086b375b075a1b3a6b0b560a0414085b375b075a1b3b560b16084baa3b8b375b175b075b860b5608160b4506150312081738073875386538253715321536352605275325032)) = box30493_14_gram42_run0 := by decide +kernel

private def box30493_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram42_run0.bind (run row30493Orientation.signs 23 0xa086a1b3b1a3a382a041a6b0a286a086a1b3b1a3a382a6b0b560b160a286a086a041a6b0a280a286a086b375b075))).map Grid.toRows)
private def box30493_14_gram42_run32 : Option (Grid 12) := box30493_14_gram42_run32Rows.map Grid.ofRows
private theorem box30493_14_gram42_run32_eq : (box30493_14_gram42_run0.bind (run row30493Orientation.signs 23 0xa086a1b3b1a3a382a041a6b0a286a086a1b3b1a3a382a6b0b560b160a286a086a041a6b0a280a286a086b375b075)) = box30493_14_gram42_run32 := by decide +kernel

private theorem box30493_14_gram42_run : box30493_14_gram41_left.bind (run row30493Orientation.signs 55 0xa086a1b3b1a3a382a041a6b0a286a086a1b3b1a3a382a6b0b560b160a286a086a041a6b0a280a286a086b375b075a1b3a6b0b560a0414085b375b075a1b3b560b16084baa3b8b375b175b075b860b5608160b4506150312081738073875386538253715321536352605275325032) = box30493_14_gram42_run32 :=
  run_from_eq row30493Orientation.signs 32 23 0xa086a1b3b1a3a382a041a6b0a286a086a1b3b1a3a382a6b0b560b160a286a086a041a6b0a280a286a086b375b075a1b3a6b0b560a0414085b375b075a1b3b560b16084baa3b8b375b175b075b860b5608160b4506150312081738073875386538253715321536352605275325032 box30493_14_gram42_run0_eq (box30493_14_gram42_run32_eq)

private def box30493_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram42_run32 0 0 2 3 (81407339173790) false).map Grid.toRows)
private def box30493_14_gram42_left : Option (Grid 12) := box30493_14_gram42_leftRows.map Grid.ofRows
private theorem box30493_14_gram42_left_eq : splitChild? row30493Orientation.signs box30493_14_gram42_run32 0 0 2 3 (81407339173790) false = box30493_14_gram42_left := by decide +kernel

private def box30493_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram42_run32 0 0 2 3 (81407339173790) true).map Grid.toRows)
private def box30493_14_gram42_right : Option (Grid 12) := box30493_14_gram42_rightRows.map Grid.ofRows
private theorem box30493_14_gram42_right_eq : splitChild? row30493Orientation.signs box30493_14_gram42_run32 0 0 2 3 (81407339173790) true = box30493_14_gram42_right := by decide +kernel

private def box30493_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram42_left.bind (run row30493Orientation.signs 32 0xb1a881a6a194a1b3b1a3a982a3829832a6b0b8a0a280b860b16081606150a2869286a0869185b375b075807398639563875386538253635260529532753270325032a041a6b0))).map Grid.toRows)
private def box30493_14_gram43_run0 : Option (Grid 12) := box30493_14_gram43_run0Rows.map Grid.ofRows
private theorem box30493_14_gram43_run0_eq : (box30493_14_gram42_left.bind (run row30493Orientation.signs 32 0xb1a881a6a194a1b3b1a3a982a3829832a6b0b8a0a280b860b16081606150a2869286a0869185b375b075807398639563875386538253635260529532753270325032a041a6b0)) = box30493_14_gram43_run0 := by decide +kernel

private def box30493_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram43_run0.bind (run row30493Orientation.signs 3 0xb1a881a6a194))).map Grid.toRows)
private def box30493_14_gram43_run32 : Option (Grid 12) := box30493_14_gram43_run32Rows.map Grid.ofRows
private theorem box30493_14_gram43_run32_eq : (box30493_14_gram43_run0.bind (run row30493Orientation.signs 3 0xb1a881a6a194)) = box30493_14_gram43_run32 := by decide +kernel

private theorem box30493_14_gram43_run : box30493_14_gram42_left.bind (run row30493Orientation.signs 35 0xb1a881a6a194a1b3b1a3a982a3829832a6b0b8a0a280b860b16081606150a2869286a0869185b375b075807398639563875386538253635260529532753270325032a041a6b0) = box30493_14_gram43_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0xb1a881a6a194a1b3b1a3a982a3829832a6b0b8a0a280b860b16081606150a2869286a0869185b375b075807398639563875386538253635260529532753270325032a041a6b0 box30493_14_gram43_run0_eq (box30493_14_gram43_run32_eq)

def box30493_14_gram43 : Tree 12 := .close 35 0xb1a881a6a194a1b3b1a3a982a3829832a6b0b8a0a280b860b16081606150a2869286a0869185b375b075807398639563875386538253635260529532753270325032a041a6b0
private theorem box30493_14_gram43_checked : box30493_14_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram43_run (by decide +kernel)

private def box30493_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram42_right.bind (run row30493Orientation.signs 11 0x821081bab860b160b075807382532153753270325032))).map Grid.toRows)
private def box30493_14_gram44_run0 : Option (Grid 12) := box30493_14_gram44_run0Rows.map Grid.ofRows
private theorem box30493_14_gram44_run0_eq : (box30493_14_gram42_right.bind (run row30493Orientation.signs 11 0x821081bab860b160b075807382532153753270325032)) = box30493_14_gram44_run0 := by decide +kernel

private theorem box30493_14_gram44_run : box30493_14_gram42_right.bind (run row30493Orientation.signs 11 0x821081bab860b160b075807382532153753270325032) = box30493_14_gram44_run0 :=
  box30493_14_gram44_run0_eq

def box30493_14_gram44 : Tree 12 := .close 11 0x821081bab860b160b075807382532153753270325032
private theorem box30493_14_gram44_checked : box30493_14_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram44_run (by decide +kernel)

def box30493_14_gram42 : Tree 12 := .split 55 0xa086a1b3b1a3a382a041a6b0a286a086a1b3b1a3a382a6b0b560b160a286a086a041a6b0a280a286a086b375b075a1b3a6b0b560a0414085b375b075a1b3b560b16084baa3b8b375b175b075b860b5608160b4506150312081738073875386538253715321536352605275325032 2 3 (81407339173790) box30493_14_gram43 box30493_14_gram44
private theorem box30493_14_gram42_checked : box30493_14_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram42_run box30493_14_gram42_left_eq box30493_14_gram42_right_eq box30493_14_gram43_checked box30493_14_gram44_checked

private def box30493_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram41_right.bind (run row30493Orientation.signs 32 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280b860b56084ba4298b475b0757453438254714280745084ba4298b47574534382408254714280b860b560745084ba4298b475b07574534382408254714280b860b560745084ba42984085b0757453438254814280b860b560b45084ba42984085b075a1b354814231b860b560b160b45084baa3b84085b375b075817343825481b860b560b45071203120421084ba9286b07598535481b860b5608160b4506150215084bab075978381738073956387538653825363526052753250325481b450))).map Grid.toRows)
private def box30493_14_gram45_run0 : Option (Grid 12) := box30493_14_gram45_run0Rows.map Grid.ofRows
private theorem box30493_14_gram45_run0_eq : (box30493_14_gram41_right.bind (run row30493Orientation.signs 32 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280b860b56084ba4298b475b0757453438254714280745084ba4298b47574534382408254714280b860b560745084ba4298b475b07574534382408254714280b860b560745084ba42984085b0757453438254814280b860b560b45084ba42984085b075a1b354814231b860b560b160b45084baa3b84085b375b075817343825481b860b560b45071203120421084ba9286b07598535481b860b5608160b4506150215084bab075978381738073956387538653825363526052753250325481b450)) = box30493_14_gram45_run0 := by decide +kernel

private def box30493_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram45_run0.bind (run row30493Orientation.signs 32 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280b860b56084ba4298b475b0757453438254714280745084ba4298b47574534382408254714280b860b560745084ba4298b475b07574534382408254714280b860b560745084ba42984085b0757453438254814280b860b560b45084ba42984085b075a1b354814231b860b560b160b45084baa3b84085b375b075817343825481))).map Grid.toRows)
private def box30493_14_gram45_run32 : Option (Grid 12) := box30493_14_gram45_run32Rows.map Grid.ofRows
private theorem box30493_14_gram45_run32_eq : (box30493_14_gram45_run0.bind (run row30493Orientation.signs 32 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280b860b56084ba4298b475b0757453438254714280745084ba4298b47574534382408254714280b860b560745084ba4298b475b07574534382408254714280b860b560745084ba42984085b0757453438254814280b860b560b45084ba42984085b075a1b354814231b860b560b160b45084baa3b84085b375b075817343825481)) = box30493_14_gram45_run32 := by decide +kernel

private def box30493_14_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram45_run32.bind (run row30493Orientation.signs 32 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280b860b56084ba4298b475b0757453438254714280745084ba4298b47574534382408254714280b860b560745084ba4298b475b07574534382408254714280b860))).map Grid.toRows)
private def box30493_14_gram45_run64 : Option (Grid 12) := box30493_14_gram45_run64Rows.map Grid.ofRows
private theorem box30493_14_gram45_run64_eq : (box30493_14_gram45_run32.bind (run row30493Orientation.signs 32 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280b860b56084ba4298b475b0757453438254714280745084ba4298b47574534382408254714280b860b560745084ba4298b475b07574534382408254714280b860)) = box30493_14_gram45_run64 := by decide +kernel

private def box30493_14_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram45_run64.bind (run row30493Orientation.signs 21 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280))).map Grid.toRows)
private def box30493_14_gram45_run96 : Option (Grid 12) := box30493_14_gram45_run96Rows.map Grid.ofRows
private theorem box30493_14_gram45_run96_eq : (box30493_14_gram45_run64.bind (run row30493Orientation.signs 21 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280)) = box30493_14_gram45_run96 := by decide +kernel

private theorem box30493_14_gram45_run : box30493_14_gram41_right.bind (run row30493Orientation.signs 117 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280b860b56084ba4298b475b0757453438254714280745084ba4298b47574534382408254714280b860b560745084ba4298b475b07574534382408254714280b860b560745084ba42984085b0757453438254814280b860b560b45084ba42984085b075a1b354814231b860b560b160b45084baa3b84085b375b075817343825481b860b560b45071203120421084ba9286b07598535481b860b5608160b4506150215084bab075978381738073956387538653825363526052753250325481b450) = box30493_14_gram45_run96 :=
  run_from_eq row30493Orientation.signs 32 85 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280b860b56084ba4298b475b0757453438254714280745084ba4298b47574534382408254714280b860b560745084ba4298b475b07574534382408254714280b860b560745084ba42984085b0757453438254814280b860b560b45084ba42984085b075a1b354814231b860b560b160b45084baa3b84085b375b075817343825481b860b560b45071203120421084ba9286b07598535481b860b5608160b4506150215084bab075978381738073956387538653825363526052753250325481b450 box30493_14_gram45_run0_eq (run_from_eq row30493Orientation.signs 32 53 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280b860b56084ba4298b475b0757453438254714280745084ba4298b47574534382408254714280b860b560745084ba4298b475b07574534382408254714280b860b560745084ba42984085b0757453438254814280b860b560b45084ba42984085b075a1b354814231b860b560b160b45084baa3b84085b375b075817343825481 box30493_14_gram45_run32_eq (run_from_eq row30493Orientation.signs 32 21 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280b860b56084ba4298b475b0757453438254714280745084ba4298b47574534382408254714280b860b560745084ba4298b475b07574534382408254714280b860 box30493_14_gram45_run64_eq (box30493_14_gram45_run96_eq)))

private def box30493_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram45_run96 0 0 2 3 (81407339173790) false).map Grid.toRows)
private def box30493_14_gram45_left : Option (Grid 12) := box30493_14_gram45_leftRows.map Grid.ofRows
private theorem box30493_14_gram45_left_eq : splitChild? row30493Orientation.signs box30493_14_gram45_run96 0 0 2 3 (81407339173790) false = box30493_14_gram45_left := by decide +kernel

private def box30493_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram45_run96 0 0 2 3 (81407339173790) true).map Grid.toRows)
private def box30493_14_gram45_right : Option (Grid 12) := box30493_14_gram45_rightRows.map Grid.ofRows
private theorem box30493_14_gram45_right_eq : splitChild? row30493Orientation.signs box30493_14_gram45_run96 0 0 2 3 (81407339173790) true = box30493_14_gram45_right := by decide +kernel

private def box30493_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram45_left.bind (run row30493Orientation.signs 27 0x98434392438298324251215084ba429854979286b4755493978398639563875386538253849243924382635298327532503254714280))).map Grid.toRows)
private def box30493_14_gram46_run0 : Option (Grid 12) := box30493_14_gram46_run0Rows.map Grid.ofRows
private theorem box30493_14_gram46_run0_eq : (box30493_14_gram45_left.bind (run row30493Orientation.signs 27 0x98434392438298324251215084ba429854979286b4755493978398639563875386538253849243924382635298327532503254714280)) = box30493_14_gram46_run0 := by decide +kernel

private theorem box30493_14_gram46_run : box30493_14_gram45_left.bind (run row30493Orientation.signs 27 0x98434392438298324251215084ba429854979286b4755493978398639563875386538253849243924382635298327532503254714280) = box30493_14_gram46_run0 :=
  box30493_14_gram46_run0_eq

def box30493_14_gram46 : Tree 12 := .close 27 0x98434392438298324251215084ba429854979286b4755493978398639563875386538253849243924382635298327532503254714280
private theorem box30493_14_gram46_checked : box30493_14_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram46_run (by decide +kernel)

private def box30493_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram45_right.bind (run row30493Orientation.signs 27 0x81baa194a982a280b860b16081609286a0869185b075a2b3817380739563b263875386538253635260529532753270325032a6b0a280))).map Grid.toRows)
private def box30493_14_gram47_run0 : Option (Grid 12) := box30493_14_gram47_run0Rows.map Grid.ofRows
private theorem box30493_14_gram47_run0_eq : (box30493_14_gram45_right.bind (run row30493Orientation.signs 27 0x81baa194a982a280b860b16081609286a0869185b075a2b3817380739563b263875386538253635260529532753270325032a6b0a280)) = box30493_14_gram47_run0 := by decide +kernel

private theorem box30493_14_gram47_run : box30493_14_gram45_right.bind (run row30493Orientation.signs 27 0x81baa194a982a280b860b16081609286a0869185b075a2b3817380739563b263875386538253635260529532753270325032a6b0a280) = box30493_14_gram47_run0 :=
  box30493_14_gram47_run0_eq

def box30493_14_gram47 : Tree 12 := .close 27 0x81baa194a982a280b860b16081609286a0869185b075a2b3817380739563b263875386538253635260529532753270325032a6b0a280
private theorem box30493_14_gram47_checked : box30493_14_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram47_run (by decide +kernel)

def box30493_14_gram45 : Tree 12 := .split 117 0x84ba74984298b4755471a04184ba7498b475547184ba7498b475547184ba7498b4757453438254714280b860b56084ba4298b475b0757453438254714280745084ba4298b47574534382408254714280b860b560745084ba4298b475b07574534382408254714280b860b560745084ba42984085b0757453438254814280b860b560b45084ba42984085b075a1b354814231b860b560b160b45084baa3b84085b375b075817343825481b860b560b45071203120421084ba9286b07598535481b860b5608160b4506150215084bab075978381738073956387538653825363526052753250325481b450 2 3 (81407339173790) box30493_14_gram46 box30493_14_gram47
private theorem box30493_14_gram45_checked : box30493_14_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram45_run box30493_14_gram45_left_eq box30493_14_gram45_right_eq box30493_14_gram46_checked box30493_14_gram47_checked

def box30493_14_gram41 : Tree 12 := .split 51 0x84ba5481b860b560b45084bab0755481b560b45084bab0755481b860b560b45084bab075b860b560b450403154977498b07581739853849243924231b5608160615071203120b075978380739563926387538653825321536352605298329532753270325032 3 5 (-104948340478437) box30493_14_gram42 box30493_14_gram45
private theorem box30493_14_gram41_checked : box30493_14_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram41_run box30493_14_gram41_left_eq box30493_14_gram41_right_eq box30493_14_gram42_checked box30493_14_gram45_checked

def box30493_14_gram37 : Tree 12 := .split 0 0x0 2 3 (79119122786178) box30493_14_gram38 box30493_14_gram41
theorem box30493_14_gram37_checked : box30493_14_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram37_run box30493_14_gram37_left_eq box30493_14_gram37_right_eq box30493_14_gram38_checked box30493_14_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
