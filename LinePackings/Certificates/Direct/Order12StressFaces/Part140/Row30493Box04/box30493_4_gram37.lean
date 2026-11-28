module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.Bounds

/-! # Gram checks for row 30493 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram36_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
private def box30493_4_gram37_run0 : Option (Grid 12) := box30493_4_gram37_run0Rows.map Grid.ofRows
private theorem box30493_4_gram37_run0_eq : (box30493_4_gram36_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_4_gram37_run0 := by decide +kernel

private theorem box30493_4_gram37_run : box30493_4_gram36_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_4_gram37_run0 :=
  box30493_4_gram37_run0_eq

private def box30493_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram37_run0 0 0 3 5 (-88303735957386) false).map Grid.toRows)
private def box30493_4_gram37_left : Option (Grid 12) := box30493_4_gram37_leftRows.map Grid.ofRows
private theorem box30493_4_gram37_left_eq : splitChild? row30493Orientation.signs box30493_4_gram37_run0 0 0 3 5 (-88303735957386) false = box30493_4_gram37_left := by decide +kernel

private def box30493_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram37_run0 0 0 3 5 (-88303735957386) true).map Grid.toRows)
private def box30493_4_gram37_right : Option (Grid 12) := box30493_4_gram37_rightRows.map Grid.ofRows
private theorem box30493_4_gram37_right_eq : splitChild? row30493Orientation.signs box30493_4_gram37_run0 0 0 3 5 (-88303735957386) true = box30493_4_gram37_right := by decide +kernel

private theorem box30493_4_gram38_run : box30493_4_gram37_left.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram37_left :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram37_left

private def box30493_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram37_left 0 0 2 3 (76570603285805) false).map Grid.toRows)
private def box30493_4_gram38_left : Option (Grid 12) := box30493_4_gram38_leftRows.map Grid.ofRows
private theorem box30493_4_gram38_left_eq : splitChild? row30493Orientation.signs box30493_4_gram37_left 0 0 2 3 (76570603285805) false = box30493_4_gram38_left := by decide +kernel

private def box30493_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram37_left 0 0 2 3 (76570603285805) true).map Grid.toRows)
private def box30493_4_gram38_right : Option (Grid 12) := box30493_4_gram38_rightRows.map Grid.ofRows
private theorem box30493_4_gram38_right_eq : splitChild? row30493Orientation.signs box30493_4_gram37_left 0 0 2 3 (76570603285805) true = box30493_4_gram38_right := by decide +kernel

private def box30493_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram38_left.bind (run row30493Orientation.signs 1 0xb263))).map Grid.toRows)
private def box30493_4_gram39_run0 : Option (Grid 12) := box30493_4_gram39_run0Rows.map Grid.ofRows
private theorem box30493_4_gram39_run0_eq : (box30493_4_gram38_left.bind (run row30493Orientation.signs 1 0xb263)) = box30493_4_gram39_run0 := by decide +kernel

private theorem box30493_4_gram39_run : box30493_4_gram38_left.bind (run row30493Orientation.signs 1 0xb263) = box30493_4_gram39_run0 :=
  box30493_4_gram39_run0_eq

private def box30493_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram39_run0 0 0 3 5 (-100036868628965) false).map Grid.toRows)
private def box30493_4_gram39_left : Option (Grid 12) := box30493_4_gram39_leftRows.map Grid.ofRows
private theorem box30493_4_gram39_left_eq : splitChild? row30493Orientation.signs box30493_4_gram39_run0 0 0 3 5 (-100036868628965) false = box30493_4_gram39_left := by decide +kernel

private def box30493_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram39_run0 0 0 3 5 (-100036868628965) true).map Grid.toRows)
private def box30493_4_gram39_right : Option (Grid 12) := box30493_4_gram39_rightRows.map Grid.ofRows
private theorem box30493_4_gram39_right_eq : splitChild? row30493Orientation.signs box30493_4_gram39_run0 0 0 3 5 (-100036868628965) true = box30493_4_gram39_right := by decide +kernel

private theorem box30493_4_gram40_run : box30493_4_gram39_left.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram39_left :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram39_left

private def box30493_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram39_left 0 0 2 3 (70704036950015) false).map Grid.toRows)
private def box30493_4_gram40_left : Option (Grid 12) := box30493_4_gram40_leftRows.map Grid.ofRows
private theorem box30493_4_gram40_left_eq : splitChild? row30493Orientation.signs box30493_4_gram39_left 0 0 2 3 (70704036950015) false = box30493_4_gram40_left := by decide +kernel

private def box30493_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram39_left 0 0 2 3 (70704036950015) true).map Grid.toRows)
private def box30493_4_gram40_right : Option (Grid 12) := box30493_4_gram40_rightRows.map Grid.ofRows
private theorem box30493_4_gram40_right_eq : splitChild? row30493Orientation.signs box30493_4_gram39_left 0 0 2 3 (70704036950015) true = box30493_4_gram40_right := by decide +kernel

private def box30493_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram40_left.bind (run row30493Orientation.signs 17 0xa5b3a3b8b860712031202150b375b075807387538653635260529832753270325032))).map Grid.toRows)
private def box30493_4_gram41_run0 : Option (Grid 12) := box30493_4_gram41_run0Rows.map Grid.ofRows
private theorem box30493_4_gram41_run0_eq : (box30493_4_gram40_left.bind (run row30493Orientation.signs 17 0xa5b3a3b8b860712031202150b375b075807387538653635260529832753270325032)) = box30493_4_gram41_run0 := by decide +kernel

private theorem box30493_4_gram41_run : box30493_4_gram40_left.bind (run row30493Orientation.signs 17 0xa5b3a3b8b860712031202150b375b075807387538653635260529832753270325032) = box30493_4_gram41_run0 :=
  box30493_4_gram41_run0_eq

private def box30493_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram41_run0 0 0 3 5 (-105903434964755) false).map Grid.toRows)
private def box30493_4_gram41_left : Option (Grid 12) := box30493_4_gram41_leftRows.map Grid.ofRows
private theorem box30493_4_gram41_left_eq : splitChild? row30493Orientation.signs box30493_4_gram41_run0 0 0 3 5 (-105903434964755) false = box30493_4_gram41_left := by decide +kernel

private def box30493_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram41_run0 0 0 3 5 (-105903434964755) true).map Grid.toRows)
private def box30493_4_gram41_right : Option (Grid 12) := box30493_4_gram41_rightRows.map Grid.ofRows
private theorem box30493_4_gram41_right_eq : splitChild? row30493Orientation.signs box30493_4_gram41_run0 0 0 3 5 (-105903434964755) true = box30493_4_gram41_right := by decide +kernel

private def box30493_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram41_left.bind (run row30493Orientation.signs 17 0xa194a1b3a982a38298329286b375b17591753175a2b39563b2638653a25382536352))).map Grid.toRows)
private def box30493_4_gram42_run0 : Option (Grid 12) := box30493_4_gram42_run0Rows.map Grid.ofRows
private theorem box30493_4_gram42_run0_eq : (box30493_4_gram41_left.bind (run row30493Orientation.signs 17 0xa194a1b3a982a38298329286b375b17591753175a2b39563b2638653a25382536352)) = box30493_4_gram42_run0 := by decide +kernel

private theorem box30493_4_gram42_run : box30493_4_gram41_left.bind (run row30493Orientation.signs 17 0xa194a1b3a982a38298329286b375b17591753175a2b39563b2638653a25382536352) = box30493_4_gram42_run0 :=
  box30493_4_gram42_run0_eq

def box30493_4_gram42 : Tree 12 := .close 17 0xa194a1b3a982a38298329286b375b17591753175a2b39563b2638653a25382536352
private theorem box30493_4_gram42_checked : box30493_4_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram42_run (by decide +kernel)

private def box30493_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram41_right.bind (run row30493Orientation.signs 16 0xa194a1b3a982a38298329286b375b1759175a2b39563b263a253825363527532))).map Grid.toRows)
private def box30493_4_gram43_run0 : Option (Grid 12) := box30493_4_gram43_run0Rows.map Grid.ofRows
private theorem box30493_4_gram43_run0_eq : (box30493_4_gram41_right.bind (run row30493Orientation.signs 16 0xa194a1b3a982a38298329286b375b1759175a2b39563b263a253825363527532)) = box30493_4_gram43_run0 := by decide +kernel

private theorem box30493_4_gram43_run : box30493_4_gram41_right.bind (run row30493Orientation.signs 16 0xa194a1b3a982a38298329286b375b1759175a2b39563b263a253825363527532) = box30493_4_gram43_run0 :=
  box30493_4_gram43_run0_eq

def box30493_4_gram43 : Tree 12 := .close 16 0xa194a1b3a982a38298329286b375b1759175a2b39563b263a253825363527532
private theorem box30493_4_gram43_checked : box30493_4_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram43_run (by decide +kernel)

def box30493_4_gram41 : Tree 12 := .split 17 0xa5b3a3b8b860712031202150b375b075807387538653635260529832753270325032 3 5 (-105903434964755) box30493_4_gram42 box30493_4_gram43
private theorem box30493_4_gram41_checked : box30493_4_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram41_run box30493_4_gram41_left_eq box30493_4_gram41_right_eq box30493_4_gram42_checked box30493_4_gram43_checked

private def box30493_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram40_right.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a382a3b1a581a251a5803180b16081baa194a2b3a1b3a0b3b1a3a083a982a382a061a6b0a185b075a194a5b3a2b3a083a982a3829832a5b792869175a7b3a2b3a38298329732a041a6809286a2b3a1b3a083b253a2539832a3b89286b3759832b860b5609286b175b075a5b3817398324031b56071203120a3b8b375b075b860b56081602150b0758073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_4_gram44_run0 : Option (Grid 12) := box30493_4_gram44_run0Rows.map Grid.ofRows
private theorem box30493_4_gram44_run0_eq : (box30493_4_gram40_right.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a382a3b1a581a251a5803180b16081baa194a2b3a1b3a0b3b1a3a083a982a382a061a6b0a185b075a194a5b3a2b3a083a982a3829832a5b792869175a7b3a2b3a38298329732a041a6809286a2b3a1b3a083b253a2539832a3b89286b3759832b860b5609286b175b075a5b3817398324031b56071203120a3b8b375b075b860b56081602150b0758073956387538653825363526052753270325032)) = box30493_4_gram44_run0 := by decide +kernel

private def box30493_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram44_run0.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a382a3b1a581a251a5803180b16081baa194a2b3a1b3a0b3b1a3a083a982a382a061a6b0a185b075a194a5b3a2b3a083a982a3829832a5b792869175a7b3a2b3a38298329732a041a6809286a2b3a1b3a083b253a2539832a3b89286))).map Grid.toRows)
private def box30493_4_gram44_run32 : Option (Grid 12) := box30493_4_gram44_run32Rows.map Grid.ofRows
private theorem box30493_4_gram44_run32_eq : (box30493_4_gram44_run0.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a382a3b1a581a251a5803180b16081baa194a2b3a1b3a0b3b1a3a083a982a382a061a6b0a185b075a194a5b3a2b3a083a982a3829832a5b792869175a7b3a2b3a38298329732a041a6809286a2b3a1b3a083b253a2539832a3b89286)) = box30493_4_gram44_run32 := by decide +kernel

private def box30493_4_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram44_run32.bind (run row30493Orientation.signs 18 0xa185a194a5b3a982a382a3b1a581a251a5803180b16081baa194a2b3a1b3a0b3b1a3a083))).map Grid.toRows)
private def box30493_4_gram44_run64 : Option (Grid 12) := box30493_4_gram44_run64Rows.map Grid.ofRows
private theorem box30493_4_gram44_run64_eq : (box30493_4_gram44_run32.bind (run row30493Orientation.signs 18 0xa185a194a5b3a982a382a3b1a581a251a5803180b16081baa194a2b3a1b3a0b3b1a3a083)) = box30493_4_gram44_run64 := by decide +kernel

private theorem box30493_4_gram44_run : box30493_4_gram40_right.bind (run row30493Orientation.signs 82 0xa185a194a5b3a982a382a3b1a581a251a5803180b16081baa194a2b3a1b3a0b3b1a3a083a982a382a061a6b0a185b075a194a5b3a2b3a083a982a3829832a5b792869175a7b3a2b3a38298329732a041a6809286a2b3a1b3a083b253a2539832a3b89286b3759832b860b5609286b175b075a5b3817398324031b56071203120a3b8b375b075b860b56081602150b0758073956387538653825363526052753270325032) = box30493_4_gram44_run64 :=
  run_from_eq row30493Orientation.signs 32 50 0xa185a194a5b3a982a382a3b1a581a251a5803180b16081baa194a2b3a1b3a0b3b1a3a083a982a382a061a6b0a185b075a194a5b3a2b3a083a982a3829832a5b792869175a7b3a2b3a38298329732a041a6809286a2b3a1b3a083b253a2539832a3b89286b3759832b860b5609286b175b075a5b3817398324031b56071203120a3b8b375b075b860b56081602150b0758073956387538653825363526052753270325032 box30493_4_gram44_run0_eq (run_from_eq row30493Orientation.signs 32 18 0xa185a194a5b3a982a382a3b1a581a251a5803180b16081baa194a2b3a1b3a0b3b1a3a083a982a382a061a6b0a185b075a194a5b3a2b3a083a982a3829832a5b792869175a7b3a2b3a38298329732a041a6809286a2b3a1b3a083b253a2539832a3b89286 box30493_4_gram44_run32_eq (box30493_4_gram44_run64_eq))

def box30493_4_gram44 : Tree 12 := .close 82 0xa185a194a5b3a982a382a3b1a581a251a5803180b16081baa194a2b3a1b3a0b3b1a3a083a982a382a061a6b0a185b075a194a5b3a2b3a083a982a3829832a5b792869175a7b3a2b3a38298329732a041a6809286a2b3a1b3a083b253a2539832a3b89286b3759832b860b5609286b175b075a5b3817398324031b56071203120a3b8b375b075b860b56081602150b0758073956387538653825363526052753270325032
private theorem box30493_4_gram44_checked : box30493_4_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram44_run (by decide +kernel)

def box30493_4_gram40 : Tree 12 := .split 0 0x0 2 3 (70704036950015) box30493_4_gram41 box30493_4_gram44
private theorem box30493_4_gram40_checked : box30493_4_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram40_run box30493_4_gram40_left_eq box30493_4_gram40_right_eq box30493_4_gram41_checked box30493_4_gram44_checked

private def box30493_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram39_right.bind (run row30493Orientation.signs 6 0xb8532150b375825375325032))).map Grid.toRows)
private def box30493_4_gram45_run0 : Option (Grid 12) := box30493_4_gram45_run0Rows.map Grid.ofRows
private theorem box30493_4_gram45_run0_eq : (box30493_4_gram39_right.bind (run row30493Orientation.signs 6 0xb8532150b375825375325032)) = box30493_4_gram45_run0 := by decide +kernel

private theorem box30493_4_gram45_run : box30493_4_gram39_right.bind (run row30493Orientation.signs 6 0xb8532150b375825375325032) = box30493_4_gram45_run0 :=
  box30493_4_gram45_run0_eq

private def box30493_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram45_run0 0 0 2 3 (70704036950015) false).map Grid.toRows)
private def box30493_4_gram45_left : Option (Grid 12) := box30493_4_gram45_leftRows.map Grid.ofRows
private theorem box30493_4_gram45_left_eq : splitChild? row30493Orientation.signs box30493_4_gram45_run0 0 0 2 3 (70704036950015) false = box30493_4_gram45_left := by decide +kernel

private def box30493_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram45_run0 0 0 2 3 (70704036950015) true).map Grid.toRows)
private def box30493_4_gram45_right : Option (Grid 12) := box30493_4_gram45_rightRows.map Grid.ofRows
private theorem box30493_4_gram45_right_eq : splitChild? row30493Orientation.signs box30493_4_gram45_run0 0 0 2 3 (70704036950015) true = box30493_4_gram45_right := by decide +kernel

private def box30493_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram45_left.bind (run row30493Orientation.signs 32 0x917591a4a194a1b3a982a3827120312092b6b1759175a2b3a283b95398537160765021507120a3b8b896b975b3759563b263865382536352605298329532753270325032))).map Grid.toRows)
private def box30493_4_gram46_run0 : Option (Grid 12) := box30493_4_gram46_run0Rows.map Grid.ofRows
private theorem box30493_4_gram46_run0_eq : (box30493_4_gram45_left.bind (run row30493Orientation.signs 32 0x917591a4a194a1b3a982a3827120312092b6b1759175a2b3a283b95398537160765021507120a3b8b896b975b3759563b263865382536352605298329532753270325032)) = box30493_4_gram46_run0 := by decide +kernel

private def box30493_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram46_run0.bind (run row30493Orientation.signs 2 0x917591a4))).map Grid.toRows)
private def box30493_4_gram46_run32 : Option (Grid 12) := box30493_4_gram46_run32Rows.map Grid.ofRows
private theorem box30493_4_gram46_run32_eq : (box30493_4_gram46_run0.bind (run row30493Orientation.signs 2 0x917591a4)) = box30493_4_gram46_run32 := by decide +kernel

private theorem box30493_4_gram46_run : box30493_4_gram45_left.bind (run row30493Orientation.signs 34 0x917591a4a194a1b3a982a3827120312092b6b1759175a2b3a283b95398537160765021507120a3b8b896b975b3759563b263865382536352605298329532753270325032) = box30493_4_gram46_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x917591a4a194a1b3a982a3827120312092b6b1759175a2b3a283b95398537160765021507120a3b8b896b975b3759563b263865382536352605298329532753270325032 box30493_4_gram46_run0_eq (box30493_4_gram46_run32_eq)

def box30493_4_gram46 : Tree 12 := .close 34 0x917591a4a194a1b3a982a3827120312092b6b1759175a2b3a283b95398537160765021507120a3b8b896b975b3759563b263865382536352605298329532753270325032
private theorem box30493_4_gram46_checked : box30493_4_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram46_run (by decide +kernel)

private def box30493_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram45_right.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3a982a382b17591756175a2b3a283973271203120a3b89286b8539853b2537632b860b160b375b0758073956387538653825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_4_gram47_run0 : Option (Grid 12) := box30493_4_gram47_run0Rows.map Grid.ofRows
private theorem box30493_4_gram47_run0_eq : (box30493_4_gram45_right.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3a982a382b17591756175a2b3a283973271203120a3b89286b8539853b2537632b860b160b375b0758073956387538653825321536352605298329532753270325032)) = box30493_4_gram47_run0 := by decide +kernel

private def box30493_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram47_run0.bind (run row30493Orientation.signs 6 0x31ba319691a4a194a1b3a982))).map Grid.toRows)
private def box30493_4_gram47_run32 : Option (Grid 12) := box30493_4_gram47_run32Rows.map Grid.ofRows
private theorem box30493_4_gram47_run32_eq : (box30493_4_gram47_run0.bind (run row30493Orientation.signs 6 0x31ba319691a4a194a1b3a982)) = box30493_4_gram47_run32 := by decide +kernel

private theorem box30493_4_gram47_run : box30493_4_gram45_right.bind (run row30493Orientation.signs 38 0x31ba319691a4a194a1b3a982a382b17591756175a2b3a283973271203120a3b89286b8539853b2537632b860b160b375b0758073956387538653825321536352605298329532753270325032) = box30493_4_gram47_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x31ba319691a4a194a1b3a982a382b17591756175a2b3a283973271203120a3b89286b8539853b2537632b860b160b375b0758073956387538653825321536352605298329532753270325032 box30493_4_gram47_run0_eq (box30493_4_gram47_run32_eq)

def box30493_4_gram47 : Tree 12 := .close 38 0x31ba319691a4a194a1b3a982a382b17591756175a2b3a283973271203120a3b89286b8539853b2537632b860b160b375b0758073956387538653825321536352605298329532753270325032
private theorem box30493_4_gram47_checked : box30493_4_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram47_run (by decide +kernel)

def box30493_4_gram45 : Tree 12 := .split 6 0xb8532150b375825375325032 2 3 (70704036950015) box30493_4_gram46 box30493_4_gram47
private theorem box30493_4_gram45_checked : box30493_4_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram45_run box30493_4_gram45_left_eq box30493_4_gram45_right_eq box30493_4_gram46_checked box30493_4_gram47_checked

def box30493_4_gram39 : Tree 12 := .split 1 0xb263 3 5 (-100036868628965) box30493_4_gram40 box30493_4_gram45
private theorem box30493_4_gram39_checked : box30493_4_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram39_run box30493_4_gram39_left_eq box30493_4_gram39_right_eq box30493_4_gram40_checked box30493_4_gram45_checked

private def box30493_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram38_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_4_gram48_run0 : Option (Grid 12) := box30493_4_gram48_run0Rows.map Grid.ofRows
private theorem box30493_4_gram48_run0_eq : (box30493_4_gram38_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_4_gram48_run0 := by decide +kernel

private theorem box30493_4_gram48_run : box30493_4_gram38_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_4_gram48_run0 :=
  box30493_4_gram48_run0_eq

private def box30493_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram48_run0 0 0 3 5 (-100036868628965) false).map Grid.toRows)
private def box30493_4_gram48_left : Option (Grid 12) := box30493_4_gram48_leftRows.map Grid.ofRows
private theorem box30493_4_gram48_left_eq : splitChild? row30493Orientation.signs box30493_4_gram48_run0 0 0 3 5 (-100036868628965) false = box30493_4_gram48_left := by decide +kernel

private def box30493_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram48_run0 0 0 3 5 (-100036868628965) true).map Grid.toRows)
private def box30493_4_gram48_right : Option (Grid 12) := box30493_4_gram48_rightRows.map Grid.ofRows
private theorem box30493_4_gram48_right_eq : splitChild? row30493Orientation.signs box30493_4_gram48_run0 0 0 3 5 (-100036868628965) true = box30493_4_gram48_right := by decide +kernel

private def box30493_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram48_left.bind (run row30493Orientation.signs 3 0x403131202153))).map Grid.toRows)
private def box30493_4_gram49_run0 : Option (Grid 12) := box30493_4_gram49_run0Rows.map Grid.ofRows
private theorem box30493_4_gram49_run0_eq : (box30493_4_gram48_left.bind (run row30493Orientation.signs 3 0x403131202153)) = box30493_4_gram49_run0 := by decide +kernel

private theorem box30493_4_gram49_run : box30493_4_gram48_left.bind (run row30493Orientation.signs 3 0x403131202153) = box30493_4_gram49_run0 :=
  box30493_4_gram49_run0_eq

private def box30493_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram49_run0 0 0 2 3 (82437169621594) false).map Grid.toRows)
private def box30493_4_gram49_left : Option (Grid 12) := box30493_4_gram49_leftRows.map Grid.ofRows
private theorem box30493_4_gram49_left_eq : splitChild? row30493Orientation.signs box30493_4_gram49_run0 0 0 2 3 (82437169621594) false = box30493_4_gram49_left := by decide +kernel

private def box30493_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram49_run0 0 0 2 3 (82437169621594) true).map Grid.toRows)
private def box30493_4_gram49_right : Option (Grid 12) := box30493_4_gram49_rightRows.map Grid.ofRows
private theorem box30493_4_gram49_right_eq : splitChild? row30493Orientation.signs box30493_4_gram49_run0 0 0 2 3 (82437169621594) true = box30493_4_gram49_right := by decide +kernel

private def box30493_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram49_left.bind (run row30493Orientation.signs 32 0x81a6a1866185a6b086b0b8a081bab0a8a086a185a5b3a063a382a061a6b0a2b3a083a653b253a253a041b160b230a3b8a185b375b075a5b3b860b560a3b8b375b175b0758173b860b560816086507120b075807387538653825363526052753270325032))).map Grid.toRows)
private def box30493_4_gram50_run0 : Option (Grid 12) := box30493_4_gram50_run0Rows.map Grid.ofRows
private theorem box30493_4_gram50_run0_eq : (box30493_4_gram49_left.bind (run row30493Orientation.signs 32 0x81a6a1866185a6b086b0b8a081bab0a8a086a185a5b3a063a382a061a6b0a2b3a083a653b253a253a041b160b230a3b8a185b375b075a5b3b860b560a3b8b375b175b0758173b860b560816086507120b075807387538653825363526052753270325032)) = box30493_4_gram50_run0 := by decide +kernel

private def box30493_4_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram50_run0.bind (run row30493Orientation.signs 18 0x81a6a1866185a6b086b0b8a081bab0a8a086a185a5b3a063a382a061a6b0a2b3a083a653))).map Grid.toRows)
private def box30493_4_gram50_run32 : Option (Grid 12) := box30493_4_gram50_run32Rows.map Grid.ofRows
private theorem box30493_4_gram50_run32_eq : (box30493_4_gram50_run0.bind (run row30493Orientation.signs 18 0x81a6a1866185a6b086b0b8a081bab0a8a086a185a5b3a063a382a061a6b0a2b3a083a653)) = box30493_4_gram50_run32 := by decide +kernel

private theorem box30493_4_gram50_run : box30493_4_gram49_left.bind (run row30493Orientation.signs 50 0x81a6a1866185a6b086b0b8a081bab0a8a086a185a5b3a063a382a061a6b0a2b3a083a653b253a253a041b160b230a3b8a185b375b075a5b3b860b560a3b8b375b175b0758173b860b560816086507120b075807387538653825363526052753270325032) = box30493_4_gram50_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x81a6a1866185a6b086b0b8a081bab0a8a086a185a5b3a063a382a061a6b0a2b3a083a653b253a253a041b160b230a3b8a185b375b075a5b3b860b560a3b8b375b175b0758173b860b560816086507120b075807387538653825363526052753270325032 box30493_4_gram50_run0_eq (box30493_4_gram50_run32_eq)

def box30493_4_gram50 : Tree 12 := .close 50 0x81a6a1866185a6b086b0b8a081bab0a8a086a185a5b3a063a382a061a6b0a2b3a083a653b253a253a041b160b230a3b8a185b375b075a5b3b860b560a3b8b375b175b0758173b860b560816086507120b075807387538653825363526052753270325032
private theorem box30493_4_gram50_checked : box30493_4_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram49_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram50_run (by decide +kernel)

private def box30493_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram49_right.bind (run row30493Orientation.signs 28 0x80baa086a061a6b0a083a041b075a1b3b560b160a3b8b375b175b0754031b860b560865071203120b0758073875321536052753270325032))).map Grid.toRows)
private def box30493_4_gram51_run0 : Option (Grid 12) := box30493_4_gram51_run0Rows.map Grid.ofRows
private theorem box30493_4_gram51_run0_eq : (box30493_4_gram49_right.bind (run row30493Orientation.signs 28 0x80baa086a061a6b0a083a041b075a1b3b560b160a3b8b375b175b0754031b860b560865071203120b0758073875321536052753270325032)) = box30493_4_gram51_run0 := by decide +kernel

private theorem box30493_4_gram51_run : box30493_4_gram49_right.bind (run row30493Orientation.signs 28 0x80baa086a061a6b0a083a041b075a1b3b560b160a3b8b375b175b0754031b860b560865071203120b0758073875321536052753270325032) = box30493_4_gram51_run0 :=
  box30493_4_gram51_run0_eq

def box30493_4_gram51 : Tree 12 := .close 28 0x80baa086a061a6b0a083a041b075a1b3b560b160a3b8b375b175b0754031b860b560865071203120b0758073875321536052753270325032
private theorem box30493_4_gram51_checked : box30493_4_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram51_run (by decide +kernel)

def box30493_4_gram49 : Tree 12 := .split 3 0x403131202153 2 3 (82437169621594) box30493_4_gram50 box30493_4_gram51
private theorem box30493_4_gram49_checked : box30493_4_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram48_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram49_run box30493_4_gram49_left_eq box30493_4_gram49_right_eq box30493_4_gram50_checked box30493_4_gram51_checked

private def box30493_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram48_right.bind (run row30493Orientation.signs 14 0xa5b3a3b8b85381602150b375807387538653b1536352605275325032))).map Grid.toRows)
private def box30493_4_gram52_run0 : Option (Grid 12) := box30493_4_gram52_run0Rows.map Grid.ofRows
private theorem box30493_4_gram52_run0_eq : (box30493_4_gram48_right.bind (run row30493Orientation.signs 14 0xa5b3a3b8b85381602150b375807387538653b1536352605275325032)) = box30493_4_gram52_run0 := by decide +kernel

private theorem box30493_4_gram52_run : box30493_4_gram48_right.bind (run row30493Orientation.signs 14 0xa5b3a3b8b85381602150b375807387538653b1536352605275325032) = box30493_4_gram52_run0 :=
  box30493_4_gram52_run0_eq

private def box30493_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram52_run0 0 0 2 3 (82437169621594) false).map Grid.toRows)
private def box30493_4_gram52_left : Option (Grid 12) := box30493_4_gram52_leftRows.map Grid.ofRows
private theorem box30493_4_gram52_left_eq : splitChild? row30493Orientation.signs box30493_4_gram52_run0 0 0 2 3 (82437169621594) false = box30493_4_gram52_left := by decide +kernel

private def box30493_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram52_run0 0 0 2 3 (82437169621594) true).map Grid.toRows)
private def box30493_4_gram52_right : Option (Grid 12) := box30493_4_gram52_rightRows.map Grid.ofRows
private theorem box30493_4_gram52_right_eq : splitChild? row30493Orientation.signs box30493_4_gram52_run0 0 0 2 3 (82437169621594) true = box30493_4_gram52_right := by decide +kernel

private def box30493_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram52_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a5b3a982a38281baa194a2b3a1b3a982a3828160b17591756175a2b3a283973271203120a3b892869853b2537632b8602150b375b075807395638653825363526052753270325032))).map Grid.toRows)
private def box30493_4_gram53_run0 : Option (Grid 12) := box30493_4_gram53_run0Rows.map Grid.ofRows
private theorem box30493_4_gram53_run0_eq : (box30493_4_gram52_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a5b3a982a38281baa194a2b3a1b3a982a3828160b17591756175a2b3a283973271203120a3b892869853b2537632b8602150b375b075807395638653825363526052753270325032)) = box30493_4_gram53_run0 := by decide +kernel

private def box30493_4_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram53_run0.bind (run row30493Orientation.signs 8 0x81bab1a8a185a194a5b3a982a38281ba))).map Grid.toRows)
private def box30493_4_gram53_run32 : Option (Grid 12) := box30493_4_gram53_run32Rows.map Grid.ofRows
private theorem box30493_4_gram53_run32_eq : (box30493_4_gram53_run0.bind (run row30493Orientation.signs 8 0x81bab1a8a185a194a5b3a982a38281ba)) = box30493_4_gram53_run32 := by decide +kernel

private theorem box30493_4_gram53_run : box30493_4_gram52_left.bind (run row30493Orientation.signs 40 0x81bab1a8a185a194a5b3a982a38281baa194a2b3a1b3a982a3828160b17591756175a2b3a283973271203120a3b892869853b2537632b8602150b375b075807395638653825363526052753270325032) = box30493_4_gram53_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x81bab1a8a185a194a5b3a982a38281baa194a2b3a1b3a982a3828160b17591756175a2b3a283973271203120a3b892869853b2537632b8602150b375b075807395638653825363526052753270325032 box30493_4_gram53_run0_eq (box30493_4_gram53_run32_eq)

def box30493_4_gram53 : Tree 12 := .close 40 0x81bab1a8a185a194a5b3a982a38281baa194a2b3a1b3a982a3828160b17591756175a2b3a283973271203120a3b892869853b2537632b8602150b375b075807395638653825363526052753270325032
private theorem box30493_4_gram53_checked : box30493_4_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram52_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram53_run (by decide +kernel)

private def box30493_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram52_right.bind (run row30493Orientation.signs 32 0x8653638286b0b8a0b86080bab0a8a061a6b0a076b075a761a061a6b0a680b860b560b075a1b3a083a0414031b56071203120a3b8b075a1b37632b860b560b160765021503120a3b8a185b375b0758073875386538253215363526052753270325032))).map Grid.toRows)
private def box30493_4_gram54_run0 : Option (Grid 12) := box30493_4_gram54_run0Rows.map Grid.ofRows
private theorem box30493_4_gram54_run0_eq : (box30493_4_gram52_right.bind (run row30493Orientation.signs 32 0x8653638286b0b8a0b86080bab0a8a061a6b0a076b075a761a061a6b0a680b860b560b075a1b3a083a0414031b56071203120a3b8b075a1b37632b860b560b160765021503120a3b8a185b375b0758073875386538253215363526052753270325032)) = box30493_4_gram54_run0 := by decide +kernel

private def box30493_4_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram54_run0.bind (run row30493Orientation.signs 17 0x8653638286b0b8a0b86080bab0a8a061a6b0a076b075a761a061a6b0a680b860b560))).map Grid.toRows)
private def box30493_4_gram54_run32 : Option (Grid 12) := box30493_4_gram54_run32Rows.map Grid.ofRows
private theorem box30493_4_gram54_run32_eq : (box30493_4_gram54_run0.bind (run row30493Orientation.signs 17 0x8653638286b0b8a0b86080bab0a8a061a6b0a076b075a761a061a6b0a680b860b560)) = box30493_4_gram54_run32 := by decide +kernel

private theorem box30493_4_gram54_run : box30493_4_gram52_right.bind (run row30493Orientation.signs 49 0x8653638286b0b8a0b86080bab0a8a061a6b0a076b075a761a061a6b0a680b860b560b075a1b3a083a0414031b56071203120a3b8b075a1b37632b860b560b160765021503120a3b8a185b375b0758073875386538253215363526052753270325032) = box30493_4_gram54_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0x8653638286b0b8a0b86080bab0a8a061a6b0a076b075a761a061a6b0a680b860b560b075a1b3a083a0414031b56071203120a3b8b075a1b37632b860b560b160765021503120a3b8a185b375b0758073875386538253215363526052753270325032 box30493_4_gram54_run0_eq (box30493_4_gram54_run32_eq)

def box30493_4_gram54 : Tree 12 := .close 49 0x8653638286b0b8a0b86080bab0a8a061a6b0a076b075a761a061a6b0a680b860b560b075a1b3a083a0414031b56071203120a3b8b075a1b37632b860b560b160765021503120a3b8a185b375b0758073875386538253215363526052753270325032
private theorem box30493_4_gram54_checked : box30493_4_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram54_run (by decide +kernel)

def box30493_4_gram52 : Tree 12 := .split 14 0xa5b3a3b8b85381602150b375807387538653b1536352605275325032 2 3 (82437169621594) box30493_4_gram53 box30493_4_gram54
private theorem box30493_4_gram52_checked : box30493_4_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram48_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram52_run box30493_4_gram52_left_eq box30493_4_gram52_right_eq box30493_4_gram53_checked box30493_4_gram54_checked

def box30493_4_gram48 : Tree 12 := .split 1 0x7032 3 5 (-100036868628965) box30493_4_gram49 box30493_4_gram52
private theorem box30493_4_gram48_checked : box30493_4_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram48_run box30493_4_gram48_left_eq box30493_4_gram48_right_eq box30493_4_gram49_checked box30493_4_gram52_checked

def box30493_4_gram38 : Tree 12 := .split 0 0x0 2 3 (76570603285805) box30493_4_gram39 box30493_4_gram48
private theorem box30493_4_gram38_checked : box30493_4_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram38_run box30493_4_gram38_left_eq box30493_4_gram38_right_eq box30493_4_gram39_checked box30493_4_gram48_checked

private theorem box30493_4_gram55_run : box30493_4_gram37_right.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram37_right :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram37_right

private def box30493_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram37_right 0 0 3 5 (-76570603285807) false).map Grid.toRows)
private def box30493_4_gram55_left : Option (Grid 12) := box30493_4_gram55_leftRows.map Grid.ofRows
private theorem box30493_4_gram55_left_eq : splitChild? row30493Orientation.signs box30493_4_gram37_right 0 0 3 5 (-76570603285807) false = box30493_4_gram55_left := by decide +kernel

private def box30493_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram37_right 0 0 3 5 (-76570603285807) true).map Grid.toRows)
private def box30493_4_gram55_right : Option (Grid 12) := box30493_4_gram55_rightRows.map Grid.ofRows
private theorem box30493_4_gram55_right_eq : splitChild? row30493Orientation.signs box30493_4_gram37_right 0 0 3 5 (-76570603285807) true = box30493_4_gram55_right := by decide +kernel

private theorem box30493_4_gram56_run : box30493_4_gram55_left.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram55_left :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram55_left

private def box30493_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram55_left 0 0 2 3 (76570603285805) false).map Grid.toRows)
private def box30493_4_gram56_left : Option (Grid 12) := box30493_4_gram56_leftRows.map Grid.ofRows
private theorem box30493_4_gram56_left_eq : splitChild? row30493Orientation.signs box30493_4_gram55_left 0 0 2 3 (76570603285805) false = box30493_4_gram56_left := by decide +kernel

private def box30493_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram55_left 0 0 2 3 (76570603285805) true).map Grid.toRows)
private def box30493_4_gram56_right : Option (Grid 12) := box30493_4_gram56_rightRows.map Grid.ofRows
private theorem box30493_4_gram56_right_eq : splitChild? row30493Orientation.signs box30493_4_gram55_left 0 0 2 3 (76570603285805) true = box30493_4_gram56_right := by decide +kernel

private def box30493_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram56_left.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a982a382a185a5b3a2b3a3828160b17591756175a2b371203120a3b8a2b792b6a7b3b953b8539853b253b86071602150b375b07576838073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_4_gram57_run0 : Option (Grid 12) := box30493_4_gram57_run0Rows.map Grid.ofRows
private theorem box30493_4_gram57_run0_eq : (box30493_4_gram56_left.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a982a382a185a5b3a2b3a3828160b17591756175a2b371203120a3b8a2b792b6a7b3b953b8539853b253b86071602150b375b07576838073956387538653825363526052753270325032)) = box30493_4_gram57_run0 := by decide +kernel

private def box30493_4_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram57_run0.bind (run row30493Orientation.signs 9 0x31ba319691a4a194a982a382a185a5b3a2b3))).map Grid.toRows)
private def box30493_4_gram57_run32 : Option (Grid 12) := box30493_4_gram57_run32Rows.map Grid.ofRows
private theorem box30493_4_gram57_run32_eq : (box30493_4_gram57_run0.bind (run row30493Orientation.signs 9 0x31ba319691a4a194a982a382a185a5b3a2b3)) = box30493_4_gram57_run32 := by decide +kernel

private theorem box30493_4_gram57_run : box30493_4_gram56_left.bind (run row30493Orientation.signs 41 0x31ba319691a4a194a982a382a185a5b3a2b3a3828160b17591756175a2b371203120a3b8a2b792b6a7b3b953b8539853b253b86071602150b375b07576838073956387538653825363526052753270325032) = box30493_4_gram57_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x31ba319691a4a194a982a382a185a5b3a2b3a3828160b17591756175a2b371203120a3b8a2b792b6a7b3b953b8539853b253b86071602150b375b07576838073956387538653825363526052753270325032 box30493_4_gram57_run0_eq (box30493_4_gram57_run32_eq)

def box30493_4_gram57 : Tree 12 := .close 41 0x31ba319691a4a194a982a382a185a5b3a2b3a3828160b17591756175a2b371203120a3b8a2b792b6a7b3b953b8539853b253b86071602150b375b07576838073956387538653825363526052753270325032
private theorem box30493_4_gram57_checked : box30493_4_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram56_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram57_run (by decide +kernel)

private def box30493_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram56_right.bind (run row30493Orientation.signs 24 0xa2b7a185a7b3a5b38120a3b8b853b2534051b86081602150b375b0758073875386538253635260529532753270325032))).map Grid.toRows)
private def box30493_4_gram58_run0 : Option (Grid 12) := box30493_4_gram58_run0Rows.map Grid.ofRows
private theorem box30493_4_gram58_run0_eq : (box30493_4_gram56_right.bind (run row30493Orientation.signs 24 0xa2b7a185a7b3a5b38120a3b8b853b2534051b86081602150b375b0758073875386538253635260529532753270325032)) = box30493_4_gram58_run0 := by decide +kernel

private theorem box30493_4_gram58_run : box30493_4_gram56_right.bind (run row30493Orientation.signs 24 0xa2b7a185a7b3a5b38120a3b8b853b2534051b86081602150b375b0758073875386538253635260529532753270325032) = box30493_4_gram58_run0 :=
  box30493_4_gram58_run0_eq

private def box30493_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram58_run0 0 0 2 3 (82437169621594) false).map Grid.toRows)
private def box30493_4_gram58_left : Option (Grid 12) := box30493_4_gram58_leftRows.map Grid.ofRows
private theorem box30493_4_gram58_left_eq : splitChild? row30493Orientation.signs box30493_4_gram58_run0 0 0 2 3 (82437169621594) false = box30493_4_gram58_left := by decide +kernel

private def box30493_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram58_run0 0 0 2 3 (82437169621594) true).map Grid.toRows)
private def box30493_4_gram58_right : Option (Grid 12) := box30493_4_gram58_rightRows.map Grid.ofRows
private theorem box30493_4_gram58_right_eq : splitChild? row30493Orientation.signs box30493_4_gram58_run0 0 0 2 3 (82437169621594) true = box30493_4_gram58_right := by decide +kernel

private def box30493_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram58_left.bind (run row30493Orientation.signs 32 0xb1a8a185b175a194a5b3a982a382b86081608120712092b691756175a2b38073b953b85398539753b253a382983287327632716021507120b375b075a2b376839563875386537653b2538253215363526052753270325032))).map Grid.toRows)
private def box30493_4_gram59_run0 : Option (Grid 12) := box30493_4_gram59_run0Rows.map Grid.ofRows
private theorem box30493_4_gram59_run0_eq : (box30493_4_gram58_left.bind (run row30493Orientation.signs 32 0xb1a8a185b175a194a5b3a982a382b86081608120712092b691756175a2b38073b953b85398539753b253a382983287327632716021507120b375b075a2b376839563875386537653b2538253215363526052753270325032)) = box30493_4_gram59_run0 := by decide +kernel

private def box30493_4_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram59_run0.bind (run row30493Orientation.signs 12 0xb1a8a185b175a194a5b3a982a382b86081608120712092b6))).map Grid.toRows)
private def box30493_4_gram59_run32 : Option (Grid 12) := box30493_4_gram59_run32Rows.map Grid.ofRows
private theorem box30493_4_gram59_run32_eq : (box30493_4_gram59_run0.bind (run row30493Orientation.signs 12 0xb1a8a185b175a194a5b3a982a382b86081608120712092b6)) = box30493_4_gram59_run32 := by decide +kernel

private theorem box30493_4_gram59_run : box30493_4_gram58_left.bind (run row30493Orientation.signs 44 0xb1a8a185b175a194a5b3a982a382b86081608120712092b691756175a2b38073b953b85398539753b253a382983287327632716021507120b375b075a2b376839563875386537653b2538253215363526052753270325032) = box30493_4_gram59_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0xb1a8a185b175a194a5b3a982a382b86081608120712092b691756175a2b38073b953b85398539753b253a382983287327632716021507120b375b075a2b376839563875386537653b2538253215363526052753270325032 box30493_4_gram59_run0_eq (box30493_4_gram59_run32_eq)

def box30493_4_gram59 : Tree 12 := .close 44 0xb1a8a185b175a194a5b3a982a382b86081608120712092b691756175a2b38073b953b85398539753b253a382983287327632716021507120b375b075a2b376839563875386537653b2538253215363526052753270325032
private theorem box30493_4_gram59_checked : box30493_4_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram58_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram59_run (by decide +kernel)

private def box30493_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram58_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382a280b194a2b3a0b3a382a061a6b0b496a076b17591756175a7b3a6b3a2b3a061a0414031a6b0712031206410a3b89286a18561759783a0838073b953b8539853873276324051a0414031a680b86081607160215071203120a3b8b375b07580739563875386537653b253825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_4_gram60_run0 : Option (Grid 12) := box30493_4_gram60_run0Rows.map Grid.ofRows
private theorem box30493_4_gram60_run0_eq : (box30493_4_gram58_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382a280b194a2b3a0b3a382a061a6b0b496a076b17591756175a7b3a6b3a2b3a061a0414031a6b0712031206410a3b89286a18561759783a0838073b953b8539853873276324051a0414031a680b86081607160215071203120a3b8b375b07580739563875386537653b253825321536352605298329532753270325032)) = box30493_4_gram60_run0 := by decide +kernel

private def box30493_4_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram60_run0.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382a280b194a2b3a0b3a382a061a6b0b496a076b17591756175a7b3a6b3a2b3a061a0414031a6b0712031206410a3b89286a18561759783a0838073b953))).map Grid.toRows)
private def box30493_4_gram60_run32 : Option (Grid 12) := box30493_4_gram60_run32Rows.map Grid.ofRows
private theorem box30493_4_gram60_run32_eq : (box30493_4_gram60_run0.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382a280b194a2b3a0b3a382a061a6b0b496a076b17591756175a7b3a6b3a2b3a061a0414031a6b0712031206410a3b89286a18561759783a0838073b953)) = box30493_4_gram60_run32 := by decide +kernel

private def box30493_4_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram60_run32.bind (run row30493Orientation.signs 2 0xa194a1b3))).map Grid.toRows)
private def box30493_4_gram60_run64 : Option (Grid 12) := box30493_4_gram60_run64Rows.map Grid.ofRows
private theorem box30493_4_gram60_run64_eq : (box30493_4_gram60_run32.bind (run row30493Orientation.signs 2 0xa194a1b3)) = box30493_4_gram60_run64 := by decide +kernel

private theorem box30493_4_gram60_run : box30493_4_gram58_right.bind (run row30493Orientation.signs 66 0xa194a1b3a982a382a280b194a2b3a0b3a382a061a6b0b496a076b17591756175a7b3a6b3a2b3a061a0414031a6b0712031206410a3b89286a18561759783a0838073b953b8539853873276324051a0414031a680b86081607160215071203120a3b8b375b07580739563875386537653b253825321536352605298329532753270325032) = box30493_4_gram60_run64 :=
  run_from_eq row30493Orientation.signs 32 34 0xa194a1b3a982a382a280b194a2b3a0b3a382a061a6b0b496a076b17591756175a7b3a6b3a2b3a061a0414031a6b0712031206410a3b89286a18561759783a0838073b953b8539853873276324051a0414031a680b86081607160215071203120a3b8b375b07580739563875386537653b253825321536352605298329532753270325032 box30493_4_gram60_run0_eq (run_from_eq row30493Orientation.signs 32 2 0xa194a1b3a982a382a280b194a2b3a0b3a382a061a6b0b496a076b17591756175a7b3a6b3a2b3a061a0414031a6b0712031206410a3b89286a18561759783a0838073b953 box30493_4_gram60_run32_eq (box30493_4_gram60_run64_eq))

def box30493_4_gram60 : Tree 12 := .close 66 0xa194a1b3a982a382a280b194a2b3a0b3a382a061a6b0b496a076b17591756175a7b3a6b3a2b3a061a0414031a6b0712031206410a3b89286a18561759783a0838073b953b8539853873276324051a0414031a680b86081607160215071203120a3b8b375b07580739563875386537653b253825321536352605298329532753270325032
private theorem box30493_4_gram60_checked : box30493_4_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram58_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram60_run (by decide +kernel)

def box30493_4_gram58 : Tree 12 := .split 24 0xa2b7a185a7b3a5b38120a3b8b853b2534051b86081602150b375b0758073875386538253635260529532753270325032 2 3 (82437169621594) box30493_4_gram59 box30493_4_gram60
private theorem box30493_4_gram58_checked : box30493_4_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram56_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram58_run box30493_4_gram58_left_eq box30493_4_gram58_right_eq box30493_4_gram59_checked box30493_4_gram60_checked

def box30493_4_gram56 : Tree 12 := .split 0 0x0 2 3 (76570603285805) box30493_4_gram57 box30493_4_gram58
private theorem box30493_4_gram56_checked : box30493_4_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram55_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram56_run box30493_4_gram56_left_eq box30493_4_gram56_right_eq box30493_4_gram57_checked box30493_4_gram58_checked

private def box30493_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram55_right.bind (run row30493Orientation.signs 7 0xa2b7a7b3a3b8b853b253b3757532))).map Grid.toRows)
private def box30493_4_gram61_run0 : Option (Grid 12) := box30493_4_gram61_run0Rows.map Grid.ofRows
private theorem box30493_4_gram61_run0_eq : (box30493_4_gram55_right.bind (run row30493Orientation.signs 7 0xa2b7a7b3a3b8b853b253b3757532)) = box30493_4_gram61_run0 := by decide +kernel

private theorem box30493_4_gram61_run : box30493_4_gram55_right.bind (run row30493Orientation.signs 7 0xa2b7a7b3a3b8b853b253b3757532) = box30493_4_gram61_run0 :=
  box30493_4_gram61_run0_eq

private def box30493_4_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram61_run0 0 0 2 3 (76570603285805) false).map Grid.toRows)
private def box30493_4_gram61_left : Option (Grid 12) := box30493_4_gram61_leftRows.map Grid.ofRows
private theorem box30493_4_gram61_left_eq : splitChild? row30493Orientation.signs box30493_4_gram61_run0 0 0 2 3 (76570603285805) false = box30493_4_gram61_left := by decide +kernel

private def box30493_4_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram61_run0 0 0 2 3 (76570603285805) true).map Grid.toRows)
private def box30493_4_gram61_right : Option (Grid 12) := box30493_4_gram61_rightRows.map Grid.ofRows
private theorem box30493_4_gram61_right_eq : splitChild? row30493Orientation.signs box30493_4_gram61_run0 0 0 2 3 (76570603285805) true = box30493_4_gram61_right := by decide +kernel

private def box30493_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram61_left.bind (run row30493Orientation.signs 32 0x31ba3196617591a4a194a1b3a982a382983292b6b1759175a2b3b9539753b253a38295327120312092b6a2b3b563b953b160716021602150a3b8b89676b5b975b37576839563b06387538653b253825363526052753270325032))).map Grid.toRows)
private def box30493_4_gram62_run0 : Option (Grid 12) := box30493_4_gram62_run0Rows.map Grid.ofRows
private theorem box30493_4_gram62_run0_eq : (box30493_4_gram61_left.bind (run row30493Orientation.signs 32 0x31ba3196617591a4a194a1b3a982a382983292b6b1759175a2b3b9539753b253a38295327120312092b6a2b3b563b953b160716021602150a3b8b89676b5b975b37576839563b06387538653b253825363526052753270325032)) = box30493_4_gram62_run0 := by decide +kernel

private def box30493_4_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram62_run0.bind (run row30493Orientation.signs 13 0x31ba3196617591a4a194a1b3a982a382983292b6b1759175a2b3))).map Grid.toRows)
private def box30493_4_gram62_run32 : Option (Grid 12) := box30493_4_gram62_run32Rows.map Grid.ofRows
private theorem box30493_4_gram62_run32_eq : (box30493_4_gram62_run0.bind (run row30493Orientation.signs 13 0x31ba3196617591a4a194a1b3a982a382983292b6b1759175a2b3)) = box30493_4_gram62_run32 := by decide +kernel

private theorem box30493_4_gram62_run : box30493_4_gram61_left.bind (run row30493Orientation.signs 45 0x31ba3196617591a4a194a1b3a982a382983292b6b1759175a2b3b9539753b253a38295327120312092b6a2b3b563b953b160716021602150a3b8b89676b5b975b37576839563b06387538653b253825363526052753270325032) = box30493_4_gram62_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0x31ba3196617591a4a194a1b3a982a382983292b6b1759175a2b3b9539753b253a38295327120312092b6a2b3b563b953b160716021602150a3b8b89676b5b975b37576839563b06387538653b253825363526052753270325032 box30493_4_gram62_run0_eq (box30493_4_gram62_run32_eq)

def box30493_4_gram62 : Tree 12 := .close 45 0x31ba3196617591a4a194a1b3a982a382983292b6b1759175a2b3b9539753b253a38295327120312092b6a2b3b563b953b160716021602150a3b8b89676b5b975b37576839563b06387538653b253825363526052753270325032
private theorem box30493_4_gram62_checked : box30493_4_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram61_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram62_run (by decide +kernel)

private def box30493_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram61_right.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b38160a3b8b853b253b072b86071603160b375768380739563875386537653b2538253b0726352605298327532703250323120))).map Grid.toRows)
private def box30493_4_gram63_run0 : Option (Grid 12) := box30493_4_gram63_run0Rows.map Grid.ofRows
private theorem box30493_4_gram63_run0_eq : (box30493_4_gram61_right.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b38160a3b8b853b253b072b86071603160b375768380739563875386537653b2538253b0726352605298327532703250323120)) = box30493_4_gram63_run0 := by decide +kernel

private def box30493_4_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram63_run0.bind (run row30493Orientation.signs 10 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382))).map Grid.toRows)
private def box30493_4_gram63_run32 : Option (Grid 12) := box30493_4_gram63_run32Rows.map Grid.ofRows
private theorem box30493_4_gram63_run32_eq : (box30493_4_gram63_run0.bind (run row30493Orientation.signs 10 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382)) = box30493_4_gram63_run32 := by decide +kernel

private theorem box30493_4_gram63_run : box30493_4_gram61_right.bind (run row30493Orientation.signs 42 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b38160a3b8b853b253b072b86071603160b375768380739563875386537653b2538253b0726352605298327532703250323120) = box30493_4_gram63_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b38160a3b8b853b253b072b86071603160b375768380739563875386537653b2538253b0726352605298327532703250323120 box30493_4_gram63_run0_eq (box30493_4_gram63_run32_eq)

private def box30493_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram63_run32 0 0 3 5 (-70704036950017) false).map Grid.toRows)
private def box30493_4_gram63_left : Option (Grid 12) := box30493_4_gram63_leftRows.map Grid.ofRows
private theorem box30493_4_gram63_left_eq : splitChild? row30493Orientation.signs box30493_4_gram63_run32 0 0 3 5 (-70704036950017) false = box30493_4_gram63_left := by decide +kernel

private def box30493_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram63_run32 0 0 3 5 (-70704036950017) true).map Grid.toRows)
private def box30493_4_gram63_right : Option (Grid 12) := box30493_4_gram63_rightRows.map Grid.ofRows
private theorem box30493_4_gram63_right_eq : splitChild? row30493Orientation.signs box30493_4_gram63_run32 0 0 3 5 (-70704036950017) true = box30493_4_gram63_right := by decide +kernel

private def box30493_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram63_left.bind (run row30493Orientation.signs 24 0x81bab1a8a185b175a194a5b3a98281608120a3b892b6b896917580739563b953b8539853975387538653825321536352))).map Grid.toRows)
private def box30493_4_gram64_run0 : Option (Grid 12) := box30493_4_gram64_run0Rows.map Grid.ofRows
private theorem box30493_4_gram64_run0_eq : (box30493_4_gram63_left.bind (run row30493Orientation.signs 24 0x81bab1a8a185b175a194a5b3a98281608120a3b892b6b896917580739563b953b8539853975387538653825321536352)) = box30493_4_gram64_run0 := by decide +kernel

private theorem box30493_4_gram64_run : box30493_4_gram63_left.bind (run row30493Orientation.signs 24 0x81bab1a8a185b175a194a5b3a98281608120a3b892b6b896917580739563b953b8539853975387538653825321536352) = box30493_4_gram64_run0 :=
  box30493_4_gram64_run0_eq

def box30493_4_gram64 : Tree 12 := .close 24 0x81bab1a8a185b175a194a5b3a98281608120a3b892b6b896917580739563b953b8539853975387538653825321536352
private theorem box30493_4_gram64_checked : box30493_4_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram63_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram64_run (by decide +kernel)

private def box30493_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram63_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3b853a982b860816071608120a3b892b6b8966185b3759175a2b376838073b5639563b953b85398539753875386537653b25382532153a3826352605275325032))).map Grid.toRows)
private def box30493_4_gram65_run0 : Option (Grid 12) := box30493_4_gram65_run0Rows.map Grid.ofRows
private theorem box30493_4_gram65_run0_eq : (box30493_4_gram63_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3b853a982b860816071608120a3b892b6b8966185b3759175a2b376838073b5639563b953b85398539753875386537653b25382532153a3826352605275325032)) = box30493_4_gram65_run0 := by decide +kernel

private def box30493_4_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram65_run0.bind (run row30493Orientation.signs 6 0x81bab1a8a185b175a194a5b3))).map Grid.toRows)
private def box30493_4_gram65_run32 : Option (Grid 12) := box30493_4_gram65_run32Rows.map Grid.ofRows
private theorem box30493_4_gram65_run32_eq : (box30493_4_gram65_run0.bind (run row30493Orientation.signs 6 0x81bab1a8a185b175a194a5b3)) = box30493_4_gram65_run32 := by decide +kernel

private theorem box30493_4_gram65_run : box30493_4_gram63_right.bind (run row30493Orientation.signs 38 0x81bab1a8a185b175a194a5b3b853a982b860816071608120a3b892b6b8966185b3759175a2b376838073b5639563b953b85398539753875386537653b25382532153a3826352605275325032) = box30493_4_gram65_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x81bab1a8a185b175a194a5b3b853a982b860816071608120a3b892b6b8966185b3759175a2b376838073b5639563b953b85398539753875386537653b25382532153a3826352605275325032 box30493_4_gram65_run0_eq (box30493_4_gram65_run32_eq)

def box30493_4_gram65 : Tree 12 := .close 38 0x81bab1a8a185b175a194a5b3b853a982b860816071608120a3b892b6b8966185b3759175a2b376838073b5639563b953b85398539753875386537653b25382532153a3826352605275325032
private theorem box30493_4_gram65_checked : box30493_4_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram63_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram65_run (by decide +kernel)

def box30493_4_gram63 : Tree 12 := .split 42 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b38160a3b8b853b253b072b86071603160b375768380739563875386537653b2538253b0726352605298327532703250323120 3 5 (-70704036950017) box30493_4_gram64 box30493_4_gram65
private theorem box30493_4_gram63_checked : box30493_4_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram61_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram63_run box30493_4_gram63_left_eq box30493_4_gram63_right_eq box30493_4_gram64_checked box30493_4_gram65_checked

def box30493_4_gram61 : Tree 12 := .split 7 0xa2b7a7b3a3b8b853b253b3757532 2 3 (76570603285805) box30493_4_gram62 box30493_4_gram63
private theorem box30493_4_gram61_checked : box30493_4_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram55_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram61_run box30493_4_gram61_left_eq box30493_4_gram61_right_eq box30493_4_gram62_checked box30493_4_gram63_checked

def box30493_4_gram55 : Tree 12 := .split 0 0x0 3 5 (-76570603285807) box30493_4_gram56 box30493_4_gram61
private theorem box30493_4_gram55_checked : box30493_4_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram55_run box30493_4_gram55_left_eq box30493_4_gram55_right_eq box30493_4_gram56_checked box30493_4_gram61_checked

def box30493_4_gram37 : Tree 12 := .split 2 0x87929832 3 5 (-88303735957386) box30493_4_gram38 box30493_4_gram55
theorem box30493_4_gram37_checked : box30493_4_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram37_run box30493_4_gram37_left_eq box30493_4_gram37_right_eq box30493_4_gram38_checked box30493_4_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
