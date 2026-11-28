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
private def box30493_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram119_left.bind (run row30493Orientation.signs 3 0x983287208253))).map Grid.toRows)
private def box30493_14_gram120_run0 : Option (Grid 12) := box30493_14_gram120_run0Rows.map Grid.ofRows
private theorem box30493_14_gram120_run0_eq : (box30493_14_gram119_left.bind (run row30493Orientation.signs 3 0x983287208253)) = box30493_14_gram120_run0 := by decide +kernel

private theorem box30493_14_gram120_run : box30493_14_gram119_left.bind (run row30493Orientation.signs 3 0x983287208253) = box30493_14_gram120_run0 :=
  box30493_14_gram120_run0_eq

private def box30493_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram120_run0 0 0 3 5 (-90842788956266) false).map Grid.toRows)
private def box30493_14_gram120_left : Option (Grid 12) := box30493_14_gram120_leftRows.map Grid.ofRows
private theorem box30493_14_gram120_left_eq : splitChild? row30493Orientation.signs box30493_14_gram120_run0 0 0 3 5 (-90842788956266) false = box30493_14_gram120_left := by decide +kernel

private def box30493_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram120_run0 0 0 3 5 (-90842788956266) true).map Grid.toRows)
private def box30493_14_gram120_right : Option (Grid 12) := box30493_14_gram120_rightRows.map Grid.ofRows
private theorem box30493_14_gram120_right_eq : splitChild? row30493Orientation.signs box30493_14_gram120_run0 0 0 3 5 (-90842788956266) true = box30493_14_gram120_right := by decide +kernel

private def box30493_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram120_left.bind (run row30493Orientation.signs 1 0x9532))).map Grid.toRows)
private def box30493_14_gram121_run0 : Option (Grid 12) := box30493_14_gram121_run0Rows.map Grid.ofRows
private theorem box30493_14_gram121_run0_eq : (box30493_14_gram120_left.bind (run row30493Orientation.signs 1 0x9532)) = box30493_14_gram121_run0 := by decide +kernel

private theorem box30493_14_gram121_run : box30493_14_gram120_left.bind (run row30493Orientation.signs 1 0x9532) = box30493_14_gram121_run0 :=
  box30493_14_gram121_run0_eq

private def box30493_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram121_run0 0 0 2 3 (88271988336627) false).map Grid.toRows)
private def box30493_14_gram121_left : Option (Grid 12) := box30493_14_gram121_leftRows.map Grid.ofRows
private theorem box30493_14_gram121_left_eq : splitChild? row30493Orientation.signs box30493_14_gram121_run0 0 0 2 3 (88271988336627) false = box30493_14_gram121_left := by decide +kernel

private def box30493_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram121_run0 0 0 2 3 (88271988336627) true).map Grid.toRows)
private def box30493_14_gram121_right : Option (Grid 12) := box30493_14_gram121_rightRows.map Grid.ofRows
private theorem box30493_14_gram121_right_eq : splitChild? row30493Orientation.signs box30493_14_gram121_run0 0 0 2 3 (88271988336627) true = box30493_14_gram121_right := by decide +kernel

private def box30493_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram121_left.bind (run row30493Orientation.signs 32 0xa3b8b375b175b075a1b3b860b560a3b8b375b175b075b860b560b07554714031b560b075745343924231a08343924231a680b56071203120a3b874989286b375b075985343924231b860b5602150312054979286b0759783807398639563a263875386538253215363526052753270325032))).map Grid.toRows)
private def box30493_14_gram122_run0 : Option (Grid 12) := box30493_14_gram122_run0Rows.map Grid.ofRows
private theorem box30493_14_gram122_run0_eq : (box30493_14_gram121_left.bind (run row30493Orientation.signs 32 0xa3b8b375b175b075a1b3b860b560a3b8b375b175b075b860b560b07554714031b560b075745343924231a08343924231a680b56071203120a3b874989286b375b075985343924231b860b5602150312054979286b0759783807398639563a263875386538253215363526052753270325032)) = box30493_14_gram122_run0 := by decide +kernel

private def box30493_14_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram122_run0.bind (run row30493Orientation.signs 25 0xa3b8b375b175b075a1b3b860b560a3b8b375b175b075b860b560b07554714031b560b075745343924231a08343924231a680))).map Grid.toRows)
private def box30493_14_gram122_run32 : Option (Grid 12) := box30493_14_gram122_run32Rows.map Grid.ofRows
private theorem box30493_14_gram122_run32_eq : (box30493_14_gram122_run0.bind (run row30493Orientation.signs 25 0xa3b8b375b175b075a1b3b860b560a3b8b375b175b075b860b560b07554714031b560b075745343924231a08343924231a680)) = box30493_14_gram122_run32 := by decide +kernel

private theorem box30493_14_gram122_run : box30493_14_gram121_left.bind (run row30493Orientation.signs 57 0xa3b8b375b175b075a1b3b860b560a3b8b375b175b075b860b560b07554714031b560b075745343924231a08343924231a680b56071203120a3b874989286b375b075985343924231b860b5602150312054979286b0759783807398639563a263875386538253215363526052753270325032) = box30493_14_gram122_run32 :=
  run_from_eq row30493Orientation.signs 32 25 0xa3b8b375b175b075a1b3b860b560a3b8b375b175b075b860b560b07554714031b560b075745343924231a08343924231a680b56071203120a3b874989286b375b075985343924231b860b5602150312054979286b0759783807398639563a263875386538253215363526052753270325032 box30493_14_gram122_run0_eq (box30493_14_gram122_run32_eq)

private def box30493_14_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram122_run32 0 0 3 5 (-93663899260700) false).map Grid.toRows)
private def box30493_14_gram122_left : Option (Grid 12) := box30493_14_gram122_leftRows.map Grid.ofRows
private theorem box30493_14_gram122_left_eq : splitChild? row30493Orientation.signs box30493_14_gram122_run32 0 0 3 5 (-93663899260700) false = box30493_14_gram122_left := by decide +kernel

private def box30493_14_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram122_run32 0 0 3 5 (-93663899260700) true).map Grid.toRows)
private def box30493_14_gram122_right : Option (Grid 12) := box30493_14_gram122_rightRows.map Grid.ofRows
private theorem box30493_14_gram122_right_eq : splitChild? row30493Orientation.signs box30493_14_gram122_run32 0 0 3 5 (-93663899260700) true = box30493_14_gram122_right := by decide +kernel

private def box30493_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram122_left.bind (run row30493Orientation.signs 32 0x81bab175a194a982a280b860b560a286b075a051a6b0a580a0b8a5b7a751a051a580b860b560a1859175b075a5b3b5607120a7b8a3b89286b375b0759853a382a0414031a280b860b5608160615021503120a0b8b075978381738073956387538653825321536352605275325032a041))).map Grid.toRows)
private def box30493_14_gram123_run0 : Option (Grid 12) := box30493_14_gram123_run0Rows.map Grid.ofRows
private theorem box30493_14_gram123_run0_eq : (box30493_14_gram122_left.bind (run row30493Orientation.signs 32 0x81bab175a194a982a280b860b560a286b075a051a6b0a580a0b8a5b7a751a051a580b860b560a1859175b075a5b3b5607120a7b8a3b89286b375b0759853a382a0414031a280b860b5608160615021503120a0b8b075978381738073956387538653825321536352605275325032a041)) = box30493_14_gram123_run0 := by decide +kernel

private def box30493_14_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram123_run0.bind (run row30493Orientation.signs 24 0x81bab175a194a982a280b860b560a286b075a051a6b0a580a0b8a5b7a751a051a580b860b560a1859175b075a5b3b560))).map Grid.toRows)
private def box30493_14_gram123_run32 : Option (Grid 12) := box30493_14_gram123_run32Rows.map Grid.ofRows
private theorem box30493_14_gram123_run32_eq : (box30493_14_gram123_run0.bind (run row30493Orientation.signs 24 0x81bab175a194a982a280b860b560a286b075a051a6b0a580a0b8a5b7a751a051a580b860b560a1859175b075a5b3b560)) = box30493_14_gram123_run32 := by decide +kernel

private theorem box30493_14_gram123_run : box30493_14_gram122_left.bind (run row30493Orientation.signs 56 0x81bab175a194a982a280b860b560a286b075a051a6b0a580a0b8a5b7a751a051a580b860b560a1859175b075a5b3b5607120a7b8a3b89286b375b0759853a382a0414031a280b860b5608160615021503120a0b8b075978381738073956387538653825321536352605275325032a041) = box30493_14_gram123_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0x81bab175a194a982a280b860b560a286b075a051a6b0a580a0b8a5b7a751a051a580b860b560a1859175b075a5b3b5607120a7b8a3b89286b375b0759853a382a0414031a280b860b5608160615021503120a0b8b075978381738073956387538653825321536352605275325032a041 box30493_14_gram123_run0_eq (box30493_14_gram123_run32_eq)

def box30493_14_gram123 : Tree 12 := .close 56 0x81bab175a194a982a280b860b560a286b075a051a6b0a580a0b8a5b7a751a051a580b860b560a1859175b075a5b3b5607120a7b8a3b89286b375b0759853a382a0414031a280b860b5608160615021503120a0b8b075978381738073956387538653825321536352605275325032a041
private theorem box30493_14_gram123_checked : box30493_14_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram122_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram123_run (by decide +kernel)

private def box30493_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram122_right.bind (run row30493Orientation.signs 32 0x861081bab175b1a4a194a982a280b860b560a0b891756175b0758173a0414031b860b560a1607120312043baa3b8a0b89286b475b3756175b075a6b3985374534392a38274915471a04142314031a6b0a280b860b56074506150215071203120a3b8a0b89286b3759175b075a1b397837683807395639853875386537453825321536352605275325032a041b560))).map Grid.toRows)
private def box30493_14_gram124_run0 : Option (Grid 12) := box30493_14_gram124_run0Rows.map Grid.ofRows
private theorem box30493_14_gram124_run0_eq : (box30493_14_gram122_right.bind (run row30493Orientation.signs 32 0x861081bab175b1a4a194a982a280b860b560a0b891756175b0758173a0414031b860b560a1607120312043baa3b8a0b89286b475b3756175b075a6b3985374534392a38274915471a04142314031a6b0a280b860b56074506150215071203120a3b8a0b89286b3759175b075a1b397837683807395639853875386537453825321536352605275325032a041b560)) = box30493_14_gram124_run0 := by decide +kernel

private def box30493_14_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram124_run0.bind (run row30493Orientation.signs 32 0x861081bab175b1a4a194a982a280b860b560a0b891756175b0758173a0414031b860b560a1607120312043baa3b8a0b89286b475b3756175b075a6b3985374534392a38274915471a04142314031))).map Grid.toRows)
private def box30493_14_gram124_run32 : Option (Grid 12) := box30493_14_gram124_run32Rows.map Grid.ofRows
private theorem box30493_14_gram124_run32_eq : (box30493_14_gram124_run0.bind (run row30493Orientation.signs 32 0x861081bab175b1a4a194a982a280b860b560a0b891756175b0758173a0414031b860b560a1607120312043baa3b8a0b89286b475b3756175b075a6b3985374534392a38274915471a04142314031)) = box30493_14_gram124_run32 := by decide +kernel

private def box30493_14_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram124_run32.bind (run row30493Orientation.signs 7 0x861081bab175b1a4a194a982a280))).map Grid.toRows)
private def box30493_14_gram124_run64 : Option (Grid 12) := box30493_14_gram124_run64Rows.map Grid.ofRows
private theorem box30493_14_gram124_run64_eq : (box30493_14_gram124_run32.bind (run row30493Orientation.signs 7 0x861081bab175b1a4a194a982a280)) = box30493_14_gram124_run64 := by decide +kernel

private theorem box30493_14_gram124_run : box30493_14_gram122_right.bind (run row30493Orientation.signs 71 0x861081bab175b1a4a194a982a280b860b560a0b891756175b0758173a0414031b860b560a1607120312043baa3b8a0b89286b475b3756175b075a6b3985374534392a38274915471a04142314031a6b0a280b860b56074506150215071203120a3b8a0b89286b3759175b075a1b397837683807395639853875386537453825321536352605275325032a041b560) = box30493_14_gram124_run64 :=
  run_from_eq row30493Orientation.signs 32 39 0x861081bab175b1a4a194a982a280b860b560a0b891756175b0758173a0414031b860b560a1607120312043baa3b8a0b89286b475b3756175b075a6b3985374534392a38274915471a04142314031a6b0a280b860b56074506150215071203120a3b8a0b89286b3759175b075a1b397837683807395639853875386537453825321536352605275325032a041b560 box30493_14_gram124_run0_eq (run_from_eq row30493Orientation.signs 32 7 0x861081bab175b1a4a194a982a280b860b560a0b891756175b0758173a0414031b860b560a1607120312043baa3b8a0b89286b475b3756175b075a6b3985374534392a38274915471a04142314031 box30493_14_gram124_run32_eq (box30493_14_gram124_run64_eq))

def box30493_14_gram124 : Tree 12 := .close 71 0x861081bab175b1a4a194a982a280b860b560a0b891756175b0758173a0414031b860b560a1607120312043baa3b8a0b89286b475b3756175b075a6b3985374534392a38274915471a04142314031a6b0a280b860b56074506150215071203120a3b8a0b89286b3759175b075a1b397837683807395639853875386537453825321536352605275325032a041b560
private theorem box30493_14_gram124_checked : box30493_14_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram122_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram124_run (by decide +kernel)

def box30493_14_gram122 : Tree 12 := .split 57 0xa3b8b375b175b075a1b3b860b560a3b8b375b175b075b860b560b07554714031b560b075745343924231a08343924231a680b56071203120a3b874989286b375b075985343924231b860b5602150312054979286b0759783807398639563a263875386538253215363526052753270325032 3 5 (-93663899260700) box30493_14_gram123 box30493_14_gram124
private theorem box30493_14_gram122_checked : box30493_14_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram121_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram122_run box30493_14_gram122_left_eq box30493_14_gram122_right_eq box30493_14_gram123_checked box30493_14_gram124_checked

private def box30493_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram121_right.bind (run row30493Orientation.signs 32 0xa0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a061a6b0b860b560a0b8b075a0414031a1b3a083615343924231b860b560b1603120a3b89286b375b175b075985343924231b860b560215071203120b0759265807395638753865382532153635260529532753270325032))).map Grid.toRows)
private def box30493_14_gram125_run0 : Option (Grid 12) := box30493_14_gram125_run0Rows.map Grid.ofRows
private theorem box30493_14_gram125_run0_eq : (box30493_14_gram121_right.bind (run row30493Orientation.signs 32 0xa0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a061a6b0b860b560a0b8b075a0414031a1b3a083615343924231b860b560b1603120a3b89286b375b175b075985343924231b860b560215071203120b0759265807395638753865382532153635260529532753270325032)) = box30493_14_gram125_run0 := by decide +kernel

private def box30493_14_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram125_run0.bind (run row30493Orientation.signs 32 0xa0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a061a6b0b860b560a0b8b075a0414031a1b3a08361534392))).map Grid.toRows)
private def box30493_14_gram125_run32 : Option (Grid 12) := box30493_14_gram125_run32Rows.map Grid.ofRows
private theorem box30493_14_gram125_run32_eq : (box30493_14_gram125_run0.bind (run row30493Orientation.signs 32 0xa0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a061a6b0b860b560a0b8b075a0414031a1b3a08361534392)) = box30493_14_gram125_run32 := by decide +kernel

private def box30493_14_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram125_run32.bind (run row30493Orientation.signs 9 0xa0b8b075a061a6b0b8a0a0b8a061a6b0b8a0))).map Grid.toRows)
private def box30493_14_gram125_run64 : Option (Grid 12) := box30493_14_gram125_run64Rows.map Grid.ofRows
private theorem box30493_14_gram125_run64_eq : (box30493_14_gram125_run32.bind (run row30493Orientation.signs 9 0xa0b8b075a061a6b0b8a0a0b8a061a6b0b8a0)) = box30493_14_gram125_run64 := by decide +kernel

private theorem box30493_14_gram125_run : box30493_14_gram121_right.bind (run row30493Orientation.signs 73 0xa0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a061a6b0b860b560a0b8b075a0414031a1b3a083615343924231b860b560b1603120a3b89286b375b175b075985343924231b860b560215071203120b0759265807395638753865382532153635260529532753270325032) = box30493_14_gram125_run64 :=
  run_from_eq row30493Orientation.signs 32 41 0xa0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a061a6b0b860b560a0b8b075a0414031a1b3a083615343924231b860b560b1603120a3b89286b375b175b075985343924231b860b560215071203120b0759265807395638753865382532153635260529532753270325032 box30493_14_gram125_run0_eq (run_from_eq row30493Orientation.signs 32 9 0xa0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a061a6b0b860b560a0b8b075a0414031a1b3a08361534392 box30493_14_gram125_run32_eq (box30493_14_gram125_run64_eq))

private def box30493_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram125_run64 0 0 3 5 (-93663899260700) false).map Grid.toRows)
private def box30493_14_gram125_left : Option (Grid 12) := box30493_14_gram125_leftRows.map Grid.ofRows
private theorem box30493_14_gram125_left_eq : splitChild? row30493Orientation.signs box30493_14_gram125_run64 0 0 3 5 (-93663899260700) false = box30493_14_gram125_left := by decide +kernel

private def box30493_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram125_run64 0 0 3 5 (-93663899260700) true).map Grid.toRows)
private def box30493_14_gram125_right : Option (Grid 12) := box30493_14_gram125_rightRows.map Grid.ofRows
private theorem box30493_14_gram125_right_eq : splitChild? row30493Orientation.signs box30493_14_gram125_run64 0 0 3 5 (-93663899260700) true = box30493_14_gram125_right := by decide +kernel

private def box30493_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram125_left.bind (run row30493Orientation.signs 31 0x861081ba6185b17586b0b8a0b860b5608160712081bab0a8a061a6b0b860b160a1602150a086b075817380738753865361536352605275325032a061a6b0))).map Grid.toRows)
private def box30493_14_gram126_run0 : Option (Grid 12) := box30493_14_gram126_run0Rows.map Grid.ofRows
private theorem box30493_14_gram126_run0_eq : (box30493_14_gram125_left.bind (run row30493Orientation.signs 31 0x861081ba6185b17586b0b8a0b860b5608160712081bab0a8a061a6b0b860b160a1602150a086b075817380738753865361536352605275325032a061a6b0)) = box30493_14_gram126_run0 := by decide +kernel

private theorem box30493_14_gram126_run : box30493_14_gram125_left.bind (run row30493Orientation.signs 31 0x861081ba6185b17586b0b8a0b860b5608160712081bab0a8a061a6b0b860b160a1602150a086b075817380738753865361536352605275325032a061a6b0) = box30493_14_gram126_run0 :=
  box30493_14_gram126_run0_eq

def box30493_14_gram126 : Tree 12 := .close 31 0x861081ba6185b17586b0b8a0b860b5608160712081bab0a8a061a6b0b860b160a1602150a086b075817380738753865361536352605275325032a061a6b0
private theorem box30493_14_gram126_checked : box30493_14_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram125_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram126_run (by decide +kernel)

private def box30493_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram125_right.bind (run row30493Orientation.signs 28 0x518081bab1a8b175b860b560a1607120b0a8b075a061a6b0b860b560816061502150a086b0758073875386536352605275325032a061a6b0))).map Grid.toRows)
private def box30493_14_gram127_run0 : Option (Grid 12) := box30493_14_gram127_run0Rows.map Grid.ofRows
private theorem box30493_14_gram127_run0_eq : (box30493_14_gram125_right.bind (run row30493Orientation.signs 28 0x518081bab1a8b175b860b560a1607120b0a8b075a061a6b0b860b560816061502150a086b0758073875386536352605275325032a061a6b0)) = box30493_14_gram127_run0 := by decide +kernel

private theorem box30493_14_gram127_run : box30493_14_gram125_right.bind (run row30493Orientation.signs 28 0x518081bab1a8b175b860b560a1607120b0a8b075a061a6b0b860b560816061502150a086b0758073875386536352605275325032a061a6b0) = box30493_14_gram127_run0 :=
  box30493_14_gram127_run0_eq

def box30493_14_gram127 : Tree 12 := .close 28 0x518081bab1a8b175b860b560a1607120b0a8b075a061a6b0b860b560816061502150a086b0758073875386536352605275325032a061a6b0
private theorem box30493_14_gram127_checked : box30493_14_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram125_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram127_run (by decide +kernel)

def box30493_14_gram125 : Tree 12 := .split 73 0xa0b8b075a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a061a6b0b860b560a0b8b075a0414031a1b3a083615343924231b860b560b1603120a3b89286b375b175b075985343924231b860b560215071203120b0759265807395638753865382532153635260529532753270325032 3 5 (-93663899260700) box30493_14_gram126 box30493_14_gram127
private theorem box30493_14_gram125_checked : box30493_14_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram121_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram125_run box30493_14_gram125_left_eq box30493_14_gram125_right_eq box30493_14_gram126_checked box30493_14_gram127_checked

def box30493_14_gram121 : Tree 12 := .split 1 0x9532 2 3 (88271988336627) box30493_14_gram122 box30493_14_gram125
private theorem box30493_14_gram121_checked : box30493_14_gram121.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram120_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram121_run box30493_14_gram121_left_eq box30493_14_gram121_right_eq box30493_14_gram122_checked box30493_14_gram125_checked

private theorem box30493_14_gram128_run : box30493_14_gram120_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram120_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram120_right

private def box30493_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram120_right 0 0 2 3 (88271988336627) false).map Grid.toRows)
private def box30493_14_gram128_left : Option (Grid 12) := box30493_14_gram128_leftRows.map Grid.ofRows
private theorem box30493_14_gram128_left_eq : splitChild? row30493Orientation.signs box30493_14_gram120_right 0 0 2 3 (88271988336627) false = box30493_14_gram128_left := by decide +kernel

private def box30493_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram120_right 0 0 2 3 (88271988336627) true).map Grid.toRows)
private def box30493_14_gram128_right : Option (Grid 12) := box30493_14_gram128_rightRows.map Grid.ofRows
private theorem box30493_14_gram128_right_eq : splitChild? row30493Orientation.signs box30493_14_gram120_right 0 0 2 3 (88271988336627) true = box30493_14_gram128_right := by decide +kernel

private def box30493_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram128_left.bind (run row30493Orientation.signs 19 0xb075a08371203120a3b8b860b5602150b375b075807398638753865363526052753270325032))).map Grid.toRows)
private def box30493_14_gram129_run0 : Option (Grid 12) := box30493_14_gram129_run0Rows.map Grid.ofRows
private theorem box30493_14_gram129_run0_eq : (box30493_14_gram128_left.bind (run row30493Orientation.signs 19 0xb075a08371203120a3b8b860b5602150b375b075807398638753865363526052753270325032)) = box30493_14_gram129_run0 := by decide +kernel

private theorem box30493_14_gram129_run : box30493_14_gram128_left.bind (run row30493Orientation.signs 19 0xb075a08371203120a3b8b860b5602150b375b075807398638753865363526052753270325032) = box30493_14_gram129_run0 :=
  box30493_14_gram129_run0_eq

private def box30493_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram129_run0 0 0 3 5 (-88021678651832) false).map Grid.toRows)
private def box30493_14_gram129_left : Option (Grid 12) := box30493_14_gram129_leftRows.map Grid.ofRows
private theorem box30493_14_gram129_left_eq : splitChild? row30493Orientation.signs box30493_14_gram129_run0 0 0 3 5 (-88021678651832) false = box30493_14_gram129_left := by decide +kernel

private def box30493_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram129_run0 0 0 3 5 (-88021678651832) true).map Grid.toRows)
private def box30493_14_gram129_right : Option (Grid 12) := box30493_14_gram129_rightRows.map Grid.ofRows
private theorem box30493_14_gram129_right_eq : splitChild? row30493Orientation.signs box30493_14_gram129_run0 0 0 3 5 (-88021678651832) true = box30493_14_gram129_right := by decide +kernel

private def box30493_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram129_left.bind (run row30493Orientation.signs 32 0x518081bab175a194a1b38173a982a281a231a280b860b560816071203120a3b8a0b89286b375b17591756175b075a1b381739853b860b560215071203120a286b175b075978380739563875386537653825321536352605275325032b560))).map Grid.toRows)
private def box30493_14_gram130_run0 : Option (Grid 12) := box30493_14_gram130_run0Rows.map Grid.ofRows
private theorem box30493_14_gram130_run0_eq : (box30493_14_gram129_left.bind (run row30493Orientation.signs 32 0x518081bab175a194a1b38173a982a281a231a280b860b560816071203120a3b8a0b89286b375b17591756175b075a1b381739853b860b560215071203120a286b175b075978380739563875386537653825321536352605275325032b560)) = box30493_14_gram130_run0 := by decide +kernel

private def box30493_14_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram130_run0.bind (run row30493Orientation.signs 15 0x518081bab175a194a1b38173a982a281a231a280b860b560816071203120))).map Grid.toRows)
private def box30493_14_gram130_run32 : Option (Grid 12) := box30493_14_gram130_run32Rows.map Grid.ofRows
private theorem box30493_14_gram130_run32_eq : (box30493_14_gram130_run0.bind (run row30493Orientation.signs 15 0x518081bab175a194a1b38173a982a281a231a280b860b560816071203120)) = box30493_14_gram130_run32 := by decide +kernel

private theorem box30493_14_gram130_run : box30493_14_gram129_left.bind (run row30493Orientation.signs 47 0x518081bab175a194a1b38173a982a281a231a280b860b560816071203120a3b8a0b89286b375b17591756175b075a1b381739853b860b560215071203120a286b175b075978380739563875386537653825321536352605275325032b560) = box30493_14_gram130_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x518081bab175a194a1b38173a982a281a231a280b860b560816071203120a3b8a0b89286b375b17591756175b075a1b381739853b860b560215071203120a286b175b075978380739563875386537653825321536352605275325032b560 box30493_14_gram130_run0_eq (box30493_14_gram130_run32_eq)

def box30493_14_gram130 : Tree 12 := .close 47 0x518081bab175a194a1b38173a982a281a231a280b860b560816071203120a3b8a0b89286b375b17591756175b075a1b381739853b860b560215071203120a286b175b075978380739563875386537653825321536352605275325032b560
private theorem box30493_14_gram130_checked : box30493_14_gram130.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram129_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram130_run (by decide +kernel)

private def box30493_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram129_right.bind (run row30493Orientation.signs 32 0x861081bab175a194a1b38173a982a281a280b860b56071203120a3b8a1b8a0b89286b17591756175b075a1b381739853b860b560215071203120b375b175b0759783768380739563a26387538653825321536352605275325032b560))).map Grid.toRows)
private def box30493_14_gram131_run0 : Option (Grid 12) := box30493_14_gram131_run0Rows.map Grid.ofRows
private theorem box30493_14_gram131_run0_eq : (box30493_14_gram129_right.bind (run row30493Orientation.signs 32 0x861081bab175a194a1b38173a982a281a280b860b56071203120a3b8a1b8a0b89286b17591756175b075a1b381739853b860b560215071203120b375b175b0759783768380739563a26387538653825321536352605275325032b560)) = box30493_14_gram131_run0 := by decide +kernel

private def box30493_14_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram131_run0.bind (run row30493Orientation.signs 14 0x861081bab175a194a1b38173a982a281a280b860b56071203120a3b8))).map Grid.toRows)
private def box30493_14_gram131_run32 : Option (Grid 12) := box30493_14_gram131_run32Rows.map Grid.ofRows
private theorem box30493_14_gram131_run32_eq : (box30493_14_gram131_run0.bind (run row30493Orientation.signs 14 0x861081bab175a194a1b38173a982a281a280b860b56071203120a3b8)) = box30493_14_gram131_run32 := by decide +kernel

private theorem box30493_14_gram131_run : box30493_14_gram129_right.bind (run row30493Orientation.signs 46 0x861081bab175a194a1b38173a982a281a280b860b56071203120a3b8a1b8a0b89286b17591756175b075a1b381739853b860b560215071203120b375b175b0759783768380739563a26387538653825321536352605275325032b560) = box30493_14_gram131_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x861081bab175a194a1b38173a982a281a280b860b56071203120a3b8a1b8a0b89286b17591756175b075a1b381739853b860b560215071203120b375b175b0759783768380739563a26387538653825321536352605275325032b560 box30493_14_gram131_run0_eq (box30493_14_gram131_run32_eq)

def box30493_14_gram131 : Tree 12 := .close 46 0x861081bab175a194a1b38173a982a281a280b860b56071203120a3b8a1b8a0b89286b17591756175b075a1b381739853b860b560215071203120b375b175b0759783768380739563a26387538653825321536352605275325032b560
private theorem box30493_14_gram131_checked : box30493_14_gram131.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram129_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram131_run (by decide +kernel)

def box30493_14_gram129 : Tree 12 := .split 19 0xb075a08371203120a3b8b860b5602150b375b075807398638753865363526052753270325032 3 5 (-88021678651832) box30493_14_gram130 box30493_14_gram131
private theorem box30493_14_gram129_checked : box30493_14_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram128_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram129_run box30493_14_gram129_left_eq box30493_14_gram129_right_eq box30493_14_gram130_checked box30493_14_gram131_checked

private def box30493_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram128_right.bind (run row30493Orientation.signs 32 0x4075a1b3b860b560a3b874b5b375b175b075b1a4a1b3547174b5b4755471b860b56074b5b175b075b450745054714031b5607450a0837453439254714231403171203120a3b874989286b375b075985374534392b860b56021505497b0759265978380739563875386538253425321536352605298329532753270325032))).map Grid.toRows)
private def box30493_14_gram132_run0 : Option (Grid 12) := box30493_14_gram132_run0Rows.map Grid.ofRows
private theorem box30493_14_gram132_run0_eq : (box30493_14_gram128_right.bind (run row30493Orientation.signs 32 0x4075a1b3b860b560a3b874b5b375b175b075b1a4a1b3547174b5b4755471b860b56074b5b175b075b450745054714031b5607450a0837453439254714231403171203120a3b874989286b375b075985374534392b860b56021505497b0759265978380739563875386538253425321536352605298329532753270325032)) = box30493_14_gram132_run0 := by decide +kernel

private def box30493_14_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram132_run0.bind (run row30493Orientation.signs 31 0x4075a1b3b860b560a3b874b5b375b175b075b1a4a1b3547174b5b4755471b860b56074b5b175b075b450745054714031b5607450a0837453439254714231))).map Grid.toRows)
private def box30493_14_gram132_run32 : Option (Grid 12) := box30493_14_gram132_run32Rows.map Grid.ofRows
private theorem box30493_14_gram132_run32_eq : (box30493_14_gram132_run0.bind (run row30493Orientation.signs 31 0x4075a1b3b860b560a3b874b5b375b175b075b1a4a1b3547174b5b4755471b860b56074b5b175b075b450745054714031b5607450a0837453439254714231)) = box30493_14_gram132_run32 := by decide +kernel

private theorem box30493_14_gram132_run : box30493_14_gram128_right.bind (run row30493Orientation.signs 63 0x4075a1b3b860b560a3b874b5b375b175b075b1a4a1b3547174b5b4755471b860b56074b5b175b075b450745054714031b5607450a0837453439254714231403171203120a3b874989286b375b075985374534392b860b56021505497b0759265978380739563875386538253425321536352605298329532753270325032) = box30493_14_gram132_run32 :=
  run_from_eq row30493Orientation.signs 32 31 0x4075a1b3b860b560a3b874b5b375b175b075b1a4a1b3547174b5b4755471b860b56074b5b175b075b450745054714031b5607450a0837453439254714231403171203120a3b874989286b375b075985374534392b860b56021505497b0759265978380739563875386538253425321536352605298329532753270325032 box30493_14_gram132_run0_eq (box30493_14_gram132_run32_eq)

private def box30493_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram132_run32 0 0 3 5 (-88021678651832) false).map Grid.toRows)
private def box30493_14_gram132_left : Option (Grid 12) := box30493_14_gram132_leftRows.map Grid.ofRows
private theorem box30493_14_gram132_left_eq : splitChild? row30493Orientation.signs box30493_14_gram132_run32 0 0 3 5 (-88021678651832) false = box30493_14_gram132_left := by decide +kernel

private def box30493_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram132_run32 0 0 3 5 (-88021678651832) true).map Grid.toRows)
private def box30493_14_gram132_right : Option (Grid 12) := box30493_14_gram132_rightRows.map Grid.ofRows
private theorem box30493_14_gram132_right_eq : splitChild? row30493Orientation.signs box30493_14_gram132_run32 0 0 3 5 (-88021678651832) true = box30493_14_gram132_right := by decide +kernel

private def box30493_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram132_left.bind (run row30493Orientation.signs 32 0x81bab175a194a982a2812180b860b56081baa286b1759175b0758173a6b0a280b860b560a16071203120a0b89286b0759853a061a6b0b860b56061502150a0b86175b075978376838073956387538653825321536352605275325032a041))).map Grid.toRows)
private def box30493_14_gram133_run0 : Option (Grid 12) := box30493_14_gram133_run0Rows.map Grid.ofRows
private theorem box30493_14_gram133_run0_eq : (box30493_14_gram132_left.bind (run row30493Orientation.signs 32 0x81bab175a194a982a2812180b860b56081baa286b1759175b0758173a6b0a280b860b560a16071203120a0b89286b0759853a061a6b0b860b56061502150a0b86175b075978376838073956387538653825321536352605275325032a041)) = box30493_14_gram133_run0 := by decide +kernel

private def box30493_14_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram133_run0.bind (run row30493Orientation.signs 15 0x81bab175a194a982a2812180b860b56081baa286b1759175b0758173a6b0))).map Grid.toRows)
private def box30493_14_gram133_run32 : Option (Grid 12) := box30493_14_gram133_run32Rows.map Grid.ofRows
private theorem box30493_14_gram133_run32_eq : (box30493_14_gram133_run0.bind (run row30493Orientation.signs 15 0x81bab175a194a982a2812180b860b56081baa286b1759175b0758173a6b0)) = box30493_14_gram133_run32 := by decide +kernel

private theorem box30493_14_gram133_run : box30493_14_gram132_left.bind (run row30493Orientation.signs 47 0x81bab175a194a982a2812180b860b56081baa286b1759175b0758173a6b0a280b860b560a16071203120a0b89286b0759853a061a6b0b860b56061502150a0b86175b075978376838073956387538653825321536352605275325032a041) = box30493_14_gram133_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x81bab175a194a982a2812180b860b56081baa286b1759175b0758173a6b0a280b860b560a16071203120a0b89286b0759853a061a6b0b860b56061502150a0b86175b075978376838073956387538653825321536352605275325032a041 box30493_14_gram133_run0_eq (box30493_14_gram133_run32_eq)

def box30493_14_gram133 : Tree 12 := .close 47 0x81bab175a194a982a2812180b860b56081baa286b1759175b0758173a6b0a280b860b560a16071203120a0b89286b0759853a061a6b0b860b56061502150a0b86175b075978376838073956387538653825321536352605275325032a041
private theorem box30493_14_gram133_checked : box30493_14_gram133.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram132_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram133_run (by decide +kernel)

private def box30493_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram132_right.bind (run row30493Orientation.signs 32 0x518081bab175a194a982a280b560a1607120a0b892869175b075a2b38173b2639853a061a6b0b860b560615021507120a0b8b07597838073956387538653825321536352605275325032a041))).map Grid.toRows)
private def box30493_14_gram134_run0 : Option (Grid 12) := box30493_14_gram134_run0Rows.map Grid.ofRows
private theorem box30493_14_gram134_run0_eq : (box30493_14_gram132_right.bind (run row30493Orientation.signs 32 0x518081bab175a194a982a280b560a1607120a0b892869175b075a2b38173b2639853a061a6b0b860b560615021507120a0b8b07597838073956387538653825321536352605275325032a041)) = box30493_14_gram134_run0 := by decide +kernel

private def box30493_14_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram134_run0.bind (run row30493Orientation.signs 6 0x518081bab175a194a982a280))).map Grid.toRows)
private def box30493_14_gram134_run32 : Option (Grid 12) := box30493_14_gram134_run32Rows.map Grid.ofRows
private theorem box30493_14_gram134_run32_eq : (box30493_14_gram134_run0.bind (run row30493Orientation.signs 6 0x518081bab175a194a982a280)) = box30493_14_gram134_run32 := by decide +kernel

private theorem box30493_14_gram134_run : box30493_14_gram132_right.bind (run row30493Orientation.signs 38 0x518081bab175a194a982a280b560a1607120a0b892869175b075a2b38173b2639853a061a6b0b860b560615021507120a0b8b07597838073956387538653825321536352605275325032a041) = box30493_14_gram134_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x518081bab175a194a982a280b560a1607120a0b892869175b075a2b38173b2639853a061a6b0b860b560615021507120a0b8b07597838073956387538653825321536352605275325032a041 box30493_14_gram134_run0_eq (box30493_14_gram134_run32_eq)

def box30493_14_gram134 : Tree 12 := .close 38 0x518081bab175a194a982a280b560a1607120a0b892869175b075a2b38173b2639853a061a6b0b860b560615021507120a0b8b07597838073956387538653825321536352605275325032a041
private theorem box30493_14_gram134_checked : box30493_14_gram134.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram132_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram134_run (by decide +kernel)

def box30493_14_gram132 : Tree 12 := .split 63 0x4075a1b3b860b560a3b874b5b375b175b075b1a4a1b3547174b5b4755471b860b56074b5b175b075b450745054714031b5607450a0837453439254714231403171203120a3b874989286b375b075985374534392b860b56021505497b0759265978380739563875386538253425321536352605298329532753270325032 3 5 (-88021678651832) box30493_14_gram133 box30493_14_gram134
private theorem box30493_14_gram132_checked : box30493_14_gram132.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram128_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram132_run box30493_14_gram132_left_eq box30493_14_gram132_right_eq box30493_14_gram133_checked box30493_14_gram134_checked

def box30493_14_gram128 : Tree 12 := .split 0 0x0 2 3 (88271988336627) box30493_14_gram129 box30493_14_gram132
private theorem box30493_14_gram128_checked : box30493_14_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram120_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram128_run box30493_14_gram128_left_eq box30493_14_gram128_right_eq box30493_14_gram129_checked box30493_14_gram132_checked

def box30493_14_gram120 : Tree 12 := .split 3 0x983287208253 3 5 (-90842788956266) box30493_14_gram121 box30493_14_gram128
theorem box30493_14_gram120_checked : box30493_14_gram120.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram119_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram120_run box30493_14_gram120_left_eq box30493_14_gram120_right_eq box30493_14_gram121_checked box30493_14_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
