module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

/-! # Gram checks for row 30493 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram40_right.bind (run row30493Orientation.signs 7 0xb36087203120b075215370325032))).map Grid.toRows)
private def box30493_1_gram62_run0 : Option (Grid 12) := box30493_1_gram62_run0Rows.map Grid.ofRows
private theorem box30493_1_gram62_run0_eq : (box30493_1_gram40_right.bind (run row30493Orientation.signs 7 0xb36087203120b075215370325032)) = box30493_1_gram62_run0 := by decide +kernel

private theorem box30493_1_gram62_run : box30493_1_gram40_right.bind (run row30493Orientation.signs 7 0xb36087203120b075215370325032) = box30493_1_gram62_run0 :=
  box30493_1_gram62_run0_eq

private def box30493_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram62_run0 0 0 3 5 (-85872992000668) false).map Grid.toRows)
private def box30493_1_gram62_left : Option (Grid 12) := box30493_1_gram62_leftRows.map Grid.ofRows
private theorem box30493_1_gram62_left_eq : splitChild? row30493Orientation.signs box30493_1_gram62_run0 0 0 3 5 (-85872992000668) false = box30493_1_gram62_left := by decide +kernel

private def box30493_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram62_run0 0 0 3 5 (-85872992000668) true).map Grid.toRows)
private def box30493_1_gram62_right : Option (Grid 12) := box30493_1_gram62_rightRows.map Grid.ofRows
private theorem box30493_1_gram62_right_eq : splitChild? row30493Orientation.signs box30493_1_gram62_run0 0 0 3 5 (-85872992000668) true = box30493_1_gram62_right := by decide +kernel

private theorem box30493_1_gram63_run : box30493_1_gram62_left.bind (run row30493Orientation.signs 0 0x0) = box30493_1_gram62_left :=
  run_from_zero row30493Orientation.signs 0 box30493_1_gram62_left

private def box30493_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram62_left 0 0 2 3 (97738368295837) false).map Grid.toRows)
private def box30493_1_gram63_left : Option (Grid 12) := box30493_1_gram63_leftRows.map Grid.ofRows
private theorem box30493_1_gram63_left_eq : splitChild? row30493Orientation.signs box30493_1_gram62_left 0 0 2 3 (97738368295837) false = box30493_1_gram63_left := by decide +kernel

private def box30493_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram62_left 0 0 2 3 (97738368295837) true).map Grid.toRows)
private def box30493_1_gram63_right : Option (Grid 12) := box30493_1_gram63_rightRows.map Grid.ofRows
private theorem box30493_1_gram63_right_eq : splitChild? row30493Orientation.signs box30493_1_gram62_left 0 0 2 3 (97738368295837) true = box30493_1_gram63_right := by decide +kernel

private theorem box30493_1_gram64_run : box30493_1_gram63_left.bind (run row30493Orientation.signs 0 0x0) = box30493_1_gram63_left :=
  run_from_zero row30493Orientation.signs 0 box30493_1_gram63_left

private def box30493_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram63_left 0 0 3 5 (-97738368295839) false).map Grid.toRows)
private def box30493_1_gram64_left : Option (Grid 12) := box30493_1_gram64_leftRows.map Grid.ofRows
private theorem box30493_1_gram64_left_eq : splitChild? row30493Orientation.signs box30493_1_gram63_left 0 0 3 5 (-97738368295839) false = box30493_1_gram64_left := by decide +kernel

private def box30493_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram63_left 0 0 3 5 (-97738368295839) true).map Grid.toRows)
private def box30493_1_gram64_right : Option (Grid 12) := box30493_1_gram64_rightRows.map Grid.ofRows
private theorem box30493_1_gram64_right_eq : splitChild? row30493Orientation.signs box30493_1_gram63_left 0 0 3 5 (-97738368295839) true = box30493_1_gram64_right := by decide +kernel

private def box30493_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram64_left.bind (run row30493Orientation.signs 12 0xb8534031b86076503120b375b07571532153635295325032))).map Grid.toRows)
private def box30493_1_gram65_run0 : Option (Grid 12) := box30493_1_gram65_run0Rows.map Grid.ofRows
private theorem box30493_1_gram65_run0_eq : (box30493_1_gram64_left.bind (run row30493Orientation.signs 12 0xb8534031b86076503120b375b07571532153635295325032)) = box30493_1_gram65_run0 := by decide +kernel

private theorem box30493_1_gram65_run : box30493_1_gram64_left.bind (run row30493Orientation.signs 12 0xb8534031b86076503120b375b07571532153635295325032) = box30493_1_gram65_run0 :=
  box30493_1_gram65_run0_eq

private def box30493_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram65_run0 0 0 2 3 (91805680148251) false).map Grid.toRows)
private def box30493_1_gram65_left : Option (Grid 12) := box30493_1_gram65_leftRows.map Grid.ofRows
private theorem box30493_1_gram65_left_eq : splitChild? row30493Orientation.signs box30493_1_gram65_run0 0 0 2 3 (91805680148251) false = box30493_1_gram65_left := by decide +kernel

private def box30493_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram65_run0 0 0 2 3 (91805680148251) true).map Grid.toRows)
private def box30493_1_gram65_right : Option (Grid 12) := box30493_1_gram65_rightRows.map Grid.ofRows
private theorem box30493_1_gram65_right_eq : splitChild? row30493Orientation.signs box30493_1_gram65_run0 0 0 2 3 (91805680148251) true = box30493_1_gram65_right := by decide +kernel

private def box30493_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram65_left.bind (run row30493Orientation.signs 32 0xb185b8a4b1a481738451b41084ba81ba71b5a1854085b075b1a4a5b3a1b35481b480b560b16084baa3b8b496a185b075a5b3b953b860b560816086506410a3b8b375b175b07580739563875363526052753270325032))).map Grid.toRows)
private def box30493_1_gram66_run0 : Option (Grid 12) := box30493_1_gram66_run0Rows.map Grid.ofRows
private theorem box30493_1_gram66_run0_eq : (box30493_1_gram65_left.bind (run row30493Orientation.signs 32 0xb185b8a4b1a481738451b41084ba81ba71b5a1854085b075b1a4a5b3a1b35481b480b560b16084baa3b8b496a185b075a5b3b953b860b560816086506410a3b8b375b175b07580739563875363526052753270325032)) = box30493_1_gram66_run0 := by decide +kernel

private def box30493_1_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram66_run0.bind (run row30493Orientation.signs 11 0xb185b8a4b1a481738451b41084ba81ba71b5a1854085))).map Grid.toRows)
private def box30493_1_gram66_run32 : Option (Grid 12) := box30493_1_gram66_run32Rows.map Grid.ofRows
private theorem box30493_1_gram66_run32_eq : (box30493_1_gram66_run0.bind (run row30493Orientation.signs 11 0xb185b8a4b1a481738451b41084ba81ba71b5a1854085)) = box30493_1_gram66_run32 := by decide +kernel

private theorem box30493_1_gram66_run : box30493_1_gram65_left.bind (run row30493Orientation.signs 43 0xb185b8a4b1a481738451b41084ba81ba71b5a1854085b075b1a4a5b3a1b35481b480b560b16084baa3b8b496a185b075a5b3b953b860b560816086506410a3b8b375b175b07580739563875363526052753270325032) = box30493_1_gram66_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0xb185b8a4b1a481738451b41084ba81ba71b5a1854085b075b1a4a5b3a1b35481b480b560b16084baa3b8b496a185b075a5b3b953b860b560816086506410a3b8b375b175b07580739563875363526052753270325032 box30493_1_gram66_run0_eq (box30493_1_gram66_run32_eq)

def box30493_1_gram66 : Tree 12 := .close 43 0xb185b8a4b1a481738451b41084ba81ba71b5a1854085b075b1a4a5b3a1b35481b480b560b16084baa3b8b496a185b075a5b3b953b860b560816086506410a3b8b375b175b07580739563875363526052753270325032
private theorem box30493_1_gram66_checked : box30493_1_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram65_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram66_run (by decide +kernel)

private def box30493_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram65_right.bind (run row30493Orientation.signs 32 0xb065b5a3a5835073756276b1a3b1b371b361b160a3b871b5b375b075b1a4a1b3b480b860b56084baa3b8b496a185b075a5b3b9539571b860b560b16081606410a3b8b3759175b0756072756276324031b860865071203120b0758073875321536072635297327632953270325032))).map Grid.toRows)
private def box30493_1_gram67_run0 : Option (Grid 12) := box30493_1_gram67_run0Rows.map Grid.ofRows
private theorem box30493_1_gram67_run0_eq : (box30493_1_gram65_right.bind (run row30493Orientation.signs 32 0xb065b5a3a5835073756276b1a3b1b371b361b160a3b871b5b375b075b1a4a1b3b480b860b56084baa3b8b496a185b075a5b3b9539571b860b560b16081606410a3b8b3759175b0756072756276324031b860865071203120b0758073875321536072635297327632953270325032)) = box30493_1_gram67_run0 := by decide +kernel

private def box30493_1_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram67_run0.bind (run row30493Orientation.signs 23 0xb065b5a3a5835073756276b1a3b1b371b361b160a3b871b5b375b075b1a4a1b3b480b860b56084baa3b8b496a185))).map Grid.toRows)
private def box30493_1_gram67_run32 : Option (Grid 12) := box30493_1_gram67_run32Rows.map Grid.ofRows
private theorem box30493_1_gram67_run32_eq : (box30493_1_gram67_run0.bind (run row30493Orientation.signs 23 0xb065b5a3a5835073756276b1a3b1b371b361b160a3b871b5b375b075b1a4a1b3b480b860b56084baa3b8b496a185)) = box30493_1_gram67_run32 := by decide +kernel

private theorem box30493_1_gram67_run : box30493_1_gram65_right.bind (run row30493Orientation.signs 55 0xb065b5a3a5835073756276b1a3b1b371b361b160a3b871b5b375b075b1a4a1b3b480b860b56084baa3b8b496a185b075a5b3b9539571b860b560b16081606410a3b8b3759175b0756072756276324031b860865071203120b0758073875321536072635297327632953270325032) = box30493_1_gram67_run32 :=
  run_from_eq row30493Orientation.signs 32 23 0xb065b5a3a5835073756276b1a3b1b371b361b160a3b871b5b375b075b1a4a1b3b480b860b56084baa3b8b496a185b075a5b3b9539571b860b560b16081606410a3b8b3759175b0756072756276324031b860865071203120b0758073875321536072635297327632953270325032 box30493_1_gram67_run0_eq (box30493_1_gram67_run32_eq)

def box30493_1_gram67 : Tree 12 := .close 55 0xb065b5a3a5835073756276b1a3b1b371b361b160a3b871b5b375b075b1a4a1b3b480b860b56084baa3b8b496a185b075a5b3b9539571b860b560b16081606410a3b8b3759175b0756072756276324031b860865071203120b0758073875321536072635297327632953270325032
private theorem box30493_1_gram67_checked : box30493_1_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram65_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram67_run (by decide +kernel)

def box30493_1_gram65 : Tree 12 := .split 12 0xb8534031b86076503120b375b07571532153635295325032 2 3 (91805680148251) box30493_1_gram66 box30493_1_gram67
private theorem box30493_1_gram65_checked : box30493_1_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram65_run box30493_1_gram65_left_eq box30493_1_gram65_right_eq box30493_1_gram66_checked box30493_1_gram67_checked

private def box30493_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram64_right.bind (run row30493Orientation.signs 17 0xa185a7b3a5b321533120a3b8b85321538160b3758073875386536352605275325032))).map Grid.toRows)
private def box30493_1_gram68_run0 : Option (Grid 12) := box30493_1_gram68_run0Rows.map Grid.ofRows
private theorem box30493_1_gram68_run0_eq : (box30493_1_gram64_right.bind (run row30493Orientation.signs 17 0xa185a7b3a5b321533120a3b8b85321538160b3758073875386536352605275325032)) = box30493_1_gram68_run0 := by decide +kernel

private theorem box30493_1_gram68_run : box30493_1_gram64_right.bind (run row30493Orientation.signs 17 0xa185a7b3a5b321533120a3b8b85321538160b3758073875386536352605275325032) = box30493_1_gram68_run0 :=
  box30493_1_gram68_run0_eq

private def box30493_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram68_run0 0 0 2 3 (91805680148251) false).map Grid.toRows)
private def box30493_1_gram68_left : Option (Grid 12) := box30493_1_gram68_leftRows.map Grid.ofRows
private theorem box30493_1_gram68_left_eq : splitChild? row30493Orientation.signs box30493_1_gram68_run0 0 0 2 3 (91805680148251) false = box30493_1_gram68_left := by decide +kernel

private def box30493_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram68_run0 0 0 2 3 (91805680148251) true).map Grid.toRows)
private def box30493_1_gram68_right : Option (Grid 12) := box30493_1_gram68_rightRows.map Grid.ofRows
private theorem box30493_1_gram68_right_eq : splitChild? row30493Orientation.signs box30493_1_gram68_run0 0 0 2 3 (91805680148251) true = box30493_1_gram68_right := by decide +kernel

private def box30493_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram68_left.bind (run row30493Orientation.signs 31 0xb8a0b8608650b0a8a076a0837632a761a061a04176314031a6b0a680765071203120a3b8b375b075a0838073215363526052753270325032a04140313120))).map Grid.toRows)
private def box30493_1_gram69_run0 : Option (Grid 12) := box30493_1_gram69_run0Rows.map Grid.ofRows
private theorem box30493_1_gram69_run0_eq : (box30493_1_gram68_left.bind (run row30493Orientation.signs 31 0xb8a0b8608650b0a8a076a0837632a761a061a04176314031a6b0a680765071203120a3b8b375b075a0838073215363526052753270325032a04140313120)) = box30493_1_gram69_run0 := by decide +kernel

private theorem box30493_1_gram69_run : box30493_1_gram68_left.bind (run row30493Orientation.signs 31 0xb8a0b8608650b0a8a076a0837632a761a061a04176314031a6b0a680765071203120a3b8b375b075a0838073215363526052753270325032a04140313120) = box30493_1_gram69_run0 :=
  box30493_1_gram69_run0_eq

def box30493_1_gram69 : Tree 12 := .close 31 0xb8a0b8608650b0a8a076a0837632a761a061a04176314031a6b0a680765071203120a3b8b375b075a0838073215363526052753270325032a04140313120
private theorem box30493_1_gram69_checked : box30493_1_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram68_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram69_run (by decide +kernel)

private def box30493_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram68_right.bind (run row30493Orientation.signs 27 0xa0b6a086a6b3a063a680a3b8a061a0414031a6b0a680b8603120b375b075a08380738653215363526052753270325032a04140313120))).map Grid.toRows)
private def box30493_1_gram70_run0 : Option (Grid 12) := box30493_1_gram70_run0Rows.map Grid.ofRows
private theorem box30493_1_gram70_run0_eq : (box30493_1_gram68_right.bind (run row30493Orientation.signs 27 0xa0b6a086a6b3a063a680a3b8a061a0414031a6b0a680b8603120b375b075a08380738653215363526052753270325032a04140313120)) = box30493_1_gram70_run0 := by decide +kernel

private theorem box30493_1_gram70_run : box30493_1_gram68_right.bind (run row30493Orientation.signs 27 0xa0b6a086a6b3a063a680a3b8a061a0414031a6b0a680b8603120b375b075a08380738653215363526052753270325032a04140313120) = box30493_1_gram70_run0 :=
  box30493_1_gram70_run0_eq

def box30493_1_gram70 : Tree 12 := .close 27 0xa0b6a086a6b3a063a680a3b8a061a0414031a6b0a680b8603120b375b075a08380738653215363526052753270325032a04140313120
private theorem box30493_1_gram70_checked : box30493_1_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram68_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram70_run (by decide +kernel)

def box30493_1_gram68 : Tree 12 := .split 17 0xa185a7b3a5b321533120a3b8b85321538160b3758073875386536352605275325032 2 3 (91805680148251) box30493_1_gram69 box30493_1_gram70
private theorem box30493_1_gram68_checked : box30493_1_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram64_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram68_run box30493_1_gram68_left_eq box30493_1_gram68_right_eq box30493_1_gram69_checked box30493_1_gram70_checked

def box30493_1_gram64 : Tree 12 := .split 0 0x0 3 5 (-97738368295839) box30493_1_gram65 box30493_1_gram68
private theorem box30493_1_gram64_checked : box30493_1_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram63_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram64_run box30493_1_gram64_left_eq box30493_1_gram64_right_eq box30493_1_gram65_checked box30493_1_gram68_checked

private def box30493_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram63_right.bind (run row30493Orientation.signs 11 0x64106072403176507120312021537632703250322130))).map Grid.toRows)
private def box30493_1_gram71_run0 : Option (Grid 12) := box30493_1_gram71_run0Rows.map Grid.ofRows
private theorem box30493_1_gram71_run0_eq : (box30493_1_gram63_right.bind (run row30493Orientation.signs 11 0x64106072403176507120312021537632703250322130)) = box30493_1_gram71_run0 := by decide +kernel

private theorem box30493_1_gram71_run : box30493_1_gram63_right.bind (run row30493Orientation.signs 11 0x64106072403176507120312021537632703250322130) = box30493_1_gram71_run0 :=
  box30493_1_gram71_run0_eq

private def box30493_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram71_run0 0 0 3 5 (-97738368295839) false).map Grid.toRows)
private def box30493_1_gram71_left : Option (Grid 12) := box30493_1_gram71_leftRows.map Grid.ofRows
private theorem box30493_1_gram71_left_eq : splitChild? row30493Orientation.signs box30493_1_gram71_run0 0 0 3 5 (-97738368295839) false = box30493_1_gram71_left := by decide +kernel

private def box30493_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram71_run0 0 0 3 5 (-97738368295839) true).map Grid.toRows)
private def box30493_1_gram71_right : Option (Grid 12) := box30493_1_gram71_rightRows.map Grid.ofRows
private theorem box30493_1_gram71_right_eq : splitChild? row30493Orientation.signs box30493_1_gram71_run0 0 0 3 5 (-97738368295839) true = box30493_1_gram71_right := by decide +kernel

private def box30493_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram71_left.bind (run row30493Orientation.signs 32 0xa3b5a385b375a5b3a583756276b1a3b1b371b361b560b160a3b8b375b075b1a4a184607284517631b480b860b560816084bab07560727562b86086507650b45031205496b0758073875361532153635295325032))).map Grid.toRows)
private def box30493_1_gram72_run0 : Option (Grid 12) := box30493_1_gram72_run0Rows.map Grid.ofRows
private theorem box30493_1_gram72_run0_eq : (box30493_1_gram71_left.bind (run row30493Orientation.signs 32 0xa3b5a385b375a5b3a583756276b1a3b1b371b361b560b160a3b8b375b075b1a4a184607284517631b480b860b560816084bab07560727562b86086507650b45031205496b0758073875361532153635295325032)) = box30493_1_gram72_run0 := by decide +kernel

private def box30493_1_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram72_run0.bind (run row30493Orientation.signs 10 0xa3b5a385b375a5b3a583756276b1a3b1b371b361))).map Grid.toRows)
private def box30493_1_gram72_run32 : Option (Grid 12) := box30493_1_gram72_run32Rows.map Grid.ofRows
private theorem box30493_1_gram72_run32_eq : (box30493_1_gram72_run0.bind (run row30493Orientation.signs 10 0xa3b5a385b375a5b3a583756276b1a3b1b371b361)) = box30493_1_gram72_run32 := by decide +kernel

private theorem box30493_1_gram72_run : box30493_1_gram71_left.bind (run row30493Orientation.signs 42 0xa3b5a385b375a5b3a583756276b1a3b1b371b361b560b160a3b8b375b075b1a4a184607284517631b480b860b560816084bab07560727562b86086507650b45031205496b0758073875361532153635295325032) = box30493_1_gram72_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0xa3b5a385b375a5b3a583756276b1a3b1b371b361b560b160a3b8b375b075b1a4a184607284517631b480b860b560816084bab07560727562b86086507650b45031205496b0758073875361532153635295325032 box30493_1_gram72_run0_eq (box30493_1_gram72_run32_eq)

def box30493_1_gram72 : Tree 12 := .close 42 0xa3b5a385b375a5b3a583756276b1a3b1b371b361b560b160a3b8b375b075b1a4a184607284517631b480b860b560816084bab07560727562b86086507650b45031205496b0758073875361532153635295325032
private theorem box30493_1_gram72_checked : box30493_1_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram71_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram72_run (by decide +kernel)

private def box30493_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram71_right.bind (run row30493Orientation.signs 3 0xb853b3756352))).map Grid.toRows)
private def box30493_1_gram73_run0 : Option (Grid 12) := box30493_1_gram73_run0Rows.map Grid.ofRows
private theorem box30493_1_gram73_run0_eq : (box30493_1_gram71_right.bind (run row30493Orientation.signs 3 0xb853b3756352)) = box30493_1_gram73_run0 := by decide +kernel

private theorem box30493_1_gram73_run : box30493_1_gram71_right.bind (run row30493Orientation.signs 3 0xb853b3756352) = box30493_1_gram73_run0 :=
  box30493_1_gram73_run0_eq

private def box30493_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram73_run0 0 0 2 3 (103671056443423) false).map Grid.toRows)
private def box30493_1_gram73_left : Option (Grid 12) := box30493_1_gram73_leftRows.map Grid.ofRows
private theorem box30493_1_gram73_left_eq : splitChild? row30493Orientation.signs box30493_1_gram73_run0 0 0 2 3 (103671056443423) false = box30493_1_gram73_left := by decide +kernel

private def box30493_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram73_run0 0 0 2 3 (103671056443423) true).map Grid.toRows)
private def box30493_1_gram73_right : Option (Grid 12) := box30493_1_gram73_rightRows.map Grid.ofRows
private theorem box30493_1_gram73_right_eq : splitChild? row30493Orientation.signs box30493_1_gram73_run0 0 0 2 3 (103671056443423) true = box30493_1_gram73_right := by decide +kernel

private def box30493_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram73_left.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3b860b560b1608160a3b8b496a185b375b075a5b3b95360727632b860b56081608650a3b8b375b0758073956387536072765263527632753270325032))).map Grid.toRows)
private def box30493_1_gram74_run0 : Option (Grid 12) := box30493_1_gram74_run0Rows.map Grid.ofRows
private theorem box30493_1_gram74_run0_eq : (box30493_1_gram73_left.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3b860b560b1608160a3b8b496a185b375b075a5b3b95360727632b860b56081608650a3b8b375b0758073956387536072765263527632753270325032)) = box30493_1_gram74_run0 := by decide +kernel

private def box30493_1_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram74_run0.bind (run row30493Orientation.signs 3 0x821081baa185))).map Grid.toRows)
private def box30493_1_gram74_run32 : Option (Grid 12) := box30493_1_gram74_run32Rows.map Grid.ofRows
private theorem box30493_1_gram74_run32_eq : (box30493_1_gram74_run0.bind (run row30493Orientation.signs 3 0x821081baa185)) = box30493_1_gram74_run32 := by decide +kernel

private theorem box30493_1_gram74_run : box30493_1_gram73_left.bind (run row30493Orientation.signs 35 0x821081baa185b1a4a5b3b860b560b1608160a3b8b496a185b375b075a5b3b95360727632b860b56081608650a3b8b375b0758073956387536072765263527632753270325032) = box30493_1_gram74_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x821081baa185b1a4a5b3b860b560b1608160a3b8b496a185b375b075a5b3b95360727632b860b56081608650a3b8b375b0758073956387536072765263527632753270325032 box30493_1_gram74_run0_eq (box30493_1_gram74_run32_eq)

def box30493_1_gram74 : Tree 12 := .close 35 0x821081baa185b1a4a5b3b860b560b1608160a3b8b496a185b375b075a5b3b95360727632b860b56081608650a3b8b375b0758073956387536072765263527632753270325032
private theorem box30493_1_gram74_checked : box30493_1_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram73_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram74_run (by decide +kernel)

private def box30493_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram73_right.bind (run row30493Orientation.signs 32 0xb1636153637276b1b3717631b16071b5b075b1a4a184b480b860b560816084bab496b975b07597838073507398538753615360727562763295714031b860865087207120312064109175b0759783807350738753215360727562635298327632953270325032403121303120))).map Grid.toRows)
private def box30493_1_gram75_run0 : Option (Grid 12) := box30493_1_gram75_run0Rows.map Grid.ofRows
private theorem box30493_1_gram75_run0_eq : (box30493_1_gram73_right.bind (run row30493Orientation.signs 32 0xb1636153637276b1b3717631b16071b5b075b1a4a184b480b860b560816084bab496b975b07597838073507398538753615360727562763295714031b860865087207120312064109175b0759783807350738753215360727562635298327632953270325032403121303120)) = box30493_1_gram75_run0 := by decide +kernel

private def box30493_1_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram75_run0.bind (run row30493Orientation.signs 22 0xb1636153637276b1b3717631b16071b5b075b1a4a184b480b860b560816084bab496b975b075978380735073))).map Grid.toRows)
private def box30493_1_gram75_run32 : Option (Grid 12) := box30493_1_gram75_run32Rows.map Grid.ofRows
private theorem box30493_1_gram75_run32_eq : (box30493_1_gram75_run0.bind (run row30493Orientation.signs 22 0xb1636153637276b1b3717631b16071b5b075b1a4a184b480b860b560816084bab496b975b075978380735073)) = box30493_1_gram75_run32 := by decide +kernel

private theorem box30493_1_gram75_run : box30493_1_gram73_right.bind (run row30493Orientation.signs 54 0xb1636153637276b1b3717631b16071b5b075b1a4a184b480b860b560816084bab496b975b07597838073507398538753615360727562763295714031b860865087207120312064109175b0759783807350738753215360727562635298327632953270325032403121303120) = box30493_1_gram75_run32 :=
  run_from_eq row30493Orientation.signs 32 22 0xb1636153637276b1b3717631b16071b5b075b1a4a184b480b860b560816084bab496b975b07597838073507398538753615360727562763295714031b860865087207120312064109175b0759783807350738753215360727562635298327632953270325032403121303120 box30493_1_gram75_run0_eq (box30493_1_gram75_run32_eq)

def box30493_1_gram75 : Tree 12 := .close 54 0xb1636153637276b1b3717631b16071b5b075b1a4a184b480b860b560816084bab496b975b07597838073507398538753615360727562763295714031b860865087207120312064109175b0759783807350738753215360727562635298327632953270325032403121303120
private theorem box30493_1_gram75_checked : box30493_1_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram73_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram75_run (by decide +kernel)

def box30493_1_gram73 : Tree 12 := .split 3 0xb853b3756352 2 3 (103671056443423) box30493_1_gram74 box30493_1_gram75
private theorem box30493_1_gram73_checked : box30493_1_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram71_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram73_run box30493_1_gram73_left_eq box30493_1_gram73_right_eq box30493_1_gram74_checked box30493_1_gram75_checked

def box30493_1_gram71 : Tree 12 := .split 11 0x64106072403176507120312021537632703250322130 3 5 (-97738368295839) box30493_1_gram72 box30493_1_gram73
private theorem box30493_1_gram71_checked : box30493_1_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram63_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram71_run box30493_1_gram71_left_eq box30493_1_gram71_right_eq box30493_1_gram72_checked box30493_1_gram73_checked

def box30493_1_gram63 : Tree 12 := .split 0 0x0 2 3 (97738368295837) box30493_1_gram64 box30493_1_gram71
private theorem box30493_1_gram63_checked : box30493_1_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram62_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram63_run box30493_1_gram63_left_eq box30493_1_gram63_right_eq box30493_1_gram64_checked box30493_1_gram71_checked

private theorem box30493_1_gram76_run : box30493_1_gram62_right.bind (run row30493Orientation.signs 0 0x0) = box30493_1_gram62_right :=
  run_from_zero row30493Orientation.signs 0 box30493_1_gram62_right

private def box30493_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram62_right 0 0 2 3 (97738368295837) false).map Grid.toRows)
private def box30493_1_gram76_left : Option (Grid 12) := box30493_1_gram76_leftRows.map Grid.ofRows
private theorem box30493_1_gram76_left_eq : splitChild? row30493Orientation.signs box30493_1_gram62_right 0 0 2 3 (97738368295837) false = box30493_1_gram76_left := by decide +kernel

private def box30493_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram62_right 0 0 2 3 (97738368295837) true).map Grid.toRows)
private def box30493_1_gram76_right : Option (Grid 12) := box30493_1_gram76_rightRows.map Grid.ofRows
private theorem box30493_1_gram76_right_eq : splitChild? row30493Orientation.signs box30493_1_gram62_right 0 0 2 3 (97738368295837) true = box30493_1_gram76_right := by decide +kernel

private def box30493_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram76_left.bind (run row30493Orientation.signs 2 0xb3757032))).map Grid.toRows)
private def box30493_1_gram77_run0 : Option (Grid 12) := box30493_1_gram77_run0Rows.map Grid.ofRows
private theorem box30493_1_gram77_run0_eq : (box30493_1_gram76_left.bind (run row30493Orientation.signs 2 0xb3757032)) = box30493_1_gram77_run0 := by decide +kernel

private theorem box30493_1_gram77_run : box30493_1_gram76_left.bind (run row30493Orientation.signs 2 0xb3757032) = box30493_1_gram77_run0 :=
  box30493_1_gram77_run0_eq

private def box30493_1_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram77_run0 0 0 3 5 (-74007615705497) false).map Grid.toRows)
private def box30493_1_gram77_left : Option (Grid 12) := box30493_1_gram77_leftRows.map Grid.ofRows
private theorem box30493_1_gram77_left_eq : splitChild? row30493Orientation.signs box30493_1_gram77_run0 0 0 3 5 (-74007615705497) false = box30493_1_gram77_left := by decide +kernel

private def box30493_1_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram77_run0 0 0 3 5 (-74007615705497) true).map Grid.toRows)
private def box30493_1_gram77_right : Option (Grid 12) := box30493_1_gram77_rightRows.map Grid.ofRows
private theorem box30493_1_gram77_right_eq : splitChild? row30493Orientation.signs box30493_1_gram77_run0 0 0 3 5 (-74007615705497) true = box30493_1_gram77_right := by decide +kernel

private def box30493_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram77_left.bind (run row30493Orientation.signs 32 0x861081ba81b5a185b175a5b3b1a3b8a0a3b8b1a8a061a6b0b8a0a051a680a185a5b3a083b07281207120a3b8b853b253215381603120b375b075807387538653825321536352605275325032))).map Grid.toRows)
private def box30493_1_gram78_run0 : Option (Grid 12) := box30493_1_gram78_run0Rows.map Grid.ofRows
private theorem box30493_1_gram78_run0_eq : (box30493_1_gram77_left.bind (run row30493Orientation.signs 32 0x861081ba81b5a185b175a5b3b1a3b8a0a3b8b1a8a061a6b0b8a0a051a680a185a5b3a083b07281207120a3b8b853b253215381603120b375b075807387538653825321536352605275325032)) = box30493_1_gram78_run0 := by decide +kernel

private def box30493_1_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram78_run0.bind (run row30493Orientation.signs 6 0x861081ba81b5a185b175a5b3))).map Grid.toRows)
private def box30493_1_gram78_run32 : Option (Grid 12) := box30493_1_gram78_run32Rows.map Grid.ofRows
private theorem box30493_1_gram78_run32_eq : (box30493_1_gram78_run0.bind (run row30493Orientation.signs 6 0x861081ba81b5a185b175a5b3)) = box30493_1_gram78_run32 := by decide +kernel

private theorem box30493_1_gram78_run : box30493_1_gram77_left.bind (run row30493Orientation.signs 38 0x861081ba81b5a185b175a5b3b1a3b8a0a3b8b1a8a061a6b0b8a0a051a680a185a5b3a083b07281207120a3b8b853b253215381603120b375b075807387538653825321536352605275325032) = box30493_1_gram78_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x861081ba81b5a185b175a5b3b1a3b8a0a3b8b1a8a061a6b0b8a0a051a680a185a5b3a083b07281207120a3b8b853b253215381603120b375b075807387538653825321536352605275325032 box30493_1_gram78_run0_eq (box30493_1_gram78_run32_eq)

def box30493_1_gram78 : Tree 12 := .close 38 0x861081ba81b5a185b175a5b3b1a3b8a0a3b8b1a8a061a6b0b8a0a051a680a185a5b3a083b07281207120a3b8b853b253215381603120b375b075807387538653825321536352605275325032
private theorem box30493_1_gram78_checked : box30493_1_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram77_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram78_run (by decide +kernel)

private def box30493_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram77_right.bind (run row30493Orientation.signs 32 0xa194a982a280a160a0b8b0a8a2b76185a061a6b086b0b8a0a7608160a076a6b3a051a6b0a680a18561859175a7b3a5b3b072a051816071608120a3b8a1856185a5b3b85398539753b253816021508120a3b8b375b07580739563b8538753865376538253215363526052953275325032))).map Grid.toRows)
private def box30493_1_gram79_run0 : Option (Grid 12) := box30493_1_gram79_run0Rows.map Grid.ofRows
private theorem box30493_1_gram79_run0_eq : (box30493_1_gram77_right.bind (run row30493Orientation.signs 32 0xa194a982a280a160a0b8b0a8a2b76185a061a6b086b0b8a0a7608160a076a6b3a051a6b0a680a18561859175a7b3a5b3b072a051816071608120a3b8a1856185a5b3b85398539753b253816021508120a3b8b375b07580739563b8538753865376538253215363526052953275325032)) = box30493_1_gram79_run0 := by decide +kernel

private def box30493_1_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram79_run0.bind (run row30493Orientation.signs 24 0xa194a982a280a160a0b8b0a8a2b76185a061a6b086b0b8a0a7608160a076a6b3a051a6b0a680a18561859175a7b3a5b3))).map Grid.toRows)
private def box30493_1_gram79_run32 : Option (Grid 12) := box30493_1_gram79_run32Rows.map Grid.ofRows
private theorem box30493_1_gram79_run32_eq : (box30493_1_gram79_run0.bind (run row30493Orientation.signs 24 0xa194a982a280a160a0b8b0a8a2b76185a061a6b086b0b8a0a7608160a076a6b3a051a6b0a680a18561859175a7b3a5b3)) = box30493_1_gram79_run32 := by decide +kernel

private theorem box30493_1_gram79_run : box30493_1_gram77_right.bind (run row30493Orientation.signs 56 0xa194a982a280a160a0b8b0a8a2b76185a061a6b086b0b8a0a7608160a076a6b3a051a6b0a680a18561859175a7b3a5b3b072a051816071608120a3b8a1856185a5b3b85398539753b253816021508120a3b8b375b07580739563b8538753865376538253215363526052953275325032) = box30493_1_gram79_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0xa194a982a280a160a0b8b0a8a2b76185a061a6b086b0b8a0a7608160a076a6b3a051a6b0a680a18561859175a7b3a5b3b072a051816071608120a3b8a1856185a5b3b85398539753b253816021508120a3b8b375b07580739563b8538753865376538253215363526052953275325032 box30493_1_gram79_run0_eq (box30493_1_gram79_run32_eq)

def box30493_1_gram79 : Tree 12 := .close 56 0xa194a982a280a160a0b8b0a8a2b76185a061a6b086b0b8a0a7608160a076a6b3a051a6b0a680a18561859175a7b3a5b3b072a051816071608120a3b8a1856185a5b3b85398539753b253816021508120a3b8b375b07580739563b8538753865376538253215363526052953275325032
private theorem box30493_1_gram79_checked : box30493_1_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram77_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram79_run (by decide +kernel)

def box30493_1_gram77 : Tree 12 := .split 2 0xb3757032 3 5 (-74007615705497) box30493_1_gram78 box30493_1_gram79
private theorem box30493_1_gram77_checked : box30493_1_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram76_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram77_run box30493_1_gram77_left_eq box30493_1_gram77_right_eq box30493_1_gram78_checked box30493_1_gram79_checked

private def box30493_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram76_right.bind (run row30493Orientation.signs 5 0x40313120b37521537032))).map Grid.toRows)
private def box30493_1_gram80_run0 : Option (Grid 12) := box30493_1_gram80_run0Rows.map Grid.ofRows
private theorem box30493_1_gram80_run0_eq : (box30493_1_gram76_right.bind (run row30493Orientation.signs 5 0x40313120b37521537032)) = box30493_1_gram80_run0 := by decide +kernel

private theorem box30493_1_gram80_run : box30493_1_gram76_right.bind (run row30493Orientation.signs 5 0x40313120b37521537032) = box30493_1_gram80_run0 :=
  box30493_1_gram80_run0_eq

private def box30493_1_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram80_run0 0 0 3 5 (-74007615705497) false).map Grid.toRows)
private def box30493_1_gram80_left : Option (Grid 12) := box30493_1_gram80_leftRows.map Grid.ofRows
private theorem box30493_1_gram80_left_eq : splitChild? row30493Orientation.signs box30493_1_gram80_run0 0 0 3 5 (-74007615705497) false = box30493_1_gram80_left := by decide +kernel

private def box30493_1_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram80_run0 0 0 3 5 (-74007615705497) true).map Grid.toRows)
private def box30493_1_gram80_right : Option (Grid 12) := box30493_1_gram80_rightRows.map Grid.ofRows
private theorem box30493_1_gram80_right_eq : splitChild? row30493Orientation.signs box30493_1_gram80_run0 0 0 3 5 (-74007615705497) true = box30493_1_gram80_right := by decide +kernel

private def box30493_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram80_left.bind (run row30493Orientation.signs 32 0xa185a5b3a3b1a581b371712081baa3b871b5a185b1a4b8a0b48084bab496a5b3a083b15381532153a0414031712031206410a3b8a185a5b3b953b853815361532153403181603120a3b8b375b07580739563b8538753215363526052953275325032))).map Grid.toRows)
private def box30493_1_gram81_run0 : Option (Grid 12) := box30493_1_gram81_run0Rows.map Grid.ofRows
private theorem box30493_1_gram81_run0_eq : (box30493_1_gram80_left.bind (run row30493Orientation.signs 32 0xa185a5b3a3b1a581b371712081baa3b871b5a185b1a4b8a0b48084bab496a5b3a083b15381532153a0414031712031206410a3b8a185a5b3b953b853815361532153403181603120a3b8b375b07580739563b8538753215363526052953275325032)) = box30493_1_gram81_run0 := by decide +kernel

private def box30493_1_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram81_run0.bind (run row30493Orientation.signs 17 0xa185a5b3a3b1a581b371712081baa3b871b5a185b1a4b8a0b48084bab496a5b3a083))).map Grid.toRows)
private def box30493_1_gram81_run32 : Option (Grid 12) := box30493_1_gram81_run32Rows.map Grid.ofRows
private theorem box30493_1_gram81_run32_eq : (box30493_1_gram81_run0.bind (run row30493Orientation.signs 17 0xa185a5b3a3b1a581b371712081baa3b871b5a185b1a4b8a0b48084bab496a5b3a083)) = box30493_1_gram81_run32 := by decide +kernel

private theorem box30493_1_gram81_run : box30493_1_gram80_left.bind (run row30493Orientation.signs 49 0xa185a5b3a3b1a581b371712081baa3b871b5a185b1a4b8a0b48084bab496a5b3a083b15381532153a0414031712031206410a3b8a185a5b3b953b853815361532153403181603120a3b8b375b07580739563b8538753215363526052953275325032) = box30493_1_gram81_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0xa185a5b3a3b1a581b371712081baa3b871b5a185b1a4b8a0b48084bab496a5b3a083b15381532153a0414031712031206410a3b8a185a5b3b953b853815361532153403181603120a3b8b375b07580739563b8538753215363526052953275325032 box30493_1_gram81_run0_eq (box30493_1_gram81_run32_eq)

def box30493_1_gram81 : Tree 12 := .close 49 0xa185a5b3a3b1a581b371712081baa3b871b5a185b1a4b8a0b48084bab496a5b3a083b15381532153a0414031712031206410a3b8a185a5b3b953b853815361532153403181603120a3b8b375b07580739563b8538753215363526052953275325032
private theorem box30493_1_gram81_checked : box30493_1_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram80_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram81_run (by decide +kernel)

private def box30493_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram80_right.bind (run row30493Orientation.signs 32 0x81baa185b1a4a5b3b48084baa3b8b496a185a5b3b953b853b153b0724051816081206410a3b8b37580739563b85387538653b2538253615321536352605275325032))).map Grid.toRows)
private def box30493_1_gram82_run0 : Option (Grid 12) := box30493_1_gram82_run0Rows.map Grid.ofRows
private theorem box30493_1_gram82_run0_eq : (box30493_1_gram80_right.bind (run row30493Orientation.signs 32 0x81baa185b1a4a5b3b48084baa3b8b496a185a5b3b953b853b153b0724051816081206410a3b8b37580739563b85387538653b2538253615321536352605275325032)) = box30493_1_gram82_run0 := by decide +kernel

private def box30493_1_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram82_run0.bind (run row30493Orientation.signs 1 0x81ba))).map Grid.toRows)
private def box30493_1_gram82_run32 : Option (Grid 12) := box30493_1_gram82_run32Rows.map Grid.ofRows
private theorem box30493_1_gram82_run32_eq : (box30493_1_gram82_run0.bind (run row30493Orientation.signs 1 0x81ba)) = box30493_1_gram82_run32 := by decide +kernel

private theorem box30493_1_gram82_run : box30493_1_gram80_right.bind (run row30493Orientation.signs 33 0x81baa185b1a4a5b3b48084baa3b8b496a185a5b3b953b853b153b0724051816081206410a3b8b37580739563b85387538653b2538253615321536352605275325032) = box30493_1_gram82_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x81baa185b1a4a5b3b48084baa3b8b496a185a5b3b953b853b153b0724051816081206410a3b8b37580739563b85387538653b2538253615321536352605275325032 box30493_1_gram82_run0_eq (box30493_1_gram82_run32_eq)

def box30493_1_gram82 : Tree 12 := .close 33 0x81baa185b1a4a5b3b48084baa3b8b496a185a5b3b953b853b153b0724051816081206410a3b8b37580739563b85387538653b2538253615321536352605275325032
private theorem box30493_1_gram82_checked : box30493_1_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram80_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram82_run (by decide +kernel)

def box30493_1_gram80 : Tree 12 := .split 5 0x40313120b37521537032 3 5 (-74007615705497) box30493_1_gram81 box30493_1_gram82
private theorem box30493_1_gram80_checked : box30493_1_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram76_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram80_run box30493_1_gram80_left_eq box30493_1_gram80_right_eq box30493_1_gram81_checked box30493_1_gram82_checked

def box30493_1_gram76 : Tree 12 := .split 0 0x0 2 3 (97738368295837) box30493_1_gram77 box30493_1_gram80
private theorem box30493_1_gram76_checked : box30493_1_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram62_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram76_run box30493_1_gram76_left_eq box30493_1_gram76_right_eq box30493_1_gram77_checked box30493_1_gram80_checked

def box30493_1_gram62 : Tree 12 := .split 7 0xb36087203120b075215370325032 3 5 (-85872992000668) box30493_1_gram63 box30493_1_gram76
theorem box30493_1_gram62_checked : box30493_1_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram62_run box30493_1_gram62_left_eq box30493_1_gram62_right_eq box30493_1_gram63_checked box30493_1_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
