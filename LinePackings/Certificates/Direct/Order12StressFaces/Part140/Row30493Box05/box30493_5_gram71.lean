module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

/-! # Gram checks for row 30493 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_5_gram71_run : box30493_5_gram70_left.bind (run row30493Orientation.signs 0 0x0) = box30493_5_gram70_left :=
  run_from_zero row30493Orientation.signs 0 box30493_5_gram70_left

private def box30493_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram70_left 0 0 2 3 (100805217387496) false).map Grid.toRows)
private def box30493_5_gram71_left : Option (Grid 12) := box30493_5_gram71_leftRows.map Grid.ofRows
private theorem box30493_5_gram71_left_eq : splitChild? row30493Orientation.signs box30493_5_gram70_left 0 0 2 3 (100805217387496) false = box30493_5_gram71_left := by decide +kernel

private def box30493_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram70_left 0 0 2 3 (100805217387496) true).map Grid.toRows)
private def box30493_5_gram71_right : Option (Grid 12) := box30493_5_gram71_rightRows.map Grid.ofRows
private theorem box30493_5_gram71_right_eq : splitChild? row30493Orientation.signs box30493_5_gram70_left 0 0 2 3 (100805217387496) true = box30493_5_gram71_right := by decide +kernel

private def box30493_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram71_left.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
private def box30493_5_gram72_run0 : Option (Grid 12) := box30493_5_gram72_run0Rows.map Grid.ofRows
private theorem box30493_5_gram72_run0_eq : (box30493_5_gram71_left.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_5_gram72_run0 := by decide +kernel

private theorem box30493_5_gram72_run : box30493_5_gram71_left.bind (run row30493Orientation.signs 2 0x87207032) = box30493_5_gram72_run0 :=
  box30493_5_gram72_run0_eq

private def box30493_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram72_run0 0 0 3 5 (-100805217387497) false).map Grid.toRows)
private def box30493_5_gram72_left : Option (Grid 12) := box30493_5_gram72_leftRows.map Grid.ofRows
private theorem box30493_5_gram72_left_eq : splitChild? row30493Orientation.signs box30493_5_gram72_run0 0 0 3 5 (-100805217387497) false = box30493_5_gram72_left := by decide +kernel

private def box30493_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram72_run0 0 0 3 5 (-100805217387497) true).map Grid.toRows)
private def box30493_5_gram72_right : Option (Grid 12) := box30493_5_gram72_rightRows.map Grid.ofRows
private theorem box30493_5_gram72_right_eq : splitChild? row30493Orientation.signs box30493_5_gram72_run0 0 0 3 5 (-100805217387497) true = box30493_5_gram72_right := by decide +kernel

private def box30493_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram72_left.bind (run row30493Orientation.signs 21 0x5496b8606410b07550614031615343926072756276324231865076503120807387532153635295325032))).map Grid.toRows)
private def box30493_5_gram73_run0 : Option (Grid 12) := box30493_5_gram73_run0Rows.map Grid.ofRows
private theorem box30493_5_gram73_run0_eq : (box30493_5_gram72_left.bind (run row30493Orientation.signs 21 0x5496b8606410b07550614031615343926072756276324231865076503120807387532153635295325032)) = box30493_5_gram73_run0 := by decide +kernel

private theorem box30493_5_gram73_run : box30493_5_gram72_left.bind (run row30493Orientation.signs 21 0x5496b8606410b07550614031615343926072756276324231865076503120807387532153635295325032) = box30493_5_gram73_run0 :=
  box30493_5_gram73_run0_eq

private def box30493_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram73_run0 0 0 2 3 (94960812876795) false).map Grid.toRows)
private def box30493_5_gram73_left : Option (Grid 12) := box30493_5_gram73_leftRows.map Grid.ofRows
private theorem box30493_5_gram73_left_eq : splitChild? row30493Orientation.signs box30493_5_gram73_run0 0 0 2 3 (94960812876795) false = box30493_5_gram73_left := by decide +kernel

private def box30493_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram73_run0 0 0 2 3 (94960812876795) true).map Grid.toRows)
private def box30493_5_gram73_right : Option (Grid 12) := box30493_5_gram73_rightRows.map Grid.ofRows
private theorem box30493_5_gram73_right_eq : splitChild? row30493Orientation.signs box30493_5_gram73_run0 0 0 2 3 (94960812876795) true = box30493_5_gram73_right := by decide +kernel

private def box30493_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram73_left.bind (run row30493Orientation.signs 32 0xb8a0b860607276b1b061a0414085b1a4a1b3a083b48084baa3b8b1a8b375b075a1848173b860b560b16081608650b450712084bab0758073875360727562763270325032b450))).map Grid.toRows)
private def box30493_5_gram74_run0 : Option (Grid 12) := box30493_5_gram74_run0Rows.map Grid.ofRows
private theorem box30493_5_gram74_run0_eq : (box30493_5_gram73_left.bind (run row30493Orientation.signs 32 0xb8a0b860607276b1b061a0414085b1a4a1b3a083b48084baa3b8b1a8b375b075a1848173b860b560b16081608650b450712084bab0758073875360727562763270325032b450)) = box30493_5_gram74_run0 := by decide +kernel

private def box30493_5_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram74_run0.bind (run row30493Orientation.signs 3 0xb8a0b8606072))).map Grid.toRows)
private def box30493_5_gram74_run32 : Option (Grid 12) := box30493_5_gram74_run32Rows.map Grid.ofRows
private theorem box30493_5_gram74_run32_eq : (box30493_5_gram74_run0.bind (run row30493Orientation.signs 3 0xb8a0b8606072)) = box30493_5_gram74_run32 := by decide +kernel

private theorem box30493_5_gram74_run : box30493_5_gram73_left.bind (run row30493Orientation.signs 35 0xb8a0b860607276b1b061a0414085b1a4a1b3a083b48084baa3b8b1a8b375b075a1848173b860b560b16081608650b450712084bab0758073875360727562763270325032b450) = box30493_5_gram74_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0xb8a0b860607276b1b061a0414085b1a4a1b3a083b48084baa3b8b1a8b375b075a1848173b860b560b16081608650b450712084bab0758073875360727562763270325032b450 box30493_5_gram74_run0_eq (box30493_5_gram74_run32_eq)

def box30493_5_gram74 : Tree 12 := .close 35 0xb8a0b860607276b1b061a0414085b1a4a1b3a083b48084baa3b8b1a8b375b075a1848173b860b560b16081608650b450712084bab0758073875360727562763270325032b450
private theorem box30493_5_gram74_checked : box30493_5_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram73_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram74_run (by decide +kernel)

private def box30493_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram73_right.bind (run row30493Orientation.signs 32 0xb0a8b075a0845084a054a583a073a3b140515480b860b560b1608650845084baa3b8b1a85497b475b375b075a18481738073875374926072756276325471506174314231b860b5608160865084507450743071203120431084ba5496b07580738753615321534392607275626352763295327032503242314031b4503120))).map Grid.toRows)
private def box30493_5_gram75_run0 : Option (Grid 12) := box30493_5_gram75_run0Rows.map Grid.ofRows
private theorem box30493_5_gram75_run0_eq : (box30493_5_gram73_right.bind (run row30493Orientation.signs 32 0xb0a8b075a0845084a054a583a073a3b140515480b860b560b1608650845084baa3b8b1a85497b475b375b075a18481738073875374926072756276325471506174314231b860b5608160865084507450743071203120431084ba5496b07580738753615321534392607275626352763295327032503242314031b4503120)) = box30493_5_gram75_run0 := by decide +kernel

private def box30493_5_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram75_run0.bind (run row30493Orientation.signs 31 0xb0a8b075a0845084a054a583a073a3b140515480b860b560b1608650845084baa3b8b1a85497b475b375b075a18481738073875374926072756276325471))).map Grid.toRows)
private def box30493_5_gram75_run32 : Option (Grid 12) := box30493_5_gram75_run32Rows.map Grid.ofRows
private theorem box30493_5_gram75_run32_eq : (box30493_5_gram75_run0.bind (run row30493Orientation.signs 31 0xb0a8b075a0845084a054a583a073a3b140515480b860b560b1608650845084baa3b8b1a85497b475b375b075a18481738073875374926072756276325471)) = box30493_5_gram75_run32 := by decide +kernel

private theorem box30493_5_gram75_run : box30493_5_gram73_right.bind (run row30493Orientation.signs 63 0xb0a8b075a0845084a054a583a073a3b140515480b860b560b1608650845084baa3b8b1a85497b475b375b075a18481738073875374926072756276325471506174314231b860b5608160865084507450743071203120431084ba5496b07580738753615321534392607275626352763295327032503242314031b4503120) = box30493_5_gram75_run32 :=
  run_from_eq row30493Orientation.signs 32 31 0xb0a8b075a0845084a054a583a073a3b140515480b860b560b1608650845084baa3b8b1a85497b475b375b075a18481738073875374926072756276325471506174314231b860b5608160865084507450743071203120431084ba5496b07580738753615321534392607275626352763295327032503242314031b4503120 box30493_5_gram75_run0_eq (box30493_5_gram75_run32_eq)

def box30493_5_gram75 : Tree 12 := .close 63 0xb0a8b075a0845084a054a583a073a3b140515480b860b560b1608650845084baa3b8b1a85497b475b375b075a18481738073875374926072756276325471506174314231b860b5608160865084507450743071203120431084ba5496b07580738753615321534392607275626352763295327032503242314031b4503120
private theorem box30493_5_gram75_checked : box30493_5_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram73_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram75_run (by decide +kernel)

def box30493_5_gram73 : Tree 12 := .split 21 0x5496b8606410b07550614031615343926072756276324231865076503120807387532153635295325032 2 3 (94960812876795) box30493_5_gram74 box30493_5_gram75
private theorem box30493_5_gram73_checked : box30493_5_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram73_run box30493_5_gram73_left_eq box30493_5_gram73_right_eq box30493_5_gram74_checked box30493_5_gram75_checked

private def box30493_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram72_right.bind (run row30493Orientation.signs 2 0x50737532))).map Grid.toRows)
private def box30493_5_gram76_run0 : Option (Grid 12) := box30493_5_gram76_run0Rows.map Grid.ofRows
private theorem box30493_5_gram76_run0_eq : (box30493_5_gram72_right.bind (run row30493Orientation.signs 2 0x50737532)) = box30493_5_gram76_run0 := by decide +kernel

private theorem box30493_5_gram76_run : box30493_5_gram72_right.bind (run row30493Orientation.signs 2 0x50737532) = box30493_5_gram76_run0 :=
  box30493_5_gram76_run0_eq

private def box30493_5_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram76_run0 0 0 3 5 (-94960812876796) false).map Grid.toRows)
private def box30493_5_gram76_left : Option (Grid 12) := box30493_5_gram76_leftRows.map Grid.ofRows
private theorem box30493_5_gram76_left_eq : splitChild? row30493Orientation.signs box30493_5_gram76_run0 0 0 3 5 (-94960812876796) false = box30493_5_gram76_left := by decide +kernel

private def box30493_5_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram76_run0 0 0 3 5 (-94960812876796) true).map Grid.toRows)
private def box30493_5_gram76_right : Option (Grid 12) := box30493_5_gram76_rightRows.map Grid.ofRows
private theorem box30493_5_gram76_right_eq : splitChild? row30493Orientation.signs box30493_5_gram76_run0 0 0 3 5 (-94960812876796) true = box30493_5_gram76_right := by decide +kernel

private def box30493_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram76_left.bind (run row30493Orientation.signs 9 0x6410b85340313120b3752153605295325032))).map Grid.toRows)
private def box30493_5_gram77_run0 : Option (Grid 12) := box30493_5_gram77_run0Rows.map Grid.ofRows
private theorem box30493_5_gram77_run0_eq : (box30493_5_gram76_left.bind (run row30493Orientation.signs 9 0x6410b85340313120b3752153605295325032)) = box30493_5_gram77_run0 := by decide +kernel

private theorem box30493_5_gram77_run : box30493_5_gram76_left.bind (run row30493Orientation.signs 9 0x6410b85340313120b3752153605295325032) = box30493_5_gram77_run0 :=
  box30493_5_gram77_run0_eq

private def box30493_5_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram77_run0 0 0 2 3 (94960812876795) false).map Grid.toRows)
private def box30493_5_gram77_left : Option (Grid 12) := box30493_5_gram77_leftRows.map Grid.ofRows
private theorem box30493_5_gram77_left_eq : splitChild? row30493Orientation.signs box30493_5_gram77_run0 0 0 2 3 (94960812876795) false = box30493_5_gram77_left := by decide +kernel

private def box30493_5_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram77_run0 0 0 2 3 (94960812876795) true).map Grid.toRows)
private def box30493_5_gram77_right : Option (Grid 12) := box30493_5_gram77_rightRows.map Grid.ofRows
private theorem box30493_5_gram77_right_eq : splitChild? row30493Orientation.signs box30493_5_gram77_run0 0 0 2 3 (94960812876795) true = box30493_5_gram77_right := by decide +kernel

private def box30493_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram77_left.bind (run row30493Orientation.signs 32 0xb4a8b496b975b8a497839583b4538492439298424231648054804280421084ba43baa3b8b4969286b975b375b95398535481b860b5608160641084bab496b975b375b0759783807395638753865382538153635260529832753270325032))).map Grid.toRows)
private def box30493_5_gram78_run0 : Option (Grid 12) := box30493_5_gram78_run0Rows.map Grid.ofRows
private theorem box30493_5_gram78_run0_eq : (box30493_5_gram77_left.bind (run row30493Orientation.signs 32 0xb4a8b496b975b8a497839583b4538492439298424231648054804280421084ba43baa3b8b4969286b975b375b95398535481b860b5608160641084bab496b975b375b0759783807395638753865382538153635260529832753270325032)) = box30493_5_gram78_run0 := by decide +kernel

private def box30493_5_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram78_run0.bind (run row30493Orientation.signs 15 0xb4a8b496b975b8a497839583b45384924392984242316480548042804210))).map Grid.toRows)
private def box30493_5_gram78_run32 : Option (Grid 12) := box30493_5_gram78_run32Rows.map Grid.ofRows
private theorem box30493_5_gram78_run32_eq : (box30493_5_gram78_run0.bind (run row30493Orientation.signs 15 0xb4a8b496b975b8a497839583b45384924392984242316480548042804210)) = box30493_5_gram78_run32 := by decide +kernel

private theorem box30493_5_gram78_run : box30493_5_gram77_left.bind (run row30493Orientation.signs 47 0xb4a8b496b975b8a497839583b4538492439298424231648054804280421084ba43baa3b8b4969286b975b375b95398535481b860b5608160641084bab496b975b375b0759783807395638753865382538153635260529832753270325032) = box30493_5_gram78_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0xb4a8b496b975b8a497839583b4538492439298424231648054804280421084ba43baa3b8b4969286b975b375b95398535481b860b5608160641084bab496b975b375b0759783807395638753865382538153635260529832753270325032 box30493_5_gram78_run0_eq (box30493_5_gram78_run32_eq)

def box30493_5_gram78 : Tree 12 := .close 47 0xb4a8b496b975b8a497839583b4538492439298424231648054804280421084ba43baa3b8b4969286b975b375b95398535481b860b5608160641084bab496b975b375b0759783807395638753865382538153635260529832753270325032
private theorem box30493_5_gram78_checked : box30493_5_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram77_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram78_run (by decide +kernel)

private def box30493_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram77_right.bind (run row30493Orientation.signs 32 0x31bab3a8a385a5b3a583a3b1b860b560b160a3b8b1a8a185b375b075a5b3b853815360727632b860b5608160865076503120a3b8b375b075807387536153215363526052753270325032))).map Grid.toRows)
private def box30493_5_gram79_run0 : Option (Grid 12) := box30493_5_gram79_run0Rows.map Grid.ofRows
private theorem box30493_5_gram79_run0_eq : (box30493_5_gram77_right.bind (run row30493Orientation.signs 32 0x31bab3a8a385a5b3a583a3b1b860b560b160a3b8b1a8a185b375b075a5b3b853815360727632b860b5608160865076503120a3b8b375b075807387536153215363526052753270325032)) = box30493_5_gram79_run0 := by decide +kernel

private def box30493_5_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram79_run0.bind (run row30493Orientation.signs 5 0x31bab3a8a385a5b3a583))).map Grid.toRows)
private def box30493_5_gram79_run32 : Option (Grid 12) := box30493_5_gram79_run32Rows.map Grid.ofRows
private theorem box30493_5_gram79_run32_eq : (box30493_5_gram79_run0.bind (run row30493Orientation.signs 5 0x31bab3a8a385a5b3a583)) = box30493_5_gram79_run32 := by decide +kernel

private theorem box30493_5_gram79_run : box30493_5_gram77_right.bind (run row30493Orientation.signs 37 0x31bab3a8a385a5b3a583a3b1b860b560b160a3b8b1a8a185b375b075a5b3b853815360727632b860b5608160865076503120a3b8b375b075807387536153215363526052753270325032) = box30493_5_gram79_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x31bab3a8a385a5b3a583a3b1b860b560b160a3b8b1a8a185b375b075a5b3b853815360727632b860b5608160865076503120a3b8b375b075807387536153215363526052753270325032 box30493_5_gram79_run0_eq (box30493_5_gram79_run32_eq)

def box30493_5_gram79 : Tree 12 := .close 37 0x31bab3a8a385a5b3a583a3b1b860b560b160a3b8b1a8a185b375b075a5b3b853815360727632b860b5608160865076503120a3b8b375b075807387536153215363526052753270325032
private theorem box30493_5_gram79_checked : box30493_5_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram77_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram79_run (by decide +kernel)

def box30493_5_gram77 : Tree 12 := .split 9 0x6410b85340313120b3752153605295325032 2 3 (94960812876795) box30493_5_gram78 box30493_5_gram79
private theorem box30493_5_gram77_checked : box30493_5_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram76_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram77_run box30493_5_gram77_left_eq box30493_5_gram77_right_eq box30493_5_gram78_checked box30493_5_gram79_checked

private def box30493_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram76_right.bind (run row30493Orientation.signs 32 0xb0a8a061a6b0b860b0a8a086a063a061a6b0a3b8a061a6b0b8a0a680a04140313120a185a5b3a083a3b8b8538160b375b07580738753865321536352605275325032))).map Grid.toRows)
private def box30493_5_gram80_run0 : Option (Grid 12) := box30493_5_gram80_run0Rows.map Grid.ofRows
private theorem box30493_5_gram80_run0_eq : (box30493_5_gram76_right.bind (run row30493Orientation.signs 32 0xb0a8a061a6b0b860b0a8a086a063a061a6b0a3b8a061a6b0b8a0a680a04140313120a185a5b3a083a3b8b8538160b375b07580738753865321536352605275325032)) = box30493_5_gram80_run0 := by decide +kernel

private def box30493_5_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram80_run0.bind (run row30493Orientation.signs 1 0xb0a8))).map Grid.toRows)
private def box30493_5_gram80_run32 : Option (Grid 12) := box30493_5_gram80_run32Rows.map Grid.ofRows
private theorem box30493_5_gram80_run32_eq : (box30493_5_gram80_run0.bind (run row30493Orientation.signs 1 0xb0a8)) = box30493_5_gram80_run32 := by decide +kernel

private theorem box30493_5_gram80_run : box30493_5_gram76_right.bind (run row30493Orientation.signs 33 0xb0a8a061a6b0b860b0a8a086a063a061a6b0a3b8a061a6b0b8a0a680a04140313120a185a5b3a083a3b8b8538160b375b07580738753865321536352605275325032) = box30493_5_gram80_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xb0a8a061a6b0b860b0a8a086a063a061a6b0a3b8a061a6b0b8a0a680a04140313120a185a5b3a083a3b8b8538160b375b07580738753865321536352605275325032 box30493_5_gram80_run0_eq (box30493_5_gram80_run32_eq)

def box30493_5_gram80 : Tree 12 := .close 33 0xb0a8a061a6b0b860b0a8a086a063a061a6b0a3b8a061a6b0b8a0a680a04140313120a185a5b3a083a3b8b8538160b375b07580738753865321536352605275325032
private theorem box30493_5_gram80_checked : box30493_5_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram76_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram80_run (by decide +kernel)

def box30493_5_gram76 : Tree 12 := .split 2 0x50737532 3 5 (-94960812876796) box30493_5_gram77 box30493_5_gram80
private theorem box30493_5_gram76_checked : box30493_5_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram72_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram76_run box30493_5_gram76_left_eq box30493_5_gram76_right_eq box30493_5_gram77_checked box30493_5_gram80_checked

def box30493_5_gram72 : Tree 12 := .split 2 0x87207032 3 5 (-100805217387497) box30493_5_gram73 box30493_5_gram76
private theorem box30493_5_gram72_checked : box30493_5_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram71_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram72_run box30493_5_gram72_left_eq box30493_5_gram72_right_eq box30493_5_gram73_checked box30493_5_gram76_checked

private def box30493_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram71_right.bind (run row30493Orientation.signs 32 0x8073b4508720641080735431403187205496b07580738753749287206410807343925061423140314310439260727562615242317650872071203120215376329532703250322130))).map Grid.toRows)
private def box30493_5_gram81_run0 : Option (Grid 12) := box30493_5_gram81_run0Rows.map Grid.ofRows
private theorem box30493_5_gram81_run0_eq : (box30493_5_gram71_right.bind (run row30493Orientation.signs 32 0x8073b4508720641080735431403187205496b07580738753749287206410807343925061423140314310439260727562615242317650872071203120215376329532703250322130)) = box30493_5_gram81_run0 := by decide +kernel

private def box30493_5_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram81_run0.bind (run row30493Orientation.signs 4 0x8073b45087206410))).map Grid.toRows)
private def box30493_5_gram81_run32 : Option (Grid 12) := box30493_5_gram81_run32Rows.map Grid.ofRows
private theorem box30493_5_gram81_run32_eq : (box30493_5_gram81_run0.bind (run row30493Orientation.signs 4 0x8073b45087206410)) = box30493_5_gram81_run32 := by decide +kernel

private theorem box30493_5_gram81_run : box30493_5_gram71_right.bind (run row30493Orientation.signs 36 0x8073b4508720641080735431403187205496b07580738753749287206410807343925061423140314310439260727562615242317650872071203120215376329532703250322130) = box30493_5_gram81_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x8073b4508720641080735431403187205496b07580738753749287206410807343925061423140314310439260727562615242317650872071203120215376329532703250322130 box30493_5_gram81_run0_eq (box30493_5_gram81_run32_eq)

private def box30493_5_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram81_run32 0 0 3 5 (-100805217387497) false).map Grid.toRows)
private def box30493_5_gram81_left : Option (Grid 12) := box30493_5_gram81_leftRows.map Grid.ofRows
private theorem box30493_5_gram81_left_eq : splitChild? row30493Orientation.signs box30493_5_gram81_run32 0 0 3 5 (-100805217387497) false = box30493_5_gram81_left := by decide +kernel

private def box30493_5_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram81_run32 0 0 3 5 (-100805217387497) true).map Grid.toRows)
private def box30493_5_gram81_right : Option (Grid 12) := box30493_5_gram81_rightRows.map Grid.ofRows
private theorem box30493_5_gram81_right_eq : splitChild? row30493Orientation.signs box30493_5_gram81_run32 0 0 3 5 (-100805217387497) true = box30493_5_gram81_right := by decide +kernel

private def box30493_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram81_left.bind (run row30493Orientation.signs 32 0xb5a3a583b563637276b1a3b1b371b361b160a3b8b375b075b1a4a184b054817387537153607275626152506176314031b860b5608650b45084507120312084ba5496b07580738753615321536352953250327531b8608650))).map Grid.toRows)
private def box30493_5_gram82_run0 : Option (Grid 12) := box30493_5_gram82_run0Rows.map Grid.ofRows
private theorem box30493_5_gram82_run0_eq : (box30493_5_gram81_left.bind (run row30493Orientation.signs 32 0xb5a3a583b563637276b1a3b1b371b361b160a3b8b375b075b1a4a184b054817387537153607275626152506176314031b860b5608650b45084507120312084ba5496b07580738753615321536352953250327531b8608650)) = box30493_5_gram82_run0 := by decide +kernel

private def box30493_5_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram82_run0.bind (run row30493Orientation.signs 12 0xb5a3a583b563637276b1a3b1b371b361b160a3b8b375b075))).map Grid.toRows)
private def box30493_5_gram82_run32 : Option (Grid 12) := box30493_5_gram82_run32Rows.map Grid.ofRows
private theorem box30493_5_gram82_run32_eq : (box30493_5_gram82_run0.bind (run row30493Orientation.signs 12 0xb5a3a583b563637276b1a3b1b371b361b160a3b8b375b075)) = box30493_5_gram82_run32 := by decide +kernel

private theorem box30493_5_gram82_run : box30493_5_gram81_left.bind (run row30493Orientation.signs 44 0xb5a3a583b563637276b1a3b1b371b361b160a3b8b375b075b1a4a184b054817387537153607275626152506176314031b860b5608650b45084507120312084ba5496b07580738753615321536352953250327531b8608650) = box30493_5_gram82_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0xb5a3a583b563637276b1a3b1b371b361b160a3b8b375b075b1a4a184b054817387537153607275626152506176314031b860b5608650b45084507120312084ba5496b07580738753615321536352953250327531b8608650 box30493_5_gram82_run0_eq (box30493_5_gram82_run32_eq)

def box30493_5_gram82 : Tree 12 := .close 44 0xb5a3a583b563637276b1a3b1b371b361b160a3b8b375b075b1a4a184b054817387537153607275626152506176314031b860b5608650b45084507120312084ba5496b07580738753615321536352953250327531b8608650
private theorem box30493_5_gram82_checked : box30493_5_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram81_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram82_run (by decide +kernel)

private def box30493_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram81_right.bind (run row30493Orientation.signs 32 0x53a8a5b7a7b6a783a5838753756276b1a3b1a6b0a680b560b160b375b075b1a4a1846072756276b1b061a041b41084bab1a4a184b860b160816084bab475607275627631b8608650745074b5807387537153615363525431))).map Grid.toRows)
private def box30493_5_gram83_run0 : Option (Grid 12) := box30493_5_gram83_run0Rows.map Grid.ofRows
private theorem box30493_5_gram83_run0_eq : (box30493_5_gram81_right.bind (run row30493Orientation.signs 32 0x53a8a5b7a7b6a783a5838753756276b1a3b1a6b0a680b560b160b375b075b1a4a1846072756276b1b061a041b41084bab1a4a184b860b160816084bab475607275627631b8608650745074b5807387537153615363525431)) = box30493_5_gram83_run0 := by decide +kernel

private def box30493_5_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram83_run0.bind (run row30493Orientation.signs 12 0x53a8a5b7a7b6a783a5838753756276b1a3b1a6b0a680b560))).map Grid.toRows)
private def box30493_5_gram83_run32 : Option (Grid 12) := box30493_5_gram83_run32Rows.map Grid.ofRows
private theorem box30493_5_gram83_run32_eq : (box30493_5_gram83_run0.bind (run row30493Orientation.signs 12 0x53a8a5b7a7b6a783a5838753756276b1a3b1a6b0a680b560)) = box30493_5_gram83_run32 := by decide +kernel

private theorem box30493_5_gram83_run : box30493_5_gram81_right.bind (run row30493Orientation.signs 44 0x53a8a5b7a7b6a783a5838753756276b1a3b1a6b0a680b560b160b375b075b1a4a1846072756276b1b061a041b41084bab1a4a184b860b160816084bab475607275627631b8608650745074b5807387537153615363525431) = box30493_5_gram83_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x53a8a5b7a7b6a783a5838753756276b1a3b1a6b0a680b560b160b375b075b1a4a1846072756276b1b061a041b41084bab1a4a184b860b160816084bab475607275627631b8608650745074b5807387537153615363525431 box30493_5_gram83_run0_eq (box30493_5_gram83_run32_eq)

def box30493_5_gram83 : Tree 12 := .close 44 0x53a8a5b7a7b6a783a5838753756276b1a3b1a6b0a680b560b160b375b075b1a4a1846072756276b1b061a041b41084bab1a4a184b860b160816084bab475607275627631b8608650745074b5807387537153615363525431
private theorem box30493_5_gram83_checked : box30493_5_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram81_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram83_run (by decide +kernel)

def box30493_5_gram81 : Tree 12 := .split 36 0x8073b4508720641080735431403187205496b07580738753749287206410807343925061423140314310439260727562615242317650872071203120215376329532703250322130 3 5 (-100805217387497) box30493_5_gram82 box30493_5_gram83
private theorem box30493_5_gram81_checked : box30493_5_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram81_run box30493_5_gram81_left_eq box30493_5_gram81_right_eq box30493_5_gram82_checked box30493_5_gram83_checked

def box30493_5_gram71 : Tree 12 := .split 0 0x0 2 3 (100805217387496) box30493_5_gram72 box30493_5_gram81
theorem box30493_5_gram71_checked : box30493_5_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram70_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram71_run box30493_5_gram71_left_eq box30493_5_gram71_right_eq box30493_5_gram72_checked box30493_5_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
