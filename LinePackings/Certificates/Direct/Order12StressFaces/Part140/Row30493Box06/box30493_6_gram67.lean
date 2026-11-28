module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

/-! # Gram checks for row 30493 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram66_left.bind (run row30493Orientation.signs 4 0x4031312071532153))).map Grid.toRows)
private def box30493_6_gram67_run0 : Option (Grid 12) := box30493_6_gram67_run0Rows.map Grid.ofRows
private theorem box30493_6_gram67_run0_eq : (box30493_6_gram66_left.bind (run row30493Orientation.signs 4 0x4031312071532153)) = box30493_6_gram67_run0 := by decide +kernel

private theorem box30493_6_gram67_run : box30493_6_gram66_left.bind (run row30493Orientation.signs 4 0x4031312071532153) = box30493_6_gram67_run0 :=
  box30493_6_gram67_run0_eq

private def box30493_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram67_run0 0 0 2 3 (101574657136443) false).map Grid.toRows)
private def box30493_6_gram67_left : Option (Grid 12) := box30493_6_gram67_leftRows.map Grid.ofRows
private theorem box30493_6_gram67_left_eq : splitChild? row30493Orientation.signs box30493_6_gram67_run0 0 0 2 3 (101574657136443) false = box30493_6_gram67_left := by decide +kernel

private def box30493_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram67_run0 0 0 2 3 (101574657136443) true).map Grid.toRows)
private def box30493_6_gram67_right : Option (Grid 12) := box30493_6_gram67_rightRows.map Grid.ofRows
private theorem box30493_6_gram67_right_eq : splitChild? row30493Orientation.signs box30493_6_gram67_run0 0 0 2 3 (101574657136443) true = box30493_6_gram67_right := by decide +kernel

private def box30493_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram67_left.bind (run row30493Orientation.signs 3 0x872071207032))).map Grid.toRows)
private def box30493_6_gram68_run0 : Option (Grid 12) := box30493_6_gram68_run0Rows.map Grid.ofRows
private theorem box30493_6_gram68_run0_eq : (box30493_6_gram67_left.bind (run row30493Orientation.signs 3 0x872071207032)) = box30493_6_gram68_run0 := by decide +kernel

private theorem box30493_6_gram68_run : box30493_6_gram67_left.bind (run row30493Orientation.signs 3 0x872071207032) = box30493_6_gram68_run0 :=
  box30493_6_gram68_run0_eq

private def box30493_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram68_run0 0 0 3 5 (-101574657136445) false).map Grid.toRows)
private def box30493_6_gram68_left : Option (Grid 12) := box30493_6_gram68_leftRows.map Grid.ofRows
private theorem box30493_6_gram68_left_eq : splitChild? row30493Orientation.signs box30493_6_gram68_run0 0 0 3 5 (-101574657136445) false = box30493_6_gram68_left := by decide +kernel

private def box30493_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram68_run0 0 0 3 5 (-101574657136445) true).map Grid.toRows)
private def box30493_6_gram68_right : Option (Grid 12) := box30493_6_gram68_rightRows.map Grid.ofRows
private theorem box30493_6_gram68_right_eq : splitChild? row30493Orientation.signs box30493_6_gram68_run0 0 0 3 5 (-101574657136445) true = box30493_6_gram68_right := by decide +kernel

private def box30493_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram68_left.bind (run row30493Orientation.signs 32 0x548184bab45054814031641084ba439242314031b4505496b860816086506410b075439295715061423140318173807387534392607275626152763276314231312071532153635295325032))).map Grid.toRows)
private def box30493_6_gram69_run0 : Option (Grid 12) := box30493_6_gram69_run0Rows.map Grid.ofRows
private theorem box30493_6_gram69_run0_eq : (box30493_6_gram68_left.bind (run row30493Orientation.signs 32 0x548184bab45054814031641084ba439242314031b4505496b860816086506410b075439295715061423140318173807387534392607275626152763276314231312071532153635295325032)) = box30493_6_gram69_run0 := by decide +kernel

private def box30493_6_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram69_run0.bind (run row30493Orientation.signs 6 0x548184bab450548140316410))).map Grid.toRows)
private def box30493_6_gram69_run32 : Option (Grid 12) := box30493_6_gram69_run32Rows.map Grid.ofRows
private theorem box30493_6_gram69_run32_eq : (box30493_6_gram69_run0.bind (run row30493Orientation.signs 6 0x548184bab450548140316410)) = box30493_6_gram69_run32 := by decide +kernel

private theorem box30493_6_gram69_run : box30493_6_gram68_left.bind (run row30493Orientation.signs 38 0x548184bab45054814031641084ba439242314031b4505496b860816086506410b075439295715061423140318173807387534392607275626152763276314231312071532153635295325032) = box30493_6_gram69_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x548184bab45054814031641084ba439242314031b4505496b860816086506410b075439295715061423140318173807387534392607275626152763276314231312071532153635295325032 box30493_6_gram69_run0_eq (box30493_6_gram69_run32_eq)

private def box30493_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram69_run32 0 0 2 3 (95752475061410) false).map Grid.toRows)
private def box30493_6_gram69_left : Option (Grid 12) := box30493_6_gram69_leftRows.map Grid.ofRows
private theorem box30493_6_gram69_left_eq : splitChild? row30493Orientation.signs box30493_6_gram69_run32 0 0 2 3 (95752475061410) false = box30493_6_gram69_left := by decide +kernel

private def box30493_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram69_run32 0 0 2 3 (95752475061410) true).map Grid.toRows)
private def box30493_6_gram69_right : Option (Grid 12) := box30493_6_gram69_rightRows.map Grid.ofRows
private theorem box30493_6_gram69_right_eq : splitChild? row30493Orientation.signs box30493_6_gram69_run32 0 0 2 3 (95752475061410) true = box30493_6_gram69_right := by decide +kernel

private def box30493_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram69_left.bind (run row30493Orientation.signs 27 0x80bab075a041b860b5604085b075a18484bab4755471b860b560816086507450743071204310b0758073749260727562763270325032))).map Grid.toRows)
private def box30493_6_gram70_run0 : Option (Grid 12) := box30493_6_gram70_run0Rows.map Grid.ofRows
private theorem box30493_6_gram70_run0_eq : (box30493_6_gram69_left.bind (run row30493Orientation.signs 27 0x80bab075a041b860b5604085b075a18484bab4755471b860b560816086507450743071204310b0758073749260727562763270325032)) = box30493_6_gram70_run0 := by decide +kernel

private theorem box30493_6_gram70_run : box30493_6_gram69_left.bind (run row30493Orientation.signs 27 0x80bab075a041b860b5604085b075a18484bab4755471b860b560816086507450743071204310b0758073749260727562763270325032) = box30493_6_gram70_run0 :=
  box30493_6_gram70_run0_eq

def box30493_6_gram70 : Tree 12 := .close 27 0x80bab075a041b860b5604085b075a18484bab4755471b860b560816086507450743071204310b0758073749260727562763270325032
private theorem box30493_6_gram70_checked : box30493_6_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram69_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram70_run (by decide +kernel)

private def box30493_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram69_right.bind (run row30493Orientation.signs 32 0xb5a4a5845480b5608450b41084ba549740b5b475b075b1a4a184807387536072756276325471506197317431b860b560b16081608650b45084507450743071203120431084ba54969185b0758173807387536153215343926072756263529832763295327032503242314031b4503120))).map Grid.toRows)
private def box30493_6_gram71_run0 : Option (Grid 12) := box30493_6_gram71_run0Rows.map Grid.ofRows
private theorem box30493_6_gram71_run0_eq : (box30493_6_gram69_right.bind (run row30493Orientation.signs 32 0xb5a4a5845480b5608450b41084ba549740b5b475b075b1a4a184807387536072756276325471506197317431b860b560b16081608650b45084507450743071203120431084ba54969185b0758173807387536153215343926072756263529832763295327032503242314031b4503120)) = box30493_6_gram71_run0 := by decide +kernel

private def box30493_6_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram71_run0.bind (run row30493Orientation.signs 24 0xb5a4a5845480b5608450b41084ba549740b5b475b075b1a4a184807387536072756276325471506197317431b860b560))).map Grid.toRows)
private def box30493_6_gram71_run32 : Option (Grid 12) := box30493_6_gram71_run32Rows.map Grid.ofRows
private theorem box30493_6_gram71_run32_eq : (box30493_6_gram71_run0.bind (run row30493Orientation.signs 24 0xb5a4a5845480b5608450b41084ba549740b5b475b075b1a4a184807387536072756276325471506197317431b860b560)) = box30493_6_gram71_run32 := by decide +kernel

private theorem box30493_6_gram71_run : box30493_6_gram69_right.bind (run row30493Orientation.signs 56 0xb5a4a5845480b5608450b41084ba549740b5b475b075b1a4a184807387536072756276325471506197317431b860b560b16081608650b45084507450743071203120431084ba54969185b0758173807387536153215343926072756263529832763295327032503242314031b4503120) = box30493_6_gram71_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0xb5a4a5845480b5608450b41084ba549740b5b475b075b1a4a184807387536072756276325471506197317431b860b560b16081608650b45084507450743071203120431084ba54969185b0758173807387536153215343926072756263529832763295327032503242314031b4503120 box30493_6_gram71_run0_eq (box30493_6_gram71_run32_eq)

def box30493_6_gram71 : Tree 12 := .close 56 0xb5a4a5845480b5608450b41084ba549740b5b475b075b1a4a184807387536072756276325471506197317431b860b560b16081608650b45084507450743071203120431084ba54969185b0758173807387536153215343926072756263529832763295327032503242314031b4503120
private theorem box30493_6_gram71_checked : box30493_6_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram69_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram71_run (by decide +kernel)

def box30493_6_gram69 : Tree 12 := .split 38 0x548184bab45054814031641084ba439242314031b4505496b860816086506410b075439295715061423140318173807387534392607275626152763276314231312071532153635295325032 2 3 (95752475061410) box30493_6_gram70 box30493_6_gram71
private theorem box30493_6_gram69_checked : box30493_6_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram68_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram69_run box30493_6_gram69_left_eq box30493_6_gram69_right_eq box30493_6_gram70_checked box30493_6_gram71_checked

private theorem box30493_6_gram72_run : box30493_6_gram68_right.bind (run row30493Orientation.signs 0 0x0) = box30493_6_gram68_right :=
  run_from_zero row30493Orientation.signs 0 box30493_6_gram68_right

private def box30493_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram68_right 0 0 3 5 (-95752475061412) false).map Grid.toRows)
private def box30493_6_gram72_left : Option (Grid 12) := box30493_6_gram72_leftRows.map Grid.ofRows
private theorem box30493_6_gram72_left_eq : splitChild? row30493Orientation.signs box30493_6_gram68_right 0 0 3 5 (-95752475061412) false = box30493_6_gram72_left := by decide +kernel

private def box30493_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram68_right 0 0 3 5 (-95752475061412) true).map Grid.toRows)
private def box30493_6_gram72_right : Option (Grid 12) := box30493_6_gram72_rightRows.map Grid.ofRows
private theorem box30493_6_gram72_right_eq : splitChild? row30493Orientation.signs box30493_6_gram68_right 0 0 3 5 (-95752475061412) true = box30493_6_gram72_right := by decide +kernel

private def box30493_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram72_left.bind (run row30493Orientation.signs 9 0x506161537562763276503120215363525032))).map Grid.toRows)
private def box30493_6_gram73_run0 : Option (Grid 12) := box30493_6_gram73_run0Rows.map Grid.ofRows
private theorem box30493_6_gram73_run0_eq : (box30493_6_gram72_left.bind (run row30493Orientation.signs 9 0x506161537562763276503120215363525032)) = box30493_6_gram73_run0 := by decide +kernel

private theorem box30493_6_gram73_run : box30493_6_gram72_left.bind (run row30493Orientation.signs 9 0x506161537562763276503120215363525032) = box30493_6_gram73_run0 :=
  box30493_6_gram73_run0_eq

private def box30493_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram73_run0 0 0 2 3 (95752475061410) false).map Grid.toRows)
private def box30493_6_gram73_left : Option (Grid 12) := box30493_6_gram73_leftRows.map Grid.ofRows
private theorem box30493_6_gram73_left_eq : splitChild? row30493Orientation.signs box30493_6_gram73_run0 0 0 2 3 (95752475061410) false = box30493_6_gram73_left := by decide +kernel

private def box30493_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram73_run0 0 0 2 3 (95752475061410) true).map Grid.toRows)
private def box30493_6_gram73_right : Option (Grid 12) := box30493_6_gram73_rightRows.map Grid.ofRows
private theorem box30493_6_gram73_right_eq : splitChild? row30493Orientation.signs box30493_6_gram73_run0 0 0 2 3 (95752475061410) true = box30493_6_gram73_right := by decide +kernel

private def box30493_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram73_left.bind (run row30493Orientation.signs 21 0x81baa185a5b3b560b160a3b8b1a8b375b0758173b860b56081608650b075807387536052753270325032))).map Grid.toRows)
private def box30493_6_gram74_run0 : Option (Grid 12) := box30493_6_gram74_run0Rows.map Grid.ofRows
private theorem box30493_6_gram74_run0_eq : (box30493_6_gram73_left.bind (run row30493Orientation.signs 21 0x81baa185a5b3b560b160a3b8b1a8b375b0758173b860b56081608650b075807387536052753270325032)) = box30493_6_gram74_run0 := by decide +kernel

private theorem box30493_6_gram74_run : box30493_6_gram73_left.bind (run row30493Orientation.signs 21 0x81baa185a5b3b560b160a3b8b1a8b375b0758173b860b56081608650b075807387536052753270325032) = box30493_6_gram74_run0 :=
  box30493_6_gram74_run0_eq

def box30493_6_gram74 : Tree 12 := .close 21 0x81baa185a5b3b560b160a3b8b1a8b375b0758173b860b56081608650b075807387536052753270325032
private theorem box30493_6_gram74_checked : box30493_6_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram73_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram74_run (by decide +kernel)

private def box30493_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram73_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b8b1a8b375b075817360727632b860b560816086507650b07554938073875360529532753270325032))).map Grid.toRows)
private def box30493_6_gram75_run0 : Option (Grid 12) := box30493_6_gram75_run0Rows.map Grid.ofRows
private theorem box30493_6_gram75_run0_eq : (box30493_6_gram73_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b8b1a8b375b075817360727632b860b560816086507650b07554938073875360529532753270325032)) = box30493_6_gram75_run0 := by decide +kernel

private def box30493_6_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram75_run0.bind (run row30493Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30493_6_gram75_run32 : Option (Grid 12) := box30493_6_gram75_run32Rows.map Grid.ofRows
private theorem box30493_6_gram75_run32_eq : (box30493_6_gram75_run0.bind (run row30493Orientation.signs 1 0x8210)) = box30493_6_gram75_run32 := by decide +kernel

private theorem box30493_6_gram75_run : box30493_6_gram73_right.bind (run row30493Orientation.signs 33 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b8b1a8b375b075817360727632b860b560816086507650b07554938073875360529532753270325032) = box30493_6_gram75_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b8b1a8b375b075817360727632b860b560816086507650b07554938073875360529532753270325032 box30493_6_gram75_run0_eq (box30493_6_gram75_run32_eq)

def box30493_6_gram75 : Tree 12 := .close 33 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b8b1a8b375b075817360727632b860b560816086507650b07554938073875360529532753270325032
private theorem box30493_6_gram75_checked : box30493_6_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram73_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram75_run (by decide +kernel)

def box30493_6_gram73 : Tree 12 := .split 9 0x506161537562763276503120215363525032 2 3 (95752475061410) box30493_6_gram74 box30493_6_gram75
private theorem box30493_6_gram73_checked : box30493_6_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram72_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram73_run box30493_6_gram73_left_eq box30493_6_gram73_right_eq box30493_6_gram74_checked box30493_6_gram75_checked

private def box30493_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram72_right.bind (run row30493Orientation.signs 18 0xa041a1b3a185a5b3a3b8b853b1608160b375b075807387538653b1536352605275325032))).map Grid.toRows)
private def box30493_6_gram76_run0 : Option (Grid 12) := box30493_6_gram76_run0Rows.map Grid.ofRows
private theorem box30493_6_gram76_run0_eq : (box30493_6_gram72_right.bind (run row30493Orientation.signs 18 0xa041a1b3a185a5b3a3b8b853b1608160b375b075807387538653b1536352605275325032)) = box30493_6_gram76_run0 := by decide +kernel

private theorem box30493_6_gram76_run : box30493_6_gram72_right.bind (run row30493Orientation.signs 18 0xa041a1b3a185a5b3a3b8b853b1608160b375b075807387538653b1536352605275325032) = box30493_6_gram76_run0 :=
  box30493_6_gram76_run0_eq

private def box30493_6_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram76_run0 0 0 2 3 (95752475061410) false).map Grid.toRows)
private def box30493_6_gram76_left : Option (Grid 12) := box30493_6_gram76_leftRows.map Grid.ofRows
private theorem box30493_6_gram76_left_eq : splitChild? row30493Orientation.signs box30493_6_gram76_run0 0 0 2 3 (95752475061410) false = box30493_6_gram76_left := by decide +kernel

private def box30493_6_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram76_run0 0 0 2 3 (95752475061410) true).map Grid.toRows)
private def box30493_6_gram76_right : Option (Grid 12) := box30493_6_gram76_rightRows.map Grid.ofRows
private theorem box30493_6_gram76_right_eq : splitChild? row30493Orientation.signs box30493_6_gram76_run0 0 0 2 3 (95752475061410) true = box30493_6_gram76_right := by decide +kernel

private def box30493_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram76_left.bind (run row30493Orientation.signs 25 0xb8a0b860b0a8a076b075a063a761a061a0414031a6b0a680b860b5603120b0757683a0838653215363526052753270325032))).map Grid.toRows)
private def box30493_6_gram77_run0 : Option (Grid 12) := box30493_6_gram77_run0Rows.map Grid.ofRows
private theorem box30493_6_gram77_run0_eq : (box30493_6_gram76_left.bind (run row30493Orientation.signs 25 0xb8a0b860b0a8a076b075a063a761a061a0414031a6b0a680b860b5603120b0757683a0838653215363526052753270325032)) = box30493_6_gram77_run0 := by decide +kernel

private theorem box30493_6_gram77_run : box30493_6_gram76_left.bind (run row30493Orientation.signs 25 0xb8a0b860b0a8a076b075a063a761a061a0414031a6b0a680b860b5603120b0757683a0838653215363526052753270325032) = box30493_6_gram77_run0 :=
  box30493_6_gram77_run0_eq

def box30493_6_gram77 : Tree 12 := .close 25 0xb8a0b860b0a8a076b075a063a761a061a0414031a6b0a680b860b5603120b0757683a0838653215363526052753270325032
private theorem box30493_6_gram77_checked : box30493_6_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram76_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram77_run (by decide +kernel)

private def box30493_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram76_right.bind (run row30493Orientation.signs 32 0x821081ba80baa1b8b1a8b0a8a186a185b075a5b3a0638153a061a6b0b8a0a680b860b560b16081603120a3b8b375b075a083807386536153215363526052753270325032a04140313120))).map Grid.toRows)
private def box30493_6_gram78_run0 : Option (Grid 12) := box30493_6_gram78_run0Rows.map Grid.ofRows
private theorem box30493_6_gram78_run0_eq : (box30493_6_gram76_right.bind (run row30493Orientation.signs 32 0x821081ba80baa1b8b1a8b0a8a186a185b075a5b3a0638153a061a6b0b8a0a680b860b560b16081603120a3b8b375b075a083807386536153215363526052753270325032a04140313120)) = box30493_6_gram78_run0 := by decide +kernel

private def box30493_6_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram78_run0.bind (run row30493Orientation.signs 5 0x821081ba80baa1b8b1a8))).map Grid.toRows)
private def box30493_6_gram78_run32 : Option (Grid 12) := box30493_6_gram78_run32Rows.map Grid.ofRows
private theorem box30493_6_gram78_run32_eq : (box30493_6_gram78_run0.bind (run row30493Orientation.signs 5 0x821081ba80baa1b8b1a8)) = box30493_6_gram78_run32 := by decide +kernel

private theorem box30493_6_gram78_run : box30493_6_gram76_right.bind (run row30493Orientation.signs 37 0x821081ba80baa1b8b1a8b0a8a186a185b075a5b3a0638153a061a6b0b8a0a680b860b560b16081603120a3b8b375b075a083807386536153215363526052753270325032a04140313120) = box30493_6_gram78_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x821081ba80baa1b8b1a8b0a8a186a185b075a5b3a0638153a061a6b0b8a0a680b860b560b16081603120a3b8b375b075a083807386536153215363526052753270325032a04140313120 box30493_6_gram78_run0_eq (box30493_6_gram78_run32_eq)

def box30493_6_gram78 : Tree 12 := .close 37 0x821081ba80baa1b8b1a8b0a8a186a185b075a5b3a0638153a061a6b0b8a0a680b860b560b16081603120a3b8b375b075a083807386536153215363526052753270325032a04140313120
private theorem box30493_6_gram78_checked : box30493_6_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram76_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram78_run (by decide +kernel)

def box30493_6_gram76 : Tree 12 := .split 18 0xa041a1b3a185a5b3a3b8b853b1608160b375b075807387538653b1536352605275325032 2 3 (95752475061410) box30493_6_gram77 box30493_6_gram78
private theorem box30493_6_gram76_checked : box30493_6_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram72_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram76_run box30493_6_gram76_left_eq box30493_6_gram76_right_eq box30493_6_gram77_checked box30493_6_gram78_checked

def box30493_6_gram72 : Tree 12 := .split 0 0x0 3 5 (-95752475061412) box30493_6_gram73 box30493_6_gram76
private theorem box30493_6_gram72_checked : box30493_6_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram68_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram72_run box30493_6_gram72_left_eq box30493_6_gram72_right_eq box30493_6_gram73_checked box30493_6_gram76_checked

def box30493_6_gram68 : Tree 12 := .split 3 0x872071207032 3 5 (-101574657136445) box30493_6_gram69 box30493_6_gram72
private theorem box30493_6_gram68_checked : box30493_6_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram68_run box30493_6_gram68_left_eq box30493_6_gram68_right_eq box30493_6_gram69_checked box30493_6_gram72_checked

private def box30493_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram67_right.bind (run row30493Orientation.signs 32 0xa0b6a086b075a061a041a6b086b0b8a0a680b560a184607276b1b061a041403184bab475b1a4a184b86081608650745084bab47580737492439254314231b860b16086507450743087205496b0758073439250614231403187206410431080738753439260728762756261527631423140317120312086532153635276329532703250322130))).map Grid.toRows)
private def box30493_6_gram79_run0 : Option (Grid 12) := box30493_6_gram79_run0Rows.map Grid.ofRows
private theorem box30493_6_gram79_run0_eq : (box30493_6_gram67_right.bind (run row30493Orientation.signs 32 0xa0b6a086b075a061a041a6b086b0b8a0a680b560a184607276b1b061a041403184bab475b1a4a184b86081608650745084bab47580737492439254314231b860b16086507450743087205496b0758073439250614231403187206410431080738753439260728762756261527631423140317120312086532153635276329532703250322130)) = box30493_6_gram79_run0 := by decide +kernel

private def box30493_6_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram79_run0.bind (run row30493Orientation.signs 32 0xa0b6a086b075a061a041a6b086b0b8a0a680b560a184607276b1b061a041403184bab475b1a4a184b86081608650745084bab47580737492439254314231b860b16086507450))).map Grid.toRows)
private def box30493_6_gram79_run32 : Option (Grid 12) := box30493_6_gram79_run32Rows.map Grid.ofRows
private theorem box30493_6_gram79_run32_eq : (box30493_6_gram79_run0.bind (run row30493Orientation.signs 32 0xa0b6a086b075a061a041a6b086b0b8a0a680b560a184607276b1b061a041403184bab475b1a4a184b86081608650745084bab47580737492439254314231b860b16086507450)) = box30493_6_gram79_run32 := by decide +kernel

private def box30493_6_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram79_run32.bind (run row30493Orientation.signs 3 0xa0b6a086b075))).map Grid.toRows)
private def box30493_6_gram79_run64 : Option (Grid 12) := box30493_6_gram79_run64Rows.map Grid.ofRows
private theorem box30493_6_gram79_run64_eq : (box30493_6_gram79_run32.bind (run row30493Orientation.signs 3 0xa0b6a086b075)) = box30493_6_gram79_run64 := by decide +kernel

private theorem box30493_6_gram79_run : box30493_6_gram67_right.bind (run row30493Orientation.signs 67 0xa0b6a086b075a061a041a6b086b0b8a0a680b560a184607276b1b061a041403184bab475b1a4a184b86081608650745084bab47580737492439254314231b860b16086507450743087205496b0758073439250614231403187206410431080738753439260728762756261527631423140317120312086532153635276329532703250322130) = box30493_6_gram79_run64 :=
  run_from_eq row30493Orientation.signs 32 35 0xa0b6a086b075a061a041a6b086b0b8a0a680b560a184607276b1b061a041403184bab475b1a4a184b86081608650745084bab47580737492439254314231b860b16086507450743087205496b0758073439250614231403187206410431080738753439260728762756261527631423140317120312086532153635276329532703250322130 box30493_6_gram79_run0_eq (run_from_eq row30493Orientation.signs 32 3 0xa0b6a086b075a061a041a6b086b0b8a0a680b560a184607276b1b061a041403184bab475b1a4a184b86081608650745084bab47580737492439254314231b860b16086507450 box30493_6_gram79_run32_eq (box30493_6_gram79_run64_eq))

def box30493_6_gram79 : Tree 12 := .close 67 0xa0b6a086b075a061a041a6b086b0b8a0a680b560a184607276b1b061a041403184bab475b1a4a184b86081608650745084bab47580737492439254314231b860b16086507450743087205496b0758073439250614231403187206410431080738753439260728762756261527631423140317120312086532153635276329532703250322130
private theorem box30493_6_gram79_checked : box30493_6_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram67_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram79_run (by decide +kernel)

def box30493_6_gram67 : Tree 12 := .split 4 0x4031312071532153 2 3 (101574657136443) box30493_6_gram68 box30493_6_gram79
theorem box30493_6_gram67_checked : box30493_6_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram66_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram67_run box30493_6_gram67_left_eq box30493_6_gram67_right_eq box30493_6_gram68_checked box30493_6_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
